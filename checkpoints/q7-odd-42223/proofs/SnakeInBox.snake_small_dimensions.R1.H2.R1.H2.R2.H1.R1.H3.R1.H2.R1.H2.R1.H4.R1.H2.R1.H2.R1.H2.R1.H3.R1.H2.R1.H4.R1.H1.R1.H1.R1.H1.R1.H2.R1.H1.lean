import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 13422592072) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 11879702695) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 14027071633) (lf 1548349) (lf 13134568226422340206628) (lf 3408201)) (node (lf 8117288054694580748428) (lf 9445602264933595545776) (lf 69826572574827) (lf 3482023)) (node (lf 24741763391493) (lf 7315496973) (lf 8255135803) (lf 12482723880))) (node (node (node (lf 40134926016521) (lf 983119) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605713) (lf 68725718556701) (lf 3424547)) (node (lf 1237015) (lf 12685107357) (lf 66527500755045) (lf 3375445)) (node (lf 10805829783) (lf 55531042021381) (lf 9372022478413690945710) (lf 3539325)) (node (lf 57727649128487) (lf 1712209) (lf 141304358887615) (lf 105564659515436))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 168229171781666) (lf 105785658223678075989245982) (lf 3457325)) (node (lf 18143619751945) (lf 12953575611) (lf 66527500509225) (lf 3277151)) (node (lf 35736342732817) (lf 57729796874309) (lf 8892402629997261095088) (lf 17046683655)) (node (lf 32438613270563) (lf 5839167571) (lf 3195139) (lf 123157785346106))) (node (node (node (lf 113261375897744) (lf 15436021862) (lf 113261375897744) (lf 113261375897744)) (lf 66524279021593) (lf 123710025212113) (lf 3309887)) (node (lf 32437673631771) (lf 35738356260921) (lf 59930565189677) (lf 3408231)) (node (lf 106113677893777) (lf 876635) (lf 8121147495) (lf 10469310492)) (node (lf 90673421238059478307651596) (lf 12618104422856248573974) (lf 3244301) (lf 12885917760)))) (node (node (node (node (lf 1409392645) (lf 139651399532616) (lf 1409392645) (lf 1409392645)) (lf 12819226795) (lf 1810525) (lf 3522841)) (node (lf 1269911) (lf 68723570860077) (lf 1892455) (lf 3539273)) (node (lf 8117414157133615890572) (lf 9445602263833815416992) (lf 69826438324271) (lf 3391859)) (node (lf 1368103) (lf 15906480325) (lf 1711436586065559612) (lf 647208))) (node (node (node (lf 110511187435657) (lf 17046683727) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 121510666272924) (lf 3326247)) (node (lf 1253527) (lf 106115557073053) (lf 62129454243881) (lf 3490133)) (node (lf 14966579355) (lf 56630687899719) (lf 13577312605488510992464) (lf 3441023)) (node (lf 57728185999397) (lf 62127843385361) (lf 140754603065534) (lf 11543412780))) (node (node (node (lf 385041) (lf 15033204832) (lf 385041) (lf 385041)) (lf 103366442385556) (lf 140202833862815) (lf 3178809)) (node (lf 10330428900450345598996) (lf 12953575599) (lf 7449976939) (lf 3375457)) (node (lf 53330676293657) (lf 12101532530700077006856) (lf 1007735) (lf 105563317338136)) (node (lf 10994736874783114616866) (lf 1531274456545771588) (lf 3285391) (lf 139650460008506))) (node (node (node (lf 2214731785) (lf 16107143280) (lf 2214731785) (lf 2214731785)) (lf 12953526425) (lf 9445746397716005191888) (lf 3408193)) (node (lf 102815008792731) (lf 35738222010401) (lf 68727060930637) (lf 3457387)) (node (lf 123705863905425) (lf 1925325) (lf 7986798679) (lf 109961632350236)) (node (lf 130303739076749) (lf 118761685827734) (lf 3244303) (lf 14362001475)))) (node (node (node (node (lf 4630683653) (lf 14362992726) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 68725718605909) (lf 3326235)) (node (lf 46731190542357) (lf 68723839311901) (lf 131407277777063) (lf 3260747)) (node (lf 6375612447) (lf 811075) (lf 110621361574202983892762670) (lf 3187075)) (node (lf 10847144907794660253702) (lf 663631) (lf 69826975096895) (lf 15033172008))) (node (node (node (lf 24740957888517) (lf 15435874388) (lf 24740957888517) (lf 24740957888517)) (lf 132503030849709) (lf 53332690034719) (lf 3457321)) (node (lf 1761431) (lf 35738356244511) (lf 62129454227529) (lf 3424599)) (node (lf 8191210140627843104918) (lf 127008023060679) (lf 13577312604388730732592) (lf 11543085063)) (node (lf 89462576903014139050622984) (lf 101553901283135817486237712) (lf 141304358904033) (lf 131952938975276))) (node (node (node (lf 647199) (lf 15033401440) (lf 647199) (lf 647199)) (lf 12752191654) (lf 9371954918371161129118) (lf 3359035)) (node (lf 119307817394327) (lf 140200686117023) (lf 109412288176133265261609002) (lf 3514795)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 1007715) (lf 117657945423896)) (node (lf 128654538801323) (lf 1531274456545656852) (lf 3350935) (lf 13893107776))) (node (node (node (lf 82209907429036952849055752) (lf 17046683772) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124558541550665770) (lf 9445746396616225063072) (lf 3522881)) (node (lf 981886983952629915) (lf 11806208975238779502624) (lf 59930162339885) (lf 3244399)) (node (lf 2617548835) (lf 128657491869900) (lf 66528373178424) (lf 123155772080156)) (node (lf 8707709976289488437388) (lf 123709622509721) (lf 3457297) (lf 983107)))) (node (node (node (node (lf 581639) (lf 1695844) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 53332555767837) (lf 3522845)) (node (lf 10537345173) (lf 12953559227) (lf 130857454854310) (lf 3211601)) (node (lf 4228112407) (lf 55531042054213) (lf 132507192058031) (lf 3416479)) (node (lf 26940786663461) (lf 1712335) (lf 14093884496544902398014) (lf 983080))) (node (node (node (lf 9887797121271134789636) (lf 17046683732) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833297) (lf 69825364451415) (lf 3244331)) (node (lf 13745439023113) (lf 69823216705583) (lf 57731139051561) (lf 3359067)) (node (lf 35736342749209) (lf 1646665) (lf 141303419363505) (lf 14362001415)) (node (lf 89464347826477860678582280) (lf 132506252353737) (lf 141304291786976) (lf 105565599039546))) (node (node (node (lf 1433745) (lf 983140) (lf 1433745) (lf 1433745)) (lf 1515577) (lf 1585320401457348640) (lf 3326269)) (node (lf 7969822186296669536392) (lf 17114325167) (lf 1941613) (lf 3457381)) (node (lf 123708011454623) (lf 647245) (lf 811059) (lf 131951596797976)) (node (lf 59926672416805) (lf 12618104422856248672326) (lf 3211529) (lf 12885721152))) (node (node (lf 14026940557) (lf 104466222637226) (lf 57731139264581) (lf 3227975)) (node (lf 85837127663781805736230924) (lf 141300197744829) (lf 132507057627309) (lf 3375473)) (node (lf 1351717) (lf 6241755205) (lf 8389615707) (lf 10469965852)) (node (lf 7449468971) (lf 119311374549144) (lf 3227927) (lf 13893173320))))) (node (node (node (node (node (lf 872488965) (lf 131954818023496) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 14967087323) (lf 3424537)) (node (lf 7674638256168252833928) (lf 35738222026781) (lf 13134550210374361710628) (lf 3424585)) (node (lf 8117414157133615939732) (lf 9445602264933595545760) (lf 69826572574823) (lf 3506545)) (node (lf 55528357437477) (lf 14832771277) (lf 68726792364093) (lf 12885426216))) (node (node (node (lf 40134926082057) (lf 1695864) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 123709890977949) (lf 3211559)) (node (lf 47830836387863) (lf 103916399599773) (lf 57731273498697) (lf 3391829)) (node (lf 12819112095) (lf 97926681079912863791333380) (lf 1974385) (lf 3359103)) (node (lf 57727112241161) (lf 62127843418185) (lf 141304358756543) (lf 11543273516))) (node (node (node (lf 112160656195725) (lf 14362280022) (lf 112160656195725) (lf 112160656195725)) (lf 1548473) (lf 140202833862875) (lf 3522861)) (node (lf 31338296188949) (lf 106115691405487) (lf 132506789404873) (lf 3293535)) (node (lf 53328528777233) (lf 57729259970569) (lf 9445818464107209818288) (lf 85772107743256)) (node (lf 58827831877675) (lf 6107603027) (lf 3227907) (lf 12483067962))) (node (node (node (lf 1187857) (lf 15436054630) (lf 1187857) (lf 1187857)) (lf 1405158271937216536) (lf 123710025212065) (lf 3326271)) (node (lf 50031738724379) (lf 35738356260913) (lf 68726792478765) (lf 3424615)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 8121147479) (lf 94568469331996)) (node (lf 90673421238057828838834188) (lf 122610110881991) (lf 3326221) (lf 139650862661696)))) (node (node (node (node (lf 2483134469) (lf 688207) (lf 2483134469) (lf 2483134469)) (lf 16040452267) (lf 53332555817045) (lf 3195163)) (node (lf 10335994004) (lf 68723570860061) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 1302559) (lf 565315) (lf 69826438291503) (lf 3424627)) (node (lf 56627600613411) (lf 13758931085) (lf 14020088513050138345532) (lf 1695784))) (node (node (node (lf 13422952585) (lf 17047347326) (lf 13422952585) (lf 13422952585)) (lf 62126769446929) (lf 1826911) (lf 3375401)) (node (lf 10671562903) (lf 12684992669) (lf 66527500755017) (lf 3539285)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 13577312605488510992432) (lf 3506559)) (node (lf 57727112224777) (lf 62128917192721) (lf 140754602934462) (lf 117659287601196))) (node (node (node (lf 647185) (lf 126458870415456) (lf 647185) (lf 647185)) (lf 12819308711) (lf 140202699612375) (lf 3277113)) (node (lf 10330428896601853558792) (lf 12953575583) (lf 7315742763) (lf 3408225)) (node (lf 53330676293649) (lf 119311039013063) (lf 974947) (lf 10201194520)) (node (lf 10994736881380318601250) (lf 1531274456545771540) (lf 3293443) (lf 12885450816))) (node (node (node (lf 3288473609) (lf 139654083887216) (lf 3288473609) (lf 3288473609)) (lf 12953526425) (lf 8302034753247350751392) (lf 3440961)) (node (lf 12550643867) (lf 96716463925156082222497824) (lf 68727060930605) (lf 3309933)) (node (lf 123708011454617) (lf 1794255) (lf 8121139304) (lf 10469629980)) (node (lf 6936768500368374268044) (lf 999917878962077846) (lf 3260687) (lf 15033172035)))) (node (node (node (node (lf 73735) (lf 15033172047) (lf 73735) (lf 73735)) (lf 1450033) (lf 51133398294557) (lf 3391773)) (node (lf 46730922074117) (lf 68723570745373) (lf 128108608413863) (lf 3293515)) (node (lf 2080595991) (lf 1613893) (lf 132507192090855) (lf 3219847)) (node (lf 10847144907794593103878) (lf 647239) (lf 69826438225983) (lf 819240))) (node (node (node (lf 42334217805837) (lf 16107044948) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607919) (lf 69825498701911) (lf 3506473)) (node (lf 14429708439) (lf 69823350956091) (lf 62129454227497) (lf 3473751)) (node (lf 1318945) (lf 117661570236615) (lf 141303419363565) (lf 12885426183)) (node (lf 89464347826477860678582308) (lf 132505178579145) (lf 141304358904001) (lf 11543707692))) (node (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (lf 12752191638) (lf 9371950412022486253726) (lf 3391803)) (node (lf 119309428072601) (lf 12819325103) (lf 16040960235) (lf 3539297)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 1007699) (lf 123155503644696)) (node (lf 128655344124075) (lf 1761367) (lf 3514795) (lf 12885590080))) (node (node (lf 9731940489) (lf 94905178124558541550665754) (lf 6913040483) (lf 3547567)) (node (lf 1286173) (lf 11806208975238511067168) (lf 68726792233005) (lf 3285391)) (node (lf 3422855203) (lf 5436448837) (lf 8121024568) (lf 10469802012)) (node (lf 4228259887) (lf 119311441666201) (lf 3277077) (lf 1015875)))) (node (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 68725987057693) (lf 3178785)) (node (lf 1253525) (lf 106115557187757) (lf 130857387475110) (lf 3244369)) (node (lf 6375596055) (lf 55530236715013) (lf 140203907735727) (lf 3441021)) (node (lf 31338833174565) (lf 1695943) (lf 14093884496544365527102) (lf 1015848))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607889) (lf 69825364418591) (lf 3375405)) (node (lf 31337759301653) (lf 69823216705567) (lf 66528037642313) (lf 3490139)) (node (lf 53330676293663) (lf 44535120453701) (lf 132507191877809) (lf 819207)) (node (lf 89464347826477860678565896) (lf 123709085524113) (lf 141304291655872) (lf 13893058618))) (node (node (node (lf 1695889) (lf 1015908) (lf 1695889) (lf 1695889)) (lf 35737953443865) (lf 1585320401457250336) (lf 3211583)) (node (lf 7969822190145161576584) (lf 17114325151) (lf 62129722712165) (lf 3506533)) (node (lf 88521223381137) (lf 745549) (lf 679987) (lf 10201530392)) (node (lf 90671650296583557193433100) (lf 12617996332616565440534) (lf 3227913) (lf 126456722931776))) (node (node (lf 10805715081) (lf 104466222637210) (lf 59930430971973) (lf 3260743)) (node (lf 121508719730843) (lf 141300197744817) (lf 130307833036972) (lf 3408241)) (node (lf 24741763391523) (lf 7315497029) (lf 8389615675) (lf 10469998620)) (node (lf 4228243495) (lf 6376104027) (lf 3277079) (lf 13422461000))))) (node (node (node (node (node (lf 1409359877) (lf 13422755912) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 14832853147) (lf 3473689)) (node (lf 1237141) (lf 68723839311931) (lf 13134568224772871192612) (lf 3457353)) (node (lf 8117414157133615939724) (lf 9445602264933595480224) (lf 69826572574767) (lf 3539313)) (node (lf 55528088969221) (lf 14027432077) (lf 1711436586065690716) (lf 548904))) (node (node (node (lf 79791760533807327459983364) (lf 1015887) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695672337) (lf 123709890863261) (lf 3227943)) (node (lf 1252017190694215686) (lf 12953559213) (lf 57731273498665) (lf 3424597)) (node (lf 14966595743) (lf 1671365) (lf 62129722695761) (lf 3383707)) (node (lf 31339370061861) (lf 62128917192781) (lf 140203773386943) (lf 109962706092076))) (node (node (node (lf 139271) (lf 14362312790) (lf 139271) (lf 139271)) (lf 1515685) (lf 140202833862871) (lf 3178801)) (node (lf 84626873552489231146975240) (lf 106115691405471) (lf 15638249672) (lf 3318163)) (node (lf 53330676293661) (lf 12101532530700077023300) (lf 9445818464106941382832) (lf 10200875032)) (node (lf 58827026554915) (lf 46734814781461) (lf 3252619) (lf 12483231802))) (node (node (node (lf 1140957193) (lf 139653412798566) (lf 1140957193) (lf 1140957193)) (lf 1581241) (lf 123710025113761) (lf 3350935)) (node (lf 1270064574955225115) (lf 35738356260897) (lf 68727060930661) (lf 3457383)) (node (lf 123708011454621) (lf 1695949) (lf 8523800679) (lf 102265050841116)) (node (lf 90673421238059478307602444) (lf 122060287959238) (lf 3162383) (lf 1695811)))) (node (node (node (node (lf 4630618117) (lf 1695828) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 68725987057755) (lf 3244315)) (node (lf 1220629) (lf 35738221912093) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 2214846487) (lf 581699) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 56628003282983) (lf 15906611405) (lf 1711436585126035516) (lf 688168))) (node (node (node (lf 1155085) (lf 14362001492) (lf 1155085) (lf 1155085)) (lf 91882494582086001678942224) (lf 53332690034775) (lf 3408169)) (node (lf 14429659287) (lf 1564735) (lf 66527500754985) (lf 3359063)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 13577312605488510795824) (lf 3539327)) (node (lf 57727649128457) (lf 101553901350691461298487368) (lf 1153061708313116862) (lf 123156845821996))) (node (node (node (lf 253959) (lf 131956428636256) (lf 253959) (lf 253959)) (lf 12819161239) (lf 140202699579551) (lf 3309881)) (node (lf 10330428900450345598984) (lf 17114341567) (lf 7449960547) (lf 3440993)) (node (lf 87046200935750735069642768) (lf 119310502125705) (lf 974931) (lf 13892780056)) (node (lf 102816082665643) (lf 1531270608053633044) (lf 3318163) (lf 109964048269376))) (node (node (node (lf 5436088337) (lf 1015928) (lf 5436088337) (lf 5436088337)) (lf 1531963) (lf 9445746397716005126304) (lf 3473729)) (node (lf 14698127515) (lf 11806208975238779568176) (lf 68726792429645) (lf 3162479)) (node (lf 123708011454609) (lf 1925327) (lf 66528373178424) (lf 10469670940)) (node (lf 8707709976289488486564) (lf 122060220711062) (lf 3293455) (lf 819267)))) (node (node (node (node (lf 188423) (lf 15034081376) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 68725718605853) (lf 3440925)) (node (lf 46731190509573) (lf 11658630518499585654812) (lf 131407143297191) (lf 3342667)) (node (lf 4228112411) (lf 46734412161093) (lf 140203907735787) (lf 3375485)) (node (lf 15503581351) (lf 778319) (lf 14093884496544902529118) (lf 15435874344))) (node (node (node (lf 9887797112474236461060) (lf 983124) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751766673) (lf 53332690001951) (lf 3522857)) (node (lf 1253401) (lf 69823350956079) (lf 66527500738633) (lf 3490135)) (node (lf 18144022470681) (lf 126457663258823) (lf 141303419363561) (lf 1695751)) (node (lf 89464347790445215167578120) (lf 132506252353741) (lf 141304358772929) (lf 11543740460))) (node (node (node (lf 9961593105864873607174) (lf 15435874404) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349390998) (lf 1843297) (lf 3440955)) (node (lf 6789122479188201341064) (lf 12819325087) (lf 16040943787) (lf 3391845)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 1007667) (lf 10201366552)) (node (lf 1417261) (lf 52232641470487) (lf 3547567) (lf 117660629778496))) (node (node (lf 10805715085) (lf 94905178124558541550600218) (lf 7181475939) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 11806208974138999439392) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 3422871587) (lf 6241787981) (lf 8523849851) (lf 126454307012636)) (node (lf 7449485359) (lf 123709622395033) (lf 3162391) (lf 17046683715)))) (node (node (node (node (lf 22541666164741) (lf 16107044943) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 68725718556749) (lf 3277089)) (node (lf 1286293) (lf 106115557187741) (lf 1908841) (lf 3260753)) (node (lf 6375858207) (lf 55531042086981) (lf 140203773485287) (lf 3473789)) (node (lf 22542605918217) (lf 1827023) (lf 14093884494345342271550) (lf 17046683688))) (node (node (node (lf 112710479126669) (lf 14362116182) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328720) (lf 105784551419033653416149022) (lf 3391789)) (node (lf 18143619768329) (lf 11732696719620923834398) (lf 66528037642281) (lf 3211615)) (node (lf 35736342732825) (lf 57729259987013) (lf 9445818464107210014928) (lf 983047)) (node (lf 1400875) (lf 132505178546321) (lf 141303352131776) (lf 12482936890))) (node (node (node (lf 1695903) (lf 17046683748) (lf 1695903) (lf 1695903)) (lf 66524816023593) (lf 1585320401323032608) (lf 3244351)) (node (lf 7969822190145161560200) (lf 9371810785588751483038) (lf 68727060930667) (lf 3539301)) (node (lf 106113677893785) (lf 745551) (lf 13651140118577370775602) (lf 10201563160)) (node (lf 90673421238059478307651620) (lf 12618104422856248672278) (lf 3178765) (lf 131954281152576))) (node (node (lf 11879456905) (lf 103366643761306) (lf 59930162274341) (lf 3342663)) (node (lf 121508719730837) (lf 141300197744801) (lf 1957999) (lf 3441009)) (node (lf 55528088969251) (lf 5167947789) (lf 8523833451) (lf 139648446742556)) (node (lf 7449468967) (lf 6376087579) (lf 3293463) (lf 117661166649416))))) (node (node (node (node (node (lf 2483101701) (lf 13422788680) (lf 2483101701) (lf 2483101701)) (lf 11745452199) (lf 14967070875) (lf 3490073)) (node (lf 1269909) (lf 33539064438813) (lf 13134568226422339960868) (lf 3490121)) (node (lf 8117414155484147122316) (lf 9445602264933327044768) (lf 69826438324327) (lf 3359091)) (node (lf 1409189) (lf 14832738501) (lf 1711436586065690684) (lf 13422362664))) (node (node (node (lf 79791760605864921497911300) (lf 1695868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416572945) (lf 123160135155916) (lf 3309863)) (node (lf 1252047977422446598) (lf 12953559197) (lf 66528037642343) (lf 3473749)) (node (lf 12819095707) (lf 1630279) (lf 62129454063665) (lf 3408255)) (node (lf 26940786647049) (lf 62128917192777) (lf 140754603065566) (lf 11543371820))) (node (node (node (lf 253969) (lf 139652339056726) (lf 253969) (lf 253969)) (lf 1548453) (lf 123710025162911) (lf 3195187)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 1925227) (lf 3342687)) (node (lf 35736342700049) (lf 12101532526851584983048) (lf 9445818463007429755056) (lf 94568200896536)) (node (lf 58827831894059) (lf 51132995510293) (lf 3260675) (lf 12483264570))) (node (node (node (lf 5435957261) (lf 16107110512) (lf 5435957261) (lf 5435957261)) (lf 1515673) (lf 141302345474265) (lf 3375425)) (node (lf 1270064576834289691) (lf 35738356228129) (lf 62129722662957) (lf 3359083)) (node (lf 106113677861009) (lf 1794253) (lf 8523800663) (lf 105563585773596)) (node (lf 97318390243469) (lf 122060287959190) (lf 3211535) (lf 688195)))) (node (node (node (node (lf 2483200005) (lf 14362001487) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 53332555816989) (lf 3277083)) (node (lf 15944596496389) (lf 68723839311917) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 4228128799) (lf 680003) (lf 110621361578709332299202606) (lf 3449251)) (node (lf 10846892702916925472774) (lf 1695823) (lf 2089087) (lf 14362001448))) (node (node (node (lf 24740957921293) (lf 819284) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783085) (lf 69825498701915) (lf 3424553)) (node (lf 1302679) (lf 35738356244527) (lf 66528037642341) (lf 3408215)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 13577312605488242360368) (lf 327687)) (node (lf 57728185999369) (lf 101553310987325458780586000) (lf 140203706269886) (lf 11543543852))) (node (node (node (lf 385031) (lf 15033368672) (lf 385031) (lf 385031)) (lf 104465954029718) (lf 8265145767599913156766) (lf 3326265)) (node (lf 10330428900450345582600) (lf 140200686117039) (lf 7449960491) (lf 3490145)) (node (lf 87046201075363972919787536) (lf 128107668906121) (lf 974899) (lf 10201235480)) (node (lf 129205167038635) (lf 12544200348022960848916) (lf 3326211) (lf 12885549120))) (node (node (node (lf 5436219409) (lf 17046683768) (lf 5436219409) (lf 5436219409)) (lf 34638576115739) (lf 9445746397715736690848) (lf 3506497)) (node (lf 120409073885339) (lf 11806208975238779568160) (lf 68726792429613) (lf 3211631)) (node (lf 8264866511433774596240) (lf 1925339) (lf 8121139256) (lf 117658213859356)) (node (lf 8707709976289488486540) (lf 123709622509769) (lf 3326223) (lf 16107044931)))) (node (node (node (node (lf 319495) (lf 819279) (lf 319495) (lf 319495)) (lf 35737416622121) (lf 68725987057749) (lf 3490077)) (node (lf 1243008891927830532) (lf 11658900734477227884572) (lf 130857454854342) (lf 3178833)) (node (lf 6375596059) (lf 55530505183301) (lf 140203907735783) (lf 3391869)) (node (lf 15436464295) (lf 909391) (lf 14093884496544902529086) (lf 16107044904))) (node (node (node (lf 9887797121270329483268) (lf 1015892) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607917) (lf 69825498701855) (lf 3195179)) (node (lf 18143619768341) (lf 69823350956063) (lf 66527500738601) (lf 3539287)) (node (lf 35736342749213) (lf 126458200178887) (lf 132507192074449) (lf 688135)) (node (lf 89464347826474012186542088) (lf 132505178579089) (lf 141303419248833) (lf 139649520484396))) (node (node (node (lf 1302673) (lf 16107044964) (lf 1302673) (lf 1302673)) (lf 12752044182) (lf 1585320401457348688) (lf 3277117)) (node (lf 7969822190145161576596) (lf 17114325179) (lf 130857723322538) (lf 3424613)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 811091) (lf 126454038577176)) (node (lf 26941055131661) (lf 52232641372183) (lf 3178761) (lf 123158187999296))) (node (node (lf 11879456909) (lf 94905178115550791936065562) (lf 6778806307) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 106115691421873) (lf 132507057873069) (lf 3342703)) (node (lf 87650737709102135901454371) (lf 7315529805) (lf 8389615723) (lf 131951865233436)) (node (lf 4228243499) (lf 123159866687688) (lf 3211543) (lf 13422420040)))) (node (node (node (node (lf 22541666230281) (lf 16107823216) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 51132995575837) (lf 3359011)) (node (lf 10537345173) (lf 12685107373) (lf 62129454243941) (lf 3342673)) (node (lf 10805829787) (lf 55530505150469) (lf 140203773452463) (lf 3506557)) (node (lf 26940786663433) (lf 1958095) (lf 141304358887647) (lf 102266124582956))) (node (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 3959840803) (lf 105785658228184424664121374) (lf 3440941)) (node (lf 31338296188951) (lf 11732696719070832476190) (lf 62129453998121) (lf 3244383)) (node (lf 53328528777241) (lf 57729796874311) (lf 9445818464107210014896) (lf 1015815)) (node (lf 32438747504683) (lf 132506252353681) (lf 3187075) (lf 117660227125306))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 66524816023577) (lf 123710025212121) (lf 3277119)) (node (lf 1269787) (lf 1581121) (lf 68726792478821) (lf 3359079)) (node (lf 123705863938201) (lf 876623) (lf 8523817079) (lf 139648178307096)) (node (lf 90673421184014633310388236) (lf 12618104419007622332438) (lf 3195149) (lf 12885884992))) (node (node (lf 11879587985) (lf 104466155389082) (lf 13134568226422340206660) (lf 3375433)) (node (lf 6936696433977169445004) (lf 7121298999747529801888) (lf 62129856929895) (lf 3457393)) (node (lf 55528357404707) (lf 7315628109) (lf 8523833403) (lf 11543085096)) (node (lf 7449600047) (lf 6107586587) (lf 3375385) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ce25784a110bd 0x21cc42a84a710ad 0x103c216845890e7 0x21d618c83c8881f) (w 0x18243bc4b70f0d 0x19120a9c16302a6 0x161a322c5e50e22 0x1c3434748798af6)) (q (w 0x21ee00083630b86 0x1e1a43ec7190d45 0x1754338487f895a 0x220638086d88ce3) (w 0x42e1c5c50b85 0xdc2f0c5e10b8b 0x1c4c2f3488381f2 0x221600080550b82))) (q (q (w 0x3e407a803101c2 0x2226387866a910f 0x95236fc7250dbd 0x2236133888b8152) (w 0x1c5a447c3bf08d9 0x224e33488918e32 0xbba44ac2ef0b12 0x52444a48979126)) (q (w 0x22660e981ee912b 0xf3244dc5d30d51 0xec041489d8626 0x1542e885ee913f) (w 0x7c22f7c67d0ba3 0x1c442eb48a18076 0x175e02a80270bca 0x182451c7070ab9)))) (q (q (q (w 0x10842c448a582d2 0x22a63928714914f 0x1c1e2ae85890e0e 0x1ac2455c7190c01) (w 0x10ac2ca46b18e1e 0x22be09e82f4915b 0x94a458c43308b1 0x94a459c2ad0142)) (q (w 0x96c17948b58112 0x1c8e3928722916f 0x22e620c814508b1 0xab445dc0a904a5) (w 0x1b8e38786e2917b 0x1be245fc08704f5 0x224437d48c18e46 0x231638c86ca9187))) (q (q (w 0x231e22c87178e2e 0x19bc367c6d10d9d 0xbd2465c4591193 0x1c4c34648cd9126) (w 0x233e02a83630bce 0x17d2468c7230d91 0x8340cb45f58e22 0x210a469c25504a6)) (q (w 0x9ac3c148d587e6 0x1e0c0b5879091af 0x1b5e38786d691b3 0x12842b648db8c7e) (w 0x18de389863691bb 0x18f2462c8c50d45 0x1c4c305463d8e32 0xf041e645f78bee))))) (q (q (q (q (w 0x17362e685fc8c17 0x13bc0f288db090d 0x1b5638c86d48bfb 0x1c0432048db8df6) (w 0x175430c46418e3a 0x237e09180608c33 0x1b4438f42038406 0x1b6438086a691c3)) (q (w 0xb16162806091c7 0xc2417f82cd0b71 0x239e16685a891cb 0x161a474c7010e39) (w 0x1622320c1e50c82 0x15ec2c448eb8aa6 0x15d4277858691db 0xfa619883e891df))) (q (q (w 0x94a33dc6f30cf5 0x1c6430948f185b6 0x23ce10480608c27 0x18247ac2c104a5) (w 0x1c5247bc2cf05a2 0x23ee2cc88f98e46 0x94a47ec5630add 0x48c47948ff85ae)) (q (w 0x1662479c27b04fa 0xb0c16249018866 0xb1622285aa8587 0x9e22e9c5d30c2d) (w 0xa7c13d461785a6 0x241634683629207 0x185a483c33107d9 0xb5413d4617839a)))) (q (q (q (w 0x185c03080e981d2 0x242e2aa85889213 0x1c6c352c70f0d49 0x243e44982f0921b) (w 0x1662488c4c10ae5 0x9c2489c54f0aaa 0x15242cd49158afe 0xf041ee459b8b3a)) (q (w 0x1324266847e8b3b 0x24662ba8586922f 0x246e13d84070b5d 0x120248ec3ab0a61) (w 0x2b41f4491f88e6 0x16fc34583629243 0x1fc10280608b7f 0x1a2e2af856c840b))) (q (q (w 0x182491c3bd00c1 0x1d82492c23b0466 0x125a493c5730982 0x1dbc28b89298662) (w 0x15842b1877d0eea 0x1da42b7849d0abe 0x1d823b4c573124e 0x1dda493c573097a)) (q (w 0x19423b4c9270ed2 0x2ac03048a99152 0x24ae2af856e924f 0x15aa496c07f00c1) (w 0x1bcc32f492f895e 0x24c602a82bf0bd6 0x1ab2499c2c104f5 0x15442c346ad8e4a)))))) (q (q (q (q (q (w 0x2b412a49358902 0x22960ab88a4926f 0x24e62c585510901 0x74a444c8890c05) (w 0x624247493b840e 0xd8c2e48690927b 0x1a460c081ba8b93 0x21962b0892110c9)) (q (w 0x4fc49fc023019d 0x250e05682529283 0x182a4a2c31907a1 0x155c1e649478632) (w 0x139c24049498906 0x524064494b88e6 0xc642588486929b 0x2546239847e929f))) (q (q (w 0x18b24a9c3c10791 0x255e24389558daa 0x1812351c8ab0d45 0xbba302c6310e02) (w 0x1a3c1b14631827a 0x18c614186308d1f 0x1e72455c0b104a9 0xe9c22e495984b6)) (q (w 0x2326464845c874f 0x3524a0c0911281 0x1c3c317495b8152 0x25762b185708c5f) (w 0x15434b87110bc9 0x9424b0c3b112bf 0xab44a149638312 0x414043810892cb)))) (q (q (q (w 0x259e12f8572820b 0x18222f3c5e700a9 0x1c3c30145d58baa 0x182627285868c07) (w 0x1b62303c8e10c0d 0x4fc22e46d991d2 0x1916322805491d3 0x25a611a822f00c1)) (q (w 0x14c24b5c329091d 0x25be2c3896d9186 0xf2a4b8c18b091d 0x25d62c58973921a) (w 0xf2a4a8c31912a1 0x105c1e549778aa6 0x162c36c848092f3 0x9224bdc5550ab2))) (q (q (w 0x24342c4497d854e 0xd341f6497f92f2 0x12bc2b9434d87ce 0x94c10688de9303) (w 0x222417a48df84aa 0x62412b4983819a 0x1a5634a8362930b 0x15ec4c3c41b0b11)) (q (w 0x262e28b84969313 0x176a4c6c2d70b51 0x158c49745db8e1a 0x19de3868676931f) (w 0x264601d815b0211 0x16624c9c5630ad5 0x1c6c2c249958aea 0x26660758102932f))))) (q (q (q (q (w 0x15b20e8c4d503a1 0x13ac42b44d5897a 0xf041ef499b89de 0x16242a983c8933b) (w 0x1aa4470858c933f 0x23862a5856a8d53 0x268e25789a18902 0xe661cf83990a89)) (q (w 0x1824d2c0ad01b5 0x1824d3c2d905b6 0x22b24d4c2cb0592 0xe0c1a848ad89fa) (w 0x134c1b849ab870e 0x26b62a28547071a 0x120a4d7c3c10795 0xf921e2c557078a))) (q (q (w 0x13dc2a149b18662 0x3cc21449b38a2a 0x130c28b85448853 0x26de27c8542936b) (w 0x1efa44fc3bd113d 0x26e63e087c90866 0x17aa4ddc40504f5 0x15d42c445eb8de6)) (q (w 0x26fe28e85a8937b 0x186e2f287110c35 0xcee22b833b07b1 0xf2230dc61b00a9) (w 0x10e446749c1878a 0x12d42b849c38876 0x1584253856a938b 0xe0c1c68542894f)))) (q (q (q (w 0x27262dc8302938f 0xa8c4e5c1cf04f1 0xfae05683ea939b 0x16ba4e7c9730b11) (w 0x2cc12949d1888a 0xfd41dc846a93a7 0x1a3438986ee93ab 0x1832346c3630a1a)) (q (w 0x170e07280010b86 0x182306c029113d 0x228a118c2390462 0x13042b8489f8e4a) (w 0x275e05882529147 0x80a4ecc5590901 0x1c94328420380fe 0x12dc25e88568ca3))) (q (q (w 0x277618c834693b7 0x1522e0c5c10001 0x25dc2c445eb8bd6 0x20461f6881093bf) (w 0x278628184730919 0x278e16685b3060d 0x14820e8c20b03a1 0xe742274521873e)) (q (w 0x114e1ce8452889f 0x812228c39d08a1 0xb5c2d74205873e 0x29e00a80a693cb) (w 0xeba1d6c3910759 0x6419543af8722 0xcb600c832c8657 0x92197c019065d))))))) (q (q (q (q (q (q (w 0x4c01340258026 0x10fe1ca843e804f 0x110221ec3950879 0xe5c2884441872a) (w 0x14361cb850c8a23 0xec2191c30b0645 0x5c0c843b18722 0x29600a80a48323)) (q (w 0x64a0c7c017031d 0x12d443b4193802e 0x143e1cb850e90ef 0x237248fc4a1123d) (w 0x4c2eb48dd8ac2 0x21962af88648baf 0x26b2346c3970d19 0xa1c44343998732))) (q (q (w 0x173e2e78000910f 0x22e3c5c70001 0x17a402a40018b96 0x17962f280548b97) (w 0x1c202ac5ed00a9 0x18840bb40718be2 0x5de30f81768bd3 0xd8a120c6470481)) (q (w 0x1aec20043638d26 0x100635c84008bdb 0x13422f8c6e909a1 0x1c242ae44d18dce) (w 0x1576385855c8c3f 0x10020bbc72502ed 0x1c9426844018e4a 0x1886380868489a3)))) (q (q (q (w 0x1bfa323c7010dc9 0x1c0403846858e02 0x17c638085f080e3 0x1ad2343c6d10d0d) (w 0x1b442f646938da2 0x194e38c86528bdb 0x1a0a30fc7190c3d 0x1c3c2f446838e1e)) (q (w 0x1576387855c8bd3 0x18d2321c6730c85 0x1c4437646358ce6 0x179638885e48ce7) (w 0x17022efc7130bbd 0x1c4c48245c18e26 0x90638982408d6b 0x17e233cc70d0cf1))) (q (q (w 0x1c3431245f98e1a 0x1a76379869c8c4b 0x1b0a2e3c6f30b8d 0x1b1400046b98d8a) (w 0x15636280548003 0x178a1b1c6c506c5 0x199430845e38cca 0x18a633286288c23)) (q (w 0x1962327c6650c9d 0x199433146598cca 0x173e33285ce8cc7 0xcb2195c30d0655) (w 0xc34197432d861a 0xcae1c9832a865f 0xcba196c3930659 0xe6c19a432f8726))))) (q (q (q (q (w 0xcce1cd8332866b 0x219219bc39b066d 0xa8c484466587e6 0x1b0e15189ba8d77) (w 0x20a362c477113d 0xdc2368c029077a 0x2ac12946e59396 0xa6c13482ff12d2)) (q (w 0x174436346e78582 0x1bb615188a08dd3 0x1bce10c84dd119d 0x1bfe1df85b108e1) (w 0x1c0642484b70f21 0x252a384c1830375 0x17bc197470b8306 0x87c298470d8726))) (q (q (w 0x1c460df88848e1f 0x1c4e364842b08b1 0x253a38cc4b913b9 0x1f441b8472589ce) (w 0x87401781e490cb 0x8c25f81ba843b 0x10bc21b88ce897f 0x241634186fc9143)) (q (w 0x24262e586790659 0x252e2b285030b2d 0x65a480c5671201 0xc6424149ad8912) (w 0x27762bf894a9377 0x279e41e81830f55 0x27a604884190795 0x12024f5c8db0a55)))) (q (q (q (w 0xacc48049ed8306 0x21f44a249ef8afe 0x1b5434049f18c02 0x10644f8894093e7) (w 0x16fc34b49418122 0xadc2e549f18762 0x13f424b49f5856a 0x28412b49f7864e)) (q (w 0x16fc2ee49f98312 0x7940ee80350386 0x18c6159863093f7 0x210a460c8c10a55) (w 0xfc44c49fd8ace 0x136c23a848093ff 0x2806312819289b7 0x165a501c23f10f5))) (q (q (w 0xb2c4924a05855a 0xae42828596940f 0xf1444f4a098afe 0x29a505c17d08ee) (w 0x282a506c5eb0bf6 0xe542ca4a0f847e 0x4442cc4a11872e 0x10bc2004a13821e)) (q (w 0xf2a50ac3c30816 0x10f250bc3c307f6 0xac41774a198d7a 0xde41e64a1b8272) (w 0xe5422d43798796 0x1b141914a1d8722 0x16fc2e78675047e 0x12f42b946758d2a)))))) (q (q (q (q (q (w 0xdd41b983d08d8b 0xe441cb852e943f 0x5400980cc8a5f 0x288e05380cc9443) (w 0x6da205c40b08b1 0x1c0dc4a258046 0x50c22e40078366 0x171431c81ca8287)) (q (w 0x7c0a380ce944f 0x261615689849453 0x1672515c17d0901 0xed42364a2d8ac6) (w 0x28c64068370945f 0xdc2519c14905dd 0x257c1d74a35904e 0x14ac29881fd12bf))) (q (q (w 0x28e61668252946f 0x28ee13282cd04a1 0x7740f081810069 0x27e64fc81b8947b) (w 0x7c51fc1930371 0x290e26781c89483 0x29160dd81710371 0x1d74523c2610ae5)) (q (w 0x216a525c86d1493 0x21b45258a4d896e 0x740c281ba9497 0x223c4d385ac949f) (w 0x27e40664a51888a 0x29560a385ca94a7 0x295e16682650605 0xc0a348c01d0d21)))) (q (q (q (w 0x281e1328309140e 0x1e6a52cc4ff0915 0x23444e4a4b9496 0x1cc43d188ce913b) (w 0x11dc51547318f4e 0xc3c18583c88f47 0xe441ca8456861f 0x107427485849457)) (q (w 0x2976089827294b7 0x297e15382a50ec5 0x25a2530c01f1109 0x20e2531c2ff13a6) (w 0x13944174a658d16 0x21242d8885c94cf 0x51c17a4a6990ae 0x14242cb4a6b844e))) (q (q (w 0x29be1e183c894db 0x13d627a83630dd5 0x2522375c25d0ae5 0x1b5443e8321030a) (w 0x29c631b85e69293 0x29ce10b82b505d9 0x86c53ac14905e9 0x29e627287d894ef)) (q (w 0x29ee34784770b89 0x11fa53ec5150b4d 0xa2c4534a7f88ea 0x7d40d94a818af6) (w 0x11dc30f41f583fa 0x5ec0ed461f847e 0x46c22c4a838b8a 0x11d44f6410d821a))))) (q (q (q (q (w 0x2a1e0bd85ce950b 0x20ea528c5b114a1 0xf22544c7ff0662 0xf42545c71b0d4a) (w 0x15ba546c71b0d4a 0x38c50a4a8f8a9a 0x225620b8894942b 0xf32548c41110f5)) (q (w 0x5e42ab8249011a 0x1a9436b848708fe 0x2a56341871a9527 0x25e41ee80b708b1) (w 0x105c1e085670866 0x38409a80f4952f 0x22be11488ae826b 0x2a6620b8a8d0b09))) (q (q (w 0x25ba1f4c0b107d1 0x162254dc4eb043e 0xf0c2088a9d9516 0x24409e893e953f) (w 0x184434a493f84b6 0x9c413984cb01ca 0x11fc2ab83c88997 0x2a8618c84b90c23)) (q (w 0x2a8e1e686a30195 0xc22552c4ef13d9 0x2a02553c237054a 0x2aa60488421151a) (w 0x1a5450581850b9d 0x137c2ad854d078a 0x2a8454f83c909da 0x1c5418c84b9128a)))) (q (q (q (w 0x162438d86d70d4a 0x27dc2ca43c5882e 0x159c356872307b2 0x161c461852893ef) (w 0x159c21985949417 0x220438e85869557 0x2abe55284ef155b 0x2464558c8c30a55)) (q (w 0x2336466858c9567 0x26de11c83b7136d 0x952442c0a31109 0x13845424ab584ce) (w 0x94c0ca8926950b 0x249e13489a904a2 0x23e00e808f019d 0x216a55bc3b906ad))) (q (q (w 0xb240cb49419282 0x6342f7832a9573 0x179a2f7c48d0916 0x3e408a80370bbe) (w 0x3ac13d4abb81ea 0x25144718486957b 0x2a0255fc3190972 0x25ce048842112e6)) (q (w 0x12fe12d8229097d 0x322302c6050199 0x2b0609e83cb0d46 0x11fc561c8e30791) (w 0x2b1e43e86ae958b 0x120c1a3819d091d 0x1acc36a86210c8e 0x52445b46218d5e)))))))) (q (q (q (q (q (q (q (w 0x22de273852a8d67 0x188625184730c41 0x11fa564c5570909 0xf041ec48db91b6) (w 0x231646283c89597 0x2b362f285dd0069 0xc02567c3870649 0xa3c1764ad192d2)) (q (w 0x2b5636c858c95a7 0x278256bc4090b11 0x1c5c22b49e1893e 0x22240664ad98b0a) (w 0x137c4674adb85de 0x231e463858895bb 0x25fe1e0841712fd 0x2b7e2828501119d))) (q (q (w 0x233c570c5770b0d 0x2b82379c2190de6 0x15442c244dd89ba 0x1632571c47f15c3) (w 0x26a4568496d92da 0x94a568c16102a2 0x87c4b64ae58242 0x191e32386a695cf)) (q (w 0x52e113814b05e9 0x2ba6156813305fd 0x161c1bf840d0d1d 0x27cc1a2437f8b12) (w 0x140c46049f388fe 0x24141a4494b9296 0x104446749058a62 0x2bb604985c095d7)))) (q (q (q (w 0x23042cb4aef8196 0x137c0be887a9183 0x1664468845895e3 0x2bce20b845891a3) (w 0x23ac4bc4af58292 0x23ae448887d082e 0x1f0a57bc6d91231 0x252a57cc79f09de)) (q (w 0x138c2c3494b893e 0x23e42cb4afb8aee 0x2bf62a9858a91f3 0x151257fc0ab11e1) (w 0x12b42b64b018742 0x4bc2d44b038ac2 0x169a582c5170b4e 0x812583c4450b62))) (q (q (w 0xb34181830115ca 0x1f0c25b8780840b 0x26d458289229613 0x2c2e0a880609247) (w 0x1262584cb090f89 0x144c4944b0d8a26 0x2c2e0b08b0a961f 0x172a588c517160d)) (q (w 0x15cc3e24b138c4a 0x29ee23a8a7a962b 0x2c5e1e6855708fd 0x2c662bb84df0b0d) (w 0x2c6e2d982cd0601 0x9ca58ec9770b09 0xa2c3be4b1f850e 0x47c49647c98f92))))) (q (q (q (q (w 0x23164628456823f 0x231a496c575130d 0x10844d74b218836 0x2c9620b85889647) (w 0x36a249c4930669 0x110c2d54b278056 0x2cae05782529653 0x2cb6239849f0919)) (q (w 0x2cbe28187150dbe 0x1482598c13f118d 0x181c0634b3389a6 0xe7c1ce85a6966b) (w 0x2cae5958060966f 0x2caa59cc2ab0491 0x15945974b2b9352 0x278259dc585165f))) (q (q (w 0x15d459d4b3d8aca 0x127c2404b3b89ca 0x2d062728b3f88e6 0x16725a1c2c10601) (w 0x2c2c17f4b45958e 0x2bdc5a04b47853a 0x88c3d44af789ca 0x2ec4d74b498fa6)) (q (w 0x1b2c356887d0b3a 0x2ee20b84590d92 0x25e25a5c28f11dd 0x2ec06180bf168a) (w 0x2743b940bb8782 0x24421089ce817f 0x108435483ca968b 0x139455946a98122)))) (q (q (q (w 0x159c21980ba969b 0x15d4272894a8177 0xad428585969297 0x22b41f2450b8aca) (w 0x1612456c3311252 0x139420b852b1186 0x1b7c0c48b2c969f 0x14ac15686f904a2)) (q (w 0x140c272849f1296 0x6c1aa4b2d8aca 0x2141294b518742 0x117438b858c96a7) (w 0x2d5609f841b0e2f 0x267e43e8891133d 0x1c5e20d81450e2d 0x1c6c35286d70c21))) (q (q (w 0x2444ba46118b16 0x15125abc3c10842 0x1652599c5471666 0xc6c43d4b598aea) (w 0x2c641bf431b862e 0x128c239896a86ff 0xa8c075810692d7 0x2d6e05883ec820f)) (q (w 0x1825aec28105fd 0x27724e9c9a913a6 0x942371c6e30e52 0xc641e649dd8582) (w 0x22be12d88ae879b 0x9f25afc6d90b15 0x100c229427d839e 0x7360e6827896c3)))))) (q (q (q (q (q (w 0x2962560c4211581 0x173c33e86950656 0x208c1b84a598786 0x1eee3dd837096c7) (w 0x1c32587c4c3161d 0x128c4a8470d8032 0x16062c08a1492a3 0x29aa50ac25b1451)) (q (w 0x15e454f4a2984b6 0xb6e16d8ae494d7 0x24824c4c28b1311 0x974362492187e6) (w 0x1c5e1488716953f 0x270a450c3951141 0x5444249c3872a 0x2b7e1cb8ade910b))) (q (q (w 0xc6a568c2a915a1 0x14bc51b431b8616 0x1bce11586f28a5f 0xec233ac30b0ce9) (w 0xdcc2f286970a06 0x1b42e58679065a 0xe5c00a845908ae 0x24040ff859d0232)) (q (w 0xf2438f86cf0676 0x10cc1ec871b0d4a 0x2aac35683c10ace 0x15d42c487150e46) (w 0x244560433b882e 0x14be00b852e88af 0x73c27b851309ad 0x13e427b8a34839f)))) (q (q (q (w 0x144e25c870889af 0x532384c955129d 0x9a4129414d8c36 0x253e1e089ce8c37) (w 0x1624276840d119d 0x25562ba8b191232 0x2c7251ac0ef04f5 0x184251bc87d1122)) (q (w 0x23da555c4ef0632 0x2b0618483030476 0x2c762cc81ff0b29 0x19025b2c6d7123d) (w 0xf42320c4ef0306 0xc6458b4b67882e 0x2dae0df827496d3 0x13524f5c50313d5))) (q (q (w 0x12f436b84810a96 0x2526049894896db 0x21bc42785b110cd 0x2dc62a4858696df) (w 0x1e525b9c4e5090d 0x2dd63c98797093e 0x217e25284b310bd 0x217c42a84a910ad)) (q (w 0x15d4480485596ea 0x219c272886c90bf 0x5e42404b7590b2 0x7bc0f584d916ef) (w 0x280650089f483d7 0x1e3441784b71069 0x2dee31a81b896f3 0x12cc0c2832116e5))))) (q (q (q (q (w 0x18ce44d863296fb 0x1e624f5c9eb167d 0x219a5bfc79d0d16 0x23ba5c0c79713b6) (w 0x2e0e1478ad31126 0x2e1614784171199 0xc025c3c25d1605 0x97c2b74b8984ca)) (q (w 0x2e364f2882a9717 0xe7c2bd85750f76 0xdac1b6839d06ca 0x2e4611382f0971f) (w 0x15aa5c9c5610add 0x157c2b54b958ac2 0x2e662d9882b172f 0x15c25cdc1d509f5))) (q (q (w 0x2cdc4154b9d893a 0x12742b58b378abe 0x24045748458973f 0x2e645cf4ae98866) (w 0x208c3e8849d103e 0x1a2c12e878a9733 0x2e7e5cc8823093a 0xe7c14289e50f75)) (q (w 0xdac1b6839d06ca 0x1fe41e2880c9743 0x158440d88190986 0x15bc3f28735071e) (w 0x1e2c12e8ba1171e 0x2e6440f8b9f1056 0xac4ad438f9046 0x1f9612e8b9c8e6b)))) (q (q (q (w 0x157c59b85b11055 0x1fe43f2878a8ff3 0xe3c5cc881f102a 0x20621c7c8271046) (w 0x206a3f2c573096e 0xe6c1cf8561092e 0x2036250856a8ff3 0xe7c24b88191036)) (q (w 0xe3c41187f90736 0x1fe612e88fc871f 0x179a40ac25d1221 0xb84468481995da) (w 0xa3c557481b85d2 0x209e04f897c903f 0xf24415c90d0b09 0x26ba59bc31909ca))) (q (q (w 0x2c4c0c94b8f8c66 0x9a40ae82fe9627 0x2e7627585869733 0x1d325cfc375119d) (w 0xe3c41184bd148e 0xe742b18810948f 0xd3c24b48118736 0x35406b81970056)) (q (w 0x9743e8815d156a 0x17c02d839f04b2 0x135404c88230736 0x9b407880891022) (w 0xe3c411836b00ba 0x157c5c6405b948e 0x1eec26a839d073e 0xd941b6882300b6))))))) (q (q (q (q (q (q (w 0x1f4202ec38f06d6 0x208c12c825d11ea 0x16c3dd808900ba 0x16e1b6836b06ca) (w 0x208a02ec22905d9 0x2a4045405f8fca 0x17c130874d0136 0x163202dc05b1046)) (q (w 0x16c3c5405f89d2 0xd3e19483d880b7 0x2aca1b2c5610ad9 0x16321b5c22309d6) (w 0x173c33e436d921e 0x50e1d58142871f 0xf221cdc62513e9 0x19cc34b439d862a))) (q (q (w 0x11641ba845a873f 0x3942fb80a686eb 0x139c25989ec81cb 0x125e259848088b7) (w 0x25e222dc54b08b5 0x220423f44e99056 0x152420b8b368bef 0x16c0a946738a9a)) (q (w 0x18602d806082a7 0x1aea161c05b0585 0x16c47946bb80b6 0x1e2e02d88a48e9b) (w 0x237a3ddc05b1249 0x16c11847d180b6 0x1f9602d88f68463 0x80a408c05b134d)))) (q (q (q (w 0x16c4d4420380b6 0x1b9e02d86e69047 0x1b92452c05b12d1 0x16c1b846e580b6) (w 0x237e02d8a0686e3 0x298a479c05b14a1 0x16c49348f780b6 0x249602d8b0a921f)) (q (w 0x2b42491c05b1245 0x16c4e9492780b6 0x269e02d8b2a92d3 0x2d1a08fc05b023d) (w 0x16c56049a980b6 0x261e2a4898680b7 0x1822102c20511cd 0x146c03049d38a92))) (q (q (w 0x16ac2d4844d140f 0x105c2744a479022 0x2946261898a89d3 0x298e28b84c30a79) (w 0x16b2560c9b316c5 0xfbc4d842038406 0x8ec1de83989363 0x130425b880095a3)) (q (w 0x12ec25788009617 0x215c25a88029657 0x15a443048039656 0x158c41f4b2b9086) (w 0x392595cb2b0ac2 0x2a2c4de40e58226 0x152c25c89ba968f 0xbb44c281b09377))))) (q (q (q (q (w 0x21d62a68874930b 0x182558cab10b0d 0x2ac0304b8d8052 0x20441288253032a) (w 0x8e40ad860c9743 0x56c04c80d48c1b 0x2c962a48b249747 0x2d8a225c44b0b4d)) (q (w 0x2e963d984f909ee 0x1825d3c0ad11e9 0x27ea5d4c16702aa 0x2bfc3dd4bab8822) (w 0x2c4e00b8b12975b 0x21ba5d7c0eb0115 0x164446349fd93fa 0x5242a48417112a))) (q (q (w 0x132e52e84ca9763 0x34c52ec15b0fa1 0x2ece0548bae81a7 0x165252ec0d114b9) (w 0x1e32346cb1d0d1a 0xaa58ec78f0676 0x1b642434bb580ae 0x2ee62108b36976f)) (q (w 0x2eee20d8291118d 0x2ef621981450aea 0x2efe1428bb30f89 0xf125dacbb505b9) (w 0x20844028859177e 0x213c3cc873d0fe2 0x21b42ba809f0fbe 0x27c5df4bc190de)))) (q (q (q (w 0x2f0441a4bbf90da 0x235419d88349783 0x213c4368bbf1782 0xf125e0c86f0fbe) (w 0x21b442c85750522 0x2f0e39e87f11042 0x15c091802b01a9 0x21bc5e18798978b)) (q (w 0x20d4402884f0fbe 0x21b25e1cbc10ef2 0x28412982ad10be 0x1b2435687230b3a) (w 0x10cc5e3c41908b2 0x5145e188d5106a 0x1f7c4378bc10ef2 0x11625e0c267109e))) (q (q (w 0x27044a24bc38276 0x251618c86d510fa 0x94c06a81951769 0x27bc3e340d584aa) (w 0x85c1794255908a 0x24224e0c5cb13ea 0x10cc56549098726 0x4dc0a085ca93df)) (q (w 0x2f2611389f4976b 0x722069c0d101a5 0x27c5d941c994e2 0x2b41f980d514e3) (w 0x3561338a5d013e 0x1e3c52ec25d0add 0x2845164bb390be 0x94c4dc87bf0f7a)))))) (q (q (q (q (q (w 0x9545d982ad0566 0x99c356872314e2 0x10cc174845884ab 0x1e6c3c78b1d082e) (w 0x24ac2b5825d16f2 0x2f0406a82550d92 0x95652e879c81ab 0x24aa06acbc101aa)) (q (w 0x214c3c882e984ba 0x3565e080d51373 0x1f6452ec4b70ad5 0x3545d9c78314e3) (w 0x84c58040d59782 0x165c178845d09fa 0x1e5c39186710d9e 0x12ec38a87210e3e))) (q (q (w 0xa442b58589093a 0x1d842ba8419028a 0x9743cd878d0f0e 0x94c15685bb1256) (w 0x1ffa580c267015a 0x2f045808791102a 0x228a580c3f301aa 0x2c043ce880904ba)) (q (w 0xbd2451cbc107e6 0x28b2580c25d0436 0x5145dd4a2d8866 0x1e3c5de87609777) (w 0x228c06a82e90f36 0x1fe442340d59782 0x228c5e080d50f3a 0x2f045d98bc11372)))) (q (q (q (w 0x81e103819681ab 0xf823fcc25704f2 0x5321f0c0150032 0x89c0a6406980d2) (w 0x1882451c2ed05de 0x2efc3bc46218632 0x2b0c24149b98522 0x234a561c4730632)) (q (w 0x2ef613388d38152 0xcec43640d581aa 0x157432a4bc1977e 0x102e217840a8cab) (w 0x1f42580c28d1601 0x1ee06c80d700f6 0x122446940d9815a 0x2f2e19d884291a7))) (q (q (w 0x2a92469c26711a5 0x21645e6c473094a 0x2f4605480d6979f 0x2ed41778bc905e9) (w 0x105c40d4bb594e6 0x1e3c219878d163a 0x3642b7879b0aea 0x26c06a82e904ce)) (q (w 0x2f0406c88429037 0x3625e0c267013e 0x2f4e1338bc98136 0x2f043bc8145178d) (w 0x210c2198267106a 0x35606a881b17a6 0x3543c18a710fbd 0x1f5c174884e81ab))))) (q (q (q (q (w 0x217206ac0d50f22 0x9543f1481b896e 0x120a06ac0d510de 0x15442fb42558642) (w 0x1b40a645f78d4e 0x29c610d8ad2829b 0x25e2e385f3012d 0x171e2ba8a5b15bd)) (q (w 0xf221c7c38f0659 0x225c4de45838b06 0xa3417645f38522 0x61412a48978436) (w 0x3ac13e837084ab 0x2f1e25b856c9783 0x2f560a2841b0be5 0x2f5e0a2829105dd))) (q (q (w 0x166e1cb83950b35 0x9225e1c4371785 0x2b241e44bd9811a 0x1c6c564c6d70d4a) (w 0x2ce604f8b3897b7 0x9a5eec4371225 0x2b7a2e0c5c10bb2 0x191411645d9886e)) (q (w 0x7600e80ce845b 0xc8a1dbc3b70a81 0x29c219860b06ea 0x1aec11c86ec86eb) (w 0x1bb621085f28c8b 0x17662cb85d90b31 0x2aea5efc25d0e89 0x28a4006837d0436)))) (q (q (q (w 0xf4417a82ef14e6 0x184c43e866b01f2 0x24412d86010c06 0x2f8e2b7873c97c3) (w 0x29b2511c5d51445 0x1a5c35a85e50afa 0x2b222bec3b10d32 0x1fb2536c37306ee)) (q (w 0x1216188830b090a 0x1de23f6c25b0f31 0xc5664ac9957a 0x2f9e12f87ec97cb) (w 0x8ac1d588c905e5 0x232605e81b08757 0x1d6a5f4c20b1131 0x296c2ec4beb8ade))) (q (q (w 0xeac3918891085e 0x105c333866911a2 0x1fc443686b30aea 0x5245f18a9f0452) (w 0x17662b787988757 0x2e2c4364bed8756 0x1e8a5f8c57517df 0x175436b80cd035a)) (q (w 0x2fce2c287210e36 0x228626484ed1141 0x2bb4053885917e6 0x10dc10b82270292) (w 0x15f422e4bf3882e 0x28dc55f831d0d96 0x10dc217859b1532 0x216445084170b32))))))))) (q (q (q (q (q (q (q (q (w 0x165c480856f17e6 0x10dc2f585fb0bce 0x85c113859b0b32 0x10be0a48be30d66) (w 0xa5c217856f0fe1 0x166421b85eb0cae 0x28cc5f1859b17e2 0x9b43598217044e)) (q (w 0xddc56e8858852f 0x105c2c28bc308ba 0x24ac5f887f110da 0x22443678a1d0816) (w 0x2f8c14b87270e56 0x1acc10b82270292 0xa142b787c4852f 0x2fb4519829717de))) (q (q (w 0x14340c585ce852f 0x1bd452781f50366 0x1a5427a8213093a 0xddc2a1853d06c6) (w 0x13f426484d90742 0x105c2cb858508ba 0x1fc443688670aea 0x1b3c2cd892b0816)) (q (w 0x19bc39188910c5e 0xa5c33386690cd6 0x7d65f6814917c6 0x7d420c85f317dd) (w 0x22520fac1490bb2 0x21b214bc575051e 0x2fac0fa82971256 0x21b20fac0d50b76)))) (q (q (q (w 0x1b3c57a43638ade 0x16145a7871f0b26 0x105c2ba84e50966 0x13b45368996885f) (w 0xc645ed85848993 0x233c1d884df09eb 0x15d4205845d0992 0x102e2e8869f082e)) (q (w 0xa84264c2ad1579 0xacc3e2857d8ef2 0x102c1ba459b8ade 0x24fc4a686770bf2) (w 0x2ed40a588af011e 0x19a430086cb0d4a 0x23ac38d88210fe2 0xd8c148892d1256))) (q (q (w 0xad415b859b0122 0x2fac2ec814917c6 0x1d6a047c0d503ea 0xdd606a81f597be) (w 0x72047c08f17ce 0x275c3c7401d8126 0x166e15087608817 0x23a2ddc0151419)) (q (w 0xdd2047c58f05be 0xdd65f382df0b1e 0x163c06a892b0eb5 0x195e1ba85f385be) (w 0x29d406681a70f31 0x94c33885d50142 0x52449589bd0e42 0x2c2458a46b3855a))))) (q (q (q (q (w 0x92445f82b30deb 0x105c15686b30502 0x11f442c46b382f2 0x22fe04e87789143) (w 0x225414082490ade 0xdd432b86b317aa 0xdd62ba808f02f2 0x17ce1ba82590be5)) (q (w 0x29d40d385bb0199 0x1c8433885d51452 0x52420b833b137a 0x96449588210f32) (w 0x191232bc2b7056a 0x10bc5b1886709f2 0x1de442c89cb01de 0x9ec49582ad0f66))) (q (q (w 0x96437a82ad02f2 0xa3c14882e30566 0xdd42f986570502 0x2af43b040ef811e) (w 0x3bc3c082ad05c7 0xacc32b82810522 0x3be2f98375011e 0x1c8433885c51381)) (q (w 0x191403184d90b0a 0x219c35d818502fa 0x1fc43d9877910b2 0x24ac3e2857502f2) (w 0xa5c5ea8be30756 0xe5412c8895050a 0x15d40a488d1086e 0x17cc07785d9082e)))) (q (q (q (w 0x23e047837504b2 0x3be12d825d0eb5 0x97c436418586c6 0x3540c2879a852f) (w 0x23e2c7808f05be 0x24aa0c2c4df0901 0x23c427875304b6 0xd8e16f858f01aa)) (q (w 0x1e421bac1470bcd 0x39a047c08f06c6 0x96445e40e787fe 0x12944f6436383ea) (w 0x127c5a643ab88e6 0xe744e143ff8a06 0x10442c4439d8782 0x160e2c18950885f))) (q (q (w 0xd3a2ecc17917b1 0xa44453434f8782 0x25442b588588be7 0x19162c3871b0dae) (w 0x210c32bc3f107d5 0xc64241819b12d6 0x10ac3cc885908e6 0x1c8c36b89950ad6)) (q (w 0xcd438a871b0dbe 0x2162359c4890672 0x1cd235dc79304ba 0x57c04f82ab1322) (w 0x2b5a39ac7790f66 0x15ac3bc8735177e 0xce435985f31696 0x1aec2ba8259011e)))))) (q (q (q (q (q (w 0x2ad4193893c8d67 0x1e62453c0ad07d6 0x270c42148bd8ad6 0xbc4193814107d6) (w 0xc740cd81a5091e 0x10ac239847f0902 0x66e12e873d0fe2 0x270a468c1411721)) (q (w 0xa440cd88d109da 0x66e12e873d0fe2 0x24f60af809f17a1 0x229c421819b0ef2) (w 0x22f412e880507ea 0x165c285842b0a0e 0x1c8c33886d7132a 0x1c54390871b0dbe))) (q (q (w 0x11cc2ba8259011e 0x229e1fa893c8337 0x1d8245ec8050ef2 0x22f412e8787114e) (w 0x23c359819b0be6 0x66e35d857504b2 0x1284359c4a50f31 0xe720cdc6bb0336)) (q (w 0xe76148842111a2 0x66e1b1819b03e9 0x9743cd436390da 0x2dca0cdc19b06c6) (w 0xd8e18c84e5155a 0x1aee2108a8b0be5 0x2d2c2778183176d 0x1cd42048a9c914f)))) (q (q (q (w 0xf0435d8779177e 0xfc45e9493d8672 0x12e4453893d1086 0x23c3cc88590632) (w 0x15aa4a6c86d0aea 0x9743c9896b896a 0x2e324c8c259129a 0x1e2c06b80dd0156)) (q (w 0x654445499787ea 0x2014506c09b132e 0x264412c808f10c2 0x1e1c506879494db) (w 0x9640478a6d04ba 0x66e0fa819b1322 0x25420fac223116d 0x2d2c277871b0dae))) (q (q (w 0x1aee1e086ba9323 0xd8a506c8910be5 0x2f9c0cd43638962 0x63e1cd818e8337) (w 0x22bc1cdc8930be5 0xa3c1b54a6d8522 0x20660c6881886d7 0x1bb240fc473103d)) (q (w 0x181c0644a9d827a 0xbbc08888a28c0f 0x10945e0411194e6 0xec3a648a38846) (w 0x3ac45181070206 0x6741e380ce8e9b 0x257a0cec47f0b0a 0x924afc01f0046))))) (q (q (q (q (w 0x1b5c00381b91542 0x1c8438d86350d4a 0x40a003c4e50b0a 0x257a012c0eb1146) (w 0x228e00980c1143e 0x228c0dc80171401 0xad425987a312de 0x1b5c3528635056e)) (q (w 0x19c417a8a290e36 0x8a42ba85870e42 0x1e8c530495f89ca 0x18d436b8a4f0372) (w 0x280625987210e36 0x2bb402a801f0189 0x64c05086230c4e 0x1b5c0c487a304ae))) (q (q (w 0x1c8438d8a010baa 0x1c2425f40558966 0x270c09c870c897f 0x1a0c4ca82f3068e) (w 0x1c8438d87230ce2 0x2a442c246238e2a 0x5f41d183a90c46 0x8c18c84bf120a)) (q (w 0x230428285010336 0x5f62ba82290966 0xc2e185831108fd 0x51c4518b130371) (w 0xbcc3d185310272 0x18d435286d70d0a 0x1c8438d871d0ce2 0x8a40cd808f08aa)))) (q (q (q (w 0x29041d743a38966 0x1a5435a86290d32 0x66c047845502fa 0x16142088a5b0a02) (w 0x15d446085050746 0x1e8c5be866b0c5e 0x1a1429886690daa 0x5f611484b30cda)) (q (w 0x1dcc3d780bf0e99 0x171c2088584817f 0x141409c81470746 0x26521d1c8c105e6) (w 0x1c8439186710222 0x2f8449f44bf8e2a 0x28fa280c13d0842 0x4e452a45c7948a))) (q (q (w 0x189e49488068c47 0x4f404886070be5 0x26f458c8b9e8c0f 0x28a450d8a730692) (w 0x8c333867f0e2a 0x21f436a85828d07 0xf0419483470d02 0x221457745838632)) (q (w 0x18d45148a450bce 0x6da34cc6710baa 0x179c120817302ea 0x19c431a8a2914e6) (w 0xd1c1eb899482e7 0x290a0bac6890e5a 0x170c31c827503f2 0x222431842418b8a))))))) (q (q (q (q (q (q (w 0x5c40c743d7927e 0x1c8c4f08597002e 0x8ac10c83910dbe 0x2bdc1ff8a0b0e2a) (w 0x140c27285751232 0x4e41ba4017893e 0x11fc0498a7a82e3 0x63e18c84b1162e)) (q (w 0x5a115c4d90a79 0x5e2818b4d0452 0x66c00b892b10b1 0x1e5c5818866802f) (w 0xffe133896486eb 0x179e11484a70f31 0x179c59684a710b1 0x18c62b6875a8bcf))) (q (q (w 0x66c31882670bcd 0x122442a819b06ea 0x179e2b6886c86eb 0x122442a819b06ea) (w 0x22440ce89e086eb 0x1bec36f85d50daa 0x27ac17286f90e0a 0x66c114894b0a56)) (q (w 0x139423985030aea 0x2fe05f87c2833b 0x66c2c7819d16fd 0xa041428291017e) (w 0x23c281836b002e 0x240a00bc48910aa 0x161205fc7f90112 0x219a0cec41d09da)))) (q (q (q (w 0x21540cd80170ada 0x66c2f340178912 0xdd400b848910aa 0x28a457589bc802f) (w 0x10842ed800686d7 0x9440a689f50312 0xbd415682b700da 0x1c84133867105da)) (q (w 0x2d3448c896f0a0a 0x208439e82290aea 0x1d6c4dc84b30eb6 0x23c22a885916ea) (w 0x99c45d40078336 0x1a0a6c2ad00db 0x1a2003c19b09aa 0x12bc2b640698026))) (q (q (w 0x66c00387990f26 0x41e0208106800f 0x27342c28b630812 0x22fc51a87b300aa) (w 0x1f14140828f05ca 0xacc15a82b712be 0x1cf43f88229055a 0x15d453687791042)) (q (w 0x1540be83a280ab 0x208442c8b750966 0x23c22a87f10e7a 0x135411485750336) (w 0x1e00380170336 0x1e6400bc19b0add 0x276c2b64007800e 0x1c3cb88670336))))) (q (q (q (q (w 0x21b40cd84d4800f 0x1e003879b10d2 0x32202ac0a11339 0x244064417d878e) (w 0x2cc03042e5827a 0xdd613588268167 0x261a1d1c269174d 0x6448443c78522)) (q (w 0xd3e2b4834e8033 0x27ba02dc5b300b5 0xa8c01244d58ace 0x4ae0958bc4804b) (w 0x2f92188c31114f5 0x158c5c5406580ca 0x160e25185828bcf 0x192318c54d14b1))) (q (q (w 0x13945b640138026 0x128e2518ac280cb 0x1a318c3c10c61 0xf041e746398a46) (w 0x1b1c467843d063a 0x17b2382ca170ba2 0x19cc42c45ed8786 0xfc446a884f100a)) (q (w 0x19ce43689fd17a6 0x1c2631c855f0eb5 0x157c2b3858f0ce5 0x275a31cc7090c72) (w 0x2c45d74673855a 0x163c4fe8709917e 0x15244368a6d0ef2 0x148c003855f0c72)))) (q (q (q (w 0x22445ba8b708e1b 0xacc14282ed0cd2 0x8a412d870d0f8a 0x1c2af886d0c72) (w 0x1c2af87990a46 0x10740c746398a46 0xcd20c7c4e5166e 0x44c2dd470d87de)) (q (w 0x5360a6875a8227 0x195c2f9842b11f5 0xa404f83350ef2 0x2b41f880db01b2) (w 0x195e2ba8267011e 0x1c14402808d132d 0x142c42c8507073a 0x19c435285970b32))) (q (q (w 0x1c8438d87990e46 0x10842f981370e2a 0x1cf422a819b0dda 0x15d413388210fe2) (w 0x195c421886100c6 0xb54030808f0f16 0xe763ad806d05a6 0x21644c883191279)) (q (w 0x1de404f8997100a 0x218432b8843073a 0xb54030857504ce 0x53403682d30f16) (w 0x27521cec75b011e 0xc941b3838708a6 0xfd45c68bd3156e 0xe744a688050986)))))) (q (q (q (q (q (w 0x1b416a82d30f16 0x18e4433808f0b1e 0xb56436875b04ce 0xc741cec4ed08fd) (w 0x270c42c8473094a 0x165c2cc850b0a0e 0x1c6c3cc87230dae 0x1bb42f981410e2a)) (q (w 0x21843f8873d0336 0x1cd436a8bce8ddb 0x10ac08889d50cd2 0x99c410873d08aa) (w 0x1d6c3bc815f10c2 0xd3c45e41118f32 0x4442cc872b0d26 0x1e6425f85890812))) (q (q (w 0x219c04784550336 0x99c410873d0c72 0x1bb443082850eb6 0x5343e2857f10da) (w 0xd34015411185aa 0xb7432b80db088e 0xfc455a820d0f16 0x44442180ad1286)) (q (w 0x23c0a6858f05be 0xb54436875b04ce 0x65404d89968057 0x2534402888d04ce) (w 0x1d6c0158267011e 0x4462118b628057 0x10f448a83c10ca9 0x14341b084cf099a)))) (q (q (q (w 0xf120a6c5970b32 0x20843f8873d1372 0x20143cc885910da 0x2f4c1f883f3109e) (w 0xac2a4875b13fa 0x157c00b402b8b1e 0xb56255887e802f 0x207a16ec2ad112d)) (q (w 0xac41a434d894a 0xd8610d8b828057 0x72610d82270391 0x12ae0bc88811375) (w 0x227a25fc417118d 0x28c33f868902e6 0x160c310899d068e 0x96c2ba84730652))) (q (q (w 0xf0418c80230972 0x2d8c212810682e7 0x92083c2a3146a 0x41c012c2d302a6) (w 0x1ecc0b98861039e 0x1aec4538779117e 0x1cf401580070632 0x9b443685751042)) (q (w 0x163c4fe88430972 0x19c418d8174800f 0x12e412d82ef15b6 0x2a542c341738046) (w 0x73e18b84ed068e 0x1de445f89cb020d 0xa0414782910f66 0x1de445f81068547))))) (q (q (q (q (w 0x22fc01241078f66 0x21640038834804b 0x1eca003c799100a 0x41e3bc8107139a) (w 0xac18c8501114e 0xa8c25c88210e7a 0x1e6442c886d106a 0x1de2169c2ad100a)) (q (w 0x96c54e83178e12 0xb4c00388350056 0x10f2003c79910da 0x2b6c33881750236) (w 0x1ad435e817105de 0x142c4ca84ed09be 0x96c2ba85650c8a 0xc6453580230972))) (q (q (w 0x2b6c33881748237 0x5d614282b305de 0x2244539891706d5 0x1a2434086710daa) (w 0x4cc23583a10692 0x10ec204841d02ea 0x26542cb8b470856 0x210c4fe83f90782)) (q (w 0xacc2ba80b50b1e 0x29ac34187230046 0x12e418c873d0fe2 0x201443682851042) (w 0x280a0bac02b04b6 0x2524139819d1632 0x2b6c33480e51122 0xb4e12d828505de)))) (q (q (q (w 0xcbc28481cf0b91 0x1afc36086790bd6 0x15d44ca8597087a 0x40c0468aa2839f) (w 0x2d1c06f80e50812 0x73c2a7854d04e6 0xb4c0998139028e 0x1c8c08d817507a6)) (q (w 0x29ac15586830ca2 0x1fc41eb83190ef2 0x11542ba88210e7a 0x201401184b9050a) (w 0xac12d83610f66 0x1f14159885910da 0x187c0b94007800e 0x2c644de83fb07aa))) (q (q (w 0x19a43918891132a 0x15d41778adb0cce 0x8c12d82850566 0xac2c7884313fa) (w 0x20d2072c8210e7a 0x902003c799000e 0x182c477843b0126 0x224430f89950b2e)) (q (w 0x19a4328872310fa 0x46e1e085750cce 0x163c4fe808f1069 0x288c3904173800e) (w 0x52c4e089550bf2 0xadc011825b0292 0x89c529414b856a 0x2244301862f12aa)))))))) (q (q (q (q (q (q (q (w 0x5240a586690cd6 0xab401184b904b6 0xc5a0a5c2b5056e 0x1cf43f8814b0522) (w 0xf4c01587991042 0x5d65ea83168297 0x201412d81730296 0x2164003884f0f32)) (q (w 0x29a0a5c02b10da 0x13b420684cb17ba 0xdfc48c89bd0bf2 0x19a432887231122) (w 0x28cc56d83d30cce 0xacc14280e517aa 0x20843f8814b0f8a 0x52443688590aea))) (q (q (w 0x8c12d8007109e 0x1e402802b0f32 0x39620883c3139d 0x175431a89f90195) (w 0x13cc27186948197 0x10dc4898b1e8297 0x1d8a0b9c57f01c2 0x18220e7c2a1053e)) (q (w 0x2f44c242d38aea 0xbd400c899d0142 0x1ab433886351452 0x23bc0c187150e42) (w 0x2d14083821b069a 0xadc15a87c50546 0x1c19c82ad0566 0x210c1e0802b0aea)))) (q (q (q (w 0xade2c789fd0336 0x1de43d98025020d 0xac0ce836a804b 0x15d4410873d0fe2) (w 0x1c1c11f8aec8637 0x141c47c4329939e 0xc84305432f9632 0x53405b823f0b8a)) (q (w 0x1ab439186a5133a 0xdaa0a6c7150e36 0x1bdc0a6819d1632 0x17442e580190d8e) (w 0x28a453982ef1436 0x1fc400383390056 0x18e42ba88210e7a 0x163c4fe819b1086))) (q (q (w 0x107419788ce829b 0x5c423983290822 0x29cc1778a1b029a 0x208439e87f11452) (w 0x210c1e0802b0aea 0x5362c789fd0336 0x1a3c08d83210b89 0x26540ce8b190872)) (q (w 0x19a439188910c3e 0x1cf43f8814d0cce 0x210c1e085751042 0x27f40cd802b153a) (w 0x943e282850b1e 0xac15b8a9d06c2 0x163c4fe819b08aa 0x123a08dc86d0f32))))) (q (q (q (q (w 0x44c19580c5033e 0xbd45da80f50cf2 0x19c42ea86191452 0x108438a87210dbe) (w 0x41c09e85f30122 0xac12d84a5069a 0x208439e80070672 0x11cc2b282a30aea)) (q (w 0x1f141f488610f32 0x216415682b3056a 0x1c1f783d3106a 0x7241fe8274818b) (w 0x2654283818b087a 0x1b7c39185ef091e 0xa142b285750ca2 0x174433e832b0d8e))) (q (q (w 0x1c19c873d1042 0x1c5458c831a829b 0x29cc1768a1b029a 0x66c239802b1452) (w 0x53614284a50aca 0x19e42e2832b12e1 0x26f458c84110d1e 0x1b544488255033a)) (q (w 0x53433386690dbe 0x129401287c5050a 0x1fc4003833906c2 0x11542ba88210e7a) (w 0x15940cd8a9d08e6 0xfa443087990056 0xfbc1e9883510b2 0x21b408d80c5000e)))) (q (q (q (w 0xc5a003c83510b2 0xacc2c887c51776 0x163c4fe884f0aea 0x96c0ba4025811e) (w 0x1e642c789fd0056 0xa143f68bb0818b 0x23c01280c50f8a 0x21b40158007109e)) (q (w 0x10ac5ad4007906a 0xae00b8006804b 0x1dba047c2671285 0x1a32062c7bf0542) (w 0x46e50886b51432 0x29ba0a6c4b70e89 0xba400341758822 0xae015819d8f1a))) (q (q (w 0xc442418af108fd 0x157c5c541c982ea 0x70448a42a3800e 0x15d441242b3847e) (w 0x15e421742b59422 0xb8e0e782e2856f 0xba605385cd0cc1 0x15bc4c18563057e)) (q (w 0xa8c171801f044e 0x17a18bc26d055a 0x12dc2b9405f883a 0x24c439d872f0637) (w 0xc5e13682a3062e 0x2122194c5b10589 0x20f442e8a69058a 0xb8c54f831b0657)))))) (q (q (q (q (q (w 0xb8a197c2a3082e 0x17540668573035a 0x152419785890e42 0xcaa197c56f0ac6) (w 0xcae1718a9f096e 0x15cc3348891164a 0x15bc2b1832f05ea 0xab415183170232)) (q (w 0x291419f83ac862f 0xc342e485c509ba 0xe421f8acb00e2 0xadc0228417083a) (w 0xdec2e440458d3a 0x16344cf830f0aee 0x224415b887d0b12 0xcbe25c8858861b))) (q (q (w 0x1c42e38525075a 0x11401c856916e2 0x29c1868417083a 0x18942ef869d0d72) (w 0x196c32f86610bf2 0x9b44c182bf0cba 0x19b4113801f0126 0x19a444886670d5a)) (q (w 0xb8c514866b0c5e 0xe615182ad062e 0xe4022c73d1261 0xe6151831704da) (w 0x21ea038c107109d 0x29e15b890b02ee 0x6f40d3819f06f6 0x267c13c80cd061e)))) (q (q (q (w 0x1b2446385510aee 0x163443e86d30baa 0x2bcc3658891082e 0x2bcc369867105ea) (w 0x13408c811d00e2 0x24c18b82e30072 0x28a201cc1cf055a 0xec2026ca151112)) (q (w 0x233a083c44106b6 0x1120cfc0e506f2 0xb8c01c826d009a 0x11615182ad062e) (w 0x1362bc84110bd9 0x69e47586cb15e5 0xc5c022811d00e2 0xcaa01cc2ad0072))) (q (q (w 0x15bc2b98b250ac6 0xbd433488910546 0x15dc45080a6808b 0x163418783770aa2) (w 0x117400e8589133e 0x224443e8071082e 0x180c367804505c6 0x199c334866b0cde)) (q (w 0x7ec0f981f705ea 0xe61568039009e 0xab401c825b05c5 0x33c03585ea8073) (w 0x197c18686011442 0x1162108091057e 0x29e303855308ad 0x197c17a830d0cd1))))) (q (q (q (q (w 0x108415182bf008a 0x73e12f80a70232 0x15bc33485491419 0x97c0e781f305ea) (w 0xc1c08aba839f 0x186406780f900d6 0x16344bb86ab0baa 0x5421080910be6)) (q (w 0xdf455d4227814e 0x3e41e8806b0006 0x175430c86a5019e 0x24411387210e36) (w 0x5605380150842 0x2244035c9770be5 0x89e17a866910fa 0x562108091002a))) (q (q (w 0x3d406f89030f65 0xe2171c4210c26 0x2441714015802a 0x540f982f485c7) (w 0x9b40e782e30cd2 0x102a00ac2ad0072 0x3d430a86a5135e 0x1084048890301be)) (q (w 0x5412c825b0efe 0x1e4a00ac2ad0072 0x9e40de81e302fe 0x1ddc19487708073) (w 0x9b415080c50efa 0x5fe01a8038818b 0x1a3c2df85c50bba 0x1fa419487ee839f)))) (q (q (q (w 0x16a20f1c7eb0fea 0x1e443cb82e38b62 0x31413c81d10f3a 0x23f4062c41703aa) (w 0x15242b741d1855a 0x7460e88589061b 0x1bbc2e285df02fd 0x73c268850f0de2)) (q (w 0x6420bfc279037a 0x52c43d85e90c52 0x6f40bf84e303b2 0xe42e0417f84f2) (w 0x13cc1e4837d0686 0x140f1817f083a 0x13406680c915ea 0x158c08a8119023a))) (q (q (w 0x15242a5854d0ac2 0x15cc49882a10a9e 0x1b3c51087690ade 0x1c7c2ea86430d4a) (w 0x74438a87210e36 0xa8c11182210436 0x1600a826d055a 0xe627582ad0189)) (q (w 0x7c15f82e91305 0x21ea00fc2a3008e 0x9e40f181bd0bd2 0x4644c181ab0346) (w 0xe400e801f1262 0x1da427584f30542 0xadc57d8b251442 0x224430185870b12))))))) (q (q (q (q (q (q (w 0x153c2a4854b0ac6 0x15bc2b986690cd6 0xab4151800505ea 0x76a002c01504da) (w 0x52c2f18035150e 0x161c27982b70c7a 0x19a4448856f0a92 0xbd43358603003a)) (q (w 0x2c9427580c503c6 0x158c44885870b12 0xbd42b786690a92 0x13c02481f303ee) (w 0x5415682a3000a 0x7e5b785a8800b 0xab401cc59b1591 0x5410d804d800a))) (q (q (w 0x7401a8a82809f 0xb1442140c58bc6 0x31434740c996de 0xafa062ca210d2a) (w 0x3143318049008e 0x9e40de87f10d2a 0x2332023c26d055a 0x11a024c41d09e6)) (q (w 0x1415187790542 0xadc33586030c7a 0xbd4334889115f6 0x13400a804f0092) (w 0x213c4e88842800b 0x29c08c8044802b 0x1413682a303e6 0x142108091044e)))) (q (q (q (w 0x11634e860e800b 0xd2002cbe70009 0x2e0f081dd0016 0xd2023c2a11579) (w 0xdf41e440498bc2 0x5ec024804d883a 0x1a940f081dd0302 0xf04390871b0c86)) (q (w 0x1409e857c8093 0x1fa439c88ce809f 0x3163808572814f 0xb9c09e84c90ed1) (w 0x1e7208ac04f000a 0x1da208cc5731036 0xb9c09e81150542 0x2af2002c04f000a))) (q (q (w 0xa04264404f8502 0x1da43bc4115800a 0xa44170811502f7 0x2dc42b74005800a) (w 0x13ac29686fb1122 0x1aa08ac28f0446 0x18542e986a50e3e 0xa44048842101ea)) (q (w 0x240c3b580df027a 0x207408a8731008e 0xe5c1c882c50b62 0xd6402980510096) (w 0x23f4407835f06ba 0x1ae151882904be 0xf1c1408abd0ed5 0x1b2c448856f164a))))) (q (q (q (q (w 0x1ac4098149143a 0x208400282ad04be 0xf40824005800a 0x54c0308b63084a) (w 0x2162035c51b0a2a 0x14ac3cc81158966 0xf4c00a84fd02ff 0x704576819e8303)) (q (w 0x2a0c8c57b0386 0x177c0c881e1009a 0x1c84321814702e2 0xa142c3871b0d4a) (w 0x1a140bf400b8af6 0x13ac11185870e3a 0xf4c00a80c909fa 0x216200ac7b308aa))) (q (q (w 0x145c4308799069a 0x11545b788670b52 0x19c43f682f4809b 0x88c2c3800b0e42) (w 0x210c1e0804d09d6 0xa1415187b3002a 0x208439e87f10af6 0x230c0c0400b81e6)) (q (w 0x16c41148b750b0e 0xf4c16287990192 0x1aa00ac4550546 0x16ac2d48b290892) (w 0x13622a8b6f10ce 0x1a62035c52316e9 0x25bc45180cb0126 0x19c417a871b0d4a)))) (q (q (q (w 0x96c11485870e42 0x1343cc806b022a 0x2c15580151086 0x15ec14282a308aa) (w 0x208439e87f10f8a 0x5612d8a768017 0xec12b80af00c1 0x1ecc1558899032e)) (q (w 0x146c28a8799002a 0x16f429985390a2e 0x1c842d585af0ce2 0x105c46385890856) (w 0xb7c005884f0292 0x2e3e2857b050a 0x115406488af0f31 0x110403386e8802b))) (q (q (w 0x5442781a708ba 0x3e407a89af01c6 0x19c430c86a50d9e 0x1084390871b0e3e) (w 0x1de409e80911502 0xa8c39e88210016 0xabc15687c5050a 0x2e00287c50562)) (q (w 0x54c212803d0201 0x22404284570ef2 0x21ba00ac0610142 0x2e005806b8546) (w 0x16ac2d48449140d 0x224459240858b62 0x97c53a856f0cd2 0x97c00286f4815f)))))) (q (q (q (q (q (w 0x2b2c40740058016 0x2cac2b740c98726 0xb142d485170197 0x1e4a0bfc25f0b62) (w 0x15cc5c08a9f095e 0x25820bfc17f04be 0x11741b9834100de 0x1b3c1ca8a210792)) (q (w 0x1c7c46385d50d4a 0x105c05787210e36 0x3142a68b250292 0xa1412f856f0ae6) (w 0x12fa057c5230af6 0x16ac21580c50292 0xac40bf80af0b7a 0x14142857b055e))) (q (q (w 0x2c12f82ad05be 0xa8c005825f0232 0x54c212888e800b 0x150c27c87b28017) (w 0x150a057c2130436 0x23f43c7417f8462 0x3340d685728303 0x1c8433885d505ea)) (q (w 0x203c05340cd84be 0x251c563834e814f 0x67e1ca80c8832f 0x21b43cd8a4d0ae5) (w 0x2a3c4f441a3800a 0x6ae362879a834f 0x6b625981830365 0x1e6a0e7c3c30795)))) (q (q (q (w 0x189c43141d1978e 0x15cc24e84a1096a 0x76e581886283b3 0x1600282970345) (w 0x68e43688eb109d 0x17e02f82b70de5 0x28ba0f0c30d1129 0x169c28a8371084a)) (q (w 0xbb409c805e83c7 0x108c0f1422385de 0x2af20f1c153111e 0x2b043d9422785ae) (w 0xbb45388213015e 0x2d8c27b87b2852f 0x84c057821b0a86 0x78600281e0815f))) (q (q (w 0x1abc31688c907b5 0x745d5858a856f 0x19ac31e88910c06 0x15ec00282eb0cd2) (w 0x2f34287401d8436 0x18ec31f84d10dae 0x1bdc23a81c3147a 0x5c42e888cf0bbe)) (q (w 0x4e4277821b0af6 0x162c20e801c857f 0x1417586691122 0xada00ec21b0af6) (w 0x188c00c86250326 0x1b5c0e081bf179a 0x86c38d88910092 0x60c00e81390782))))) (q (q (q (q (w 0x644138401989de 0x8542a7854d02e2 0xbbc1768a1b0ade 0x1c6c32886710d4a) (w 0x15ec00287150e42 0x5c616b82508093 0x1c2a023c2d7008d 0x204404241918952)) (q (w 0x23cc1fc86ff010b 0x85653e83708327 0xf9a162c39b05dd 0xc44142e18e1a) (w 0xb8617083ec8007 0x142b785490589 0x12741aa42c5827a 0x147c2d442e78626))) (q (q (w 0x2f5a174c0611022 0x1443681a30cd2 0xb92186c84f0122 0x21f40d3430f8d46) (w 0x24459141a78cd2 0xca64a0879a862f 0x2332195c8cb05dd 0x444447433f89ca)) (q (w 0xf42005c1530016 0xfb418c80a1061e 0x4460488335100a 0x1e6436f84a50915) (w 0xb9422b85ff0a9a 0xf941f383270142 0x11cc27e811107de 0x1de42108b1110c2)))) (q (q (q (w 0x2c1c28d8a470016 0x21642d8844514fa 0x15840f187748223 0x111458880b30ade) (w 0xb142d88b070a36 0x1114588811105c2 0x21840c581768223 0x145c3cc887b037a)) (q (w 0x24c18e847d04f2 0xb5c4f282a10b1a 0x1f1444881a3133e 0x15ec21586670cd2) (w 0x15542a885770af2 0x22543bc832b05de 0x213c1868149082e 0x1cf441087f110b2))) (w 0xa9c111000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250518020),(1,212522434562944746281074361075133893447712007220436998),(2,46733606772761),(3,8523808833),(5,5192893616364225664006759050780792),(9,23576857594766550171230217),(10,2509112895289484175897780696085050870360113177),(11,69827109232705),(12,10518682723229204427034882852777660108833998242391380927092873252164468742),(14,6277763837072011640958558318390779120591811592222445882515472),(15,77077802506364902121013344),(18,14430027871),(19,9740205152083120300036),(21,1040449),(28,855786741590982684),(34,2760987),(35,17114292381),(36,285109466728266335216045252002986802454947355674411014),(38,631417429123506774149325324400),(39,104466155282493),(42,12618253054838091456582),(45,9408924951217557668000),(46,96718234826099057001693225),(47,517249969199383362370649543304339792314374),(48,11678236816),(50,1042383296474774176751472156708),(52,237708063293524588113074257929),(53,139646030323737),(54,1556633),(56,7010604987117088374812),(61,972878684850667668),(66,140203907621008),(71,14429962393),(75,19948530528352378747404292),(82,152834129723415),(83,529870376669163829950157144080),(87,5192893617572893166124268519825449),(89,118209178165392),(93,38388006895679902000291865),(95,1035932380517851309),(98,123153423269944),(100,12618536781615085559887),(101,126458199482424),(102,943346882339850080107687518230),(105,119307817427097),(106,1144037463540572278),(108,972895729361297556),(114,4612235507615410913300),(115,1270060728543592475),(116,103366643671197),(119,83567246254121),(130,990895282853224588),(131,58160540017211639728937772162989932560),(134,1585320401322631191),(136,42374030983496675554675291490611560473),(137,3173191286739557343248),(138,65978281828393),(140,139646433435704),(141,34894767854672817308930610306929878352900552933406),(143,97318457319579),(149,7379557918178389729428),(154,703177749821822150881258446868),(161,12987016787981905403921),(165,123315045777652445849600045),(166,684613670861053976),(169,42374030958710673753558916099102670873),(184,140200283406502),(185,7748657933326583041130878101348381),(186,1531292598890307652),(187,124825206662251983023669283),(189,10469441564),(190,693274532661376265765207089174),(191,77380144857966262831390878),(192,117655864803368),(194,107599010113662765448839204),(199,266421884743334269874449421134515372553545868600614918),(200,13134590743870720811049),(201,631422266597839331567936471192),(203,31133566520765790011596820),(205,572022029566877753),(206,8523513921),(207,1540348728224424015),(211,97020761573035725839114265),(213,68177842020408),(214,732894659137843766874228465702),(228,32522202727454805609114327590433621947407552004100),(230,855787295844196525),(231,1531274456948449300),(232,558512882167095352),(236,8781618521183473147960),(237,1035896092136767529),(240,309521583406439603263450316825),(241,633902378027459208859870273681),(245,7221003337553885376090680167538786),(250,111225344864159682825560109),(257,9445881514501053227169),(258,1153061705292939448),(259,15436439719),(266,9445881516150321004748),(270,742796666782169733297973993489),(273,34714232176000669737147809066522300430810171514886),(275,140200350539933),(277,9445818464106941382765),(278,2271823009066154195719340926566406),(280,132503030833310),(288,234973840418213119626451051676680377726988453131894788),(298,107598235323386772274356229),(318,1058449279075852442),(331,239475815130165513128504172089825028486150618154991657),(337,8523358233),(345,94905362591999278646140963),(346,210015244697679),(347,4638682961921349671378683416866861841545175065),(351,3478901454028318432566638429071898283896890787558660163185891365187878918),(353,106115691405456),(361,14020097521898996146236),(362,109959283810407),(365,140200081891487),(366,96721112518171256150106141),(369,1148550412104376510),(371,7674750867049053757509),(372,1153061707842830480),(389,1603340847951945795),(390,554633408510678061525558861849),(392,30529029805962833669701636),(395,12544348967910376710169),(397,66527231934505),(401,11953940561512800755716),(404,37480279459249908328144921),(406,179227241021511),(407,65977744695337),(409,14362935495),(410,15436677319),(411,15436792007),(413,4686035998007800537148),(415,2535581005434108737881447718060064),(433,309521886228262385869476298788),(434,66527433646136),(438,309517654212968341339722088480),(440,15705260236),(442,106113879220377),(444,1531270608053706772),(455,30830265051111517839212548),(460,77380144830936419401334960),(462,107599010100150317097787460),(463,3006801),(465,118210453528729),(467,12987016787981905764384),(469,13134568225872583958569),(471,12396644407632368042000),(472,12396716465226405969936),(475,72846562344937562689634449),(482,170161456236168507727740851050985552158726),(483,14020088511400132485149),(486,12544240880419607224340),(496,1540295950055694343),(500,127008090284233),(501,999917878962077849),(511,14429659199),(512,124826092304153396034289690),(519,12986944727088997072925),(532,121510666272797),(544,12913288357382577635358),(549,1153061708313092311),(551,1008928926708973726),(552,1144037465621479582),(553,1144036915530088606),(557,13134617770966043172905),(578,195720318050340),(585,128106528039079),(587,107598567396306946577735716),(593,31133566511757491043901476),(595,8121098343),(597,128454456295582560663707689),(618,12618144956902162473030),(619,1085497816955330684),(621,13134590746069945851940),(628,37783433354953238615048212),(634,309521886043794948981476892708),(648,13503584176538450182190),(649,732891031327367254858969456648),(656,1144045712696983726),(663,500914421643819637894367853433639535886352),(686,15532708014095745040434),(704,124826276785104381853261853),(718,12618104422856248696854),(733,3173191286739758669840),(737,222849155601905811259270414340),(738,1787965338231554052),(741,14610172612439680614406),(743,1842008533760000004),(744,15089787958356128956422),(746,3547417),(747,193140408490553001469529890820),(748,103366441345045),(749,3252489),(753,3350797),(754,14351918195407746891782),(755,66526292484121),(757,14794640053176776130566),(760,128452869835063674763231274),(762,3186967),(763,12581233460404688822340),(766,2535558722512516134796365530431500),(769,3449113),(770,10957618198956470353928),(772,14020088513050473963580),(773,1531271707766587412),(774,8892235962171398496401),(776,2535603290470878943056946704973884),(779,103366643802285),(780,3547421),(781,106115624018070),(783,126035018231859363464044579),(791,3449129),(792,267897727131297793740453417331652345778334388377927684),(793,2793769),(794,3547433),(795,3219755),(798,3416365),(800,309521885785355860172880551948),(801,3547437),(803,2941269),(807,3350841),(808,3383611),(809,3416379),(812,3350845),(817,3350847),(818,9371914373875524116599),(824,3547457),(825,14429913151),(826,37726371519691933227391263385283329548183045980164),(827,3252549),(829,3285319),(834,3481969),(835,3514697),(837,69827109388344),(840,732891937394506636878170759173),(841,3514711),(842,15053020595190753755202),(846,3285329),(850,3449173),(852,37782916742528135302717465),(854,3383639),(856,3449175),(857,65977744941157),(858,14499618272979467206722),(865,8154447273364171366557),(866,66528037240873),(871,3514721),(872,72845197015620544632070284),(874,3416421),(875,3449189),(876,3121509),(879,3383655),(881,13245334264205453803579),(882,8043699254927570722989),(883,869297544030847129),(885,66527433334825),(896,123153423343712),(903,111225344855152482161369129),(904,12961311744027297408778765592730583044),(905,1855605648533454880),(907,4612172460518827106333),(908,99135643833548586854195208),(913,3383679),(914,107598567364772951415431204),(948,85770027597852),(977,13134568226422339739683),(989,132504104607902),(996,9371783744745506840637),(1000,101165875511440),(1010,140200686117008),(1025,131954818097257),(1030,66528373170277),(1032,17114325136),(1034,66525352960041),(1036,1148604086690391910326309312124160697625083910),(1037,1143983582705688617),(1041,12953575568),(1045,1535796200598241372),(1071,14093884498192760496190),(1074,1053962173263904832),(1081,131956831363177),(1082,12544321954009664102473),(1083,109959283810405),(1084,1711436585125773371),(1085,262470492037476332791580901380),(1086,3416405),(1088,3481957),(1090,1764762774112797123438590556241924),(1091,25942680003081725013854013281011702741382419578886),(1093,12349391001),(1096,3416445),(1097,3121473),(1098,2535603287145631800695834573996057),(1100,584378427639960483573290868876),(1101,3514709),(1102,1531332185201221714),(1103,15237560108916392214578),(1106,106114751766686),(1108,3121467),(1109,14429913254),(1110,7748454942596602562964509877551222),(1112,12987079838376689066016),(1113,12348547095),(1114,12752191643),(1115,111225344864159682825420845),(1116,12986944728738130567197),(1119,10000203804),(1121,3121521),(1122,29319919527918515348176964),(1123,37783433305411993916112928),(1126,309517654212968340239942025248),(1127,2150158270771006118235229424582662),(1128,96716463925156081215709201),(1129,1253479),(1130,977391630326628438),(1131,101715093749800),(1132,725163659089149992),(1133,13614183572338788548676),(1134,66527366520888),(1135,1153054008711544992),(1136,8121024611),(1137,2924885),(1138,72543814187520866886484128),(1139,140754603065537),(1140,12986944727638283100185),(1142,1711436584052031547),(1143,14020097521898190503981),(1144,140200081875094),(1146,106115422945430),(1147,64986884103286065670234272),(1150,8120885304),(1151,140200283406486),(1152,14093884496543493054526),(1153,104466155413658),(1155,1040453574143320214),(1158,3121493),(1159,127006546272400),(1160,66525352886313),(1162,94905362591999278646181930),(1164,1711437685778645052),(1165,9408911454712460968123),(1166,111225344855152483302244369),(1167,13134626775416653520932),(1168,127008023060633),(1169,77380661380308376332140718),(1170,106114550341789),(1171,9445602261634053841053),(1172,1071984270166909129),(1173,8523817016),(1174,14020097521897922068509),(1175,66528373252197),(1176,311984466277949301900057903110),(1177,106115490078874),(1178,940942028867007175288410308644),(1179,118209849376921),(1180,7708197100478522779962659396091940),(1181,128655344099495),(1185,118210252177561),(1186,126034354072506568654004260),(1187,12544240881519320178708),(1188,126034354072502717410123781),(1191,37783433282890147018801172),(1192,13134568225872584286281),(1193,1531274456680013892),(1195,10957852425724612870180),(1196,1143983578947199001),(1197,828750302635262088),(1198,66527433515064),(1201,12752191527),(1203,66527433334809),(1204,968380035106193552),(1205,66528373153865),(1206,309519165960714326864380264496),(1209,4612068869479650795545),(1210,309521886043754412736338427924),(1212,12544348973407935283220),(1213,309517654655852345188011106340),(1214,869295894159401108),(1215,37783433305408145155653652),(1216,66528037609528),(1220,1711436584387567645),(1221,1148550411701772486),(1222,140754603065531),(1223,66528037609559),(1225,8121024599),(1226,14093884498194169839678),(1228,8117414171977224265876),(1229,131949784834093),(1230,12618104419007823659030),(1231,15385147558010427047996),(1232,13134626775416720629796),(1233,13134626778165768134692),(1234,7969961814928219381896),(1235,106115221536912),(1236,58337681401428164509810845),(1237,8560284664479895593158),(1238,11678310503),(1239,1531274456680013844),(1240,1040455223880638665),(1241,77380661380310575825158317),(1242,77380661380308376802107568),(1243,9445818464105129156753),(1246,1711437685778513980),(1247,1153061708111863998),(1250,545000432876462136),(1251,9445818464106203160752),(1252,628946083771160701615421718688),(1255,37783433282889047305846804),(1257,14020088511401206521916),(1259,14429962424),(1260,13134568226422339821604),(1261,131949516365865),(1262,106115422945446),(1263,114860497212360430753120276),(1265,9408924951217289167008),(1266,140203706269883),(1267,963864884028973093),(1270,107598382910851810972770345),(1272,2271892346101135253292025345753104),(1273,267426484283635819374929559620),(1275,1022608598670229541841816707154),(1277,224496517633718386492145986908729745885438107503951876),(1279,4787228084364564846807963481251985),(1282,14094172729670101811310),(1284,14093884494345543311407),(1287,562205623273948927328412147479558953918485),(1289,14093884496544901898271),(1296,1261038684137005063),(1298,732891938021731961982089986073),(1299,262463237744553761434945765380),(1301,193520556802127),(1302,103367843595034403728433174),(1304,128657491853396),(1307,15385147566806989971476),(1308,140200686059670),(1309,17114341542),(1314,89464347826477860678557704),(1316,684615321202262057),(1317,1245308),(1319,732891939054749633958316810245),(1320,1148550411634417862),(1323,1153061705292939424),(1326,66528373153833),(1327,106115556016156),(1329,77380661380311127124738249),(1330,1143980832785596472),(1331,68727060930644),(1333,562999986905186364),(1336,96718677547956825762406441),(1338,96717644530287598515912729),(1340,864759855516065856),(1342,1153061708514549982),(1343,13134568228071808999492),(1344,1711436583582261277),(1346,13134563722822712401961),(1348,8523404677778193956936),(1349,1715922041267961924),(1350,1715922041267847188),(1353,1042402339380700344102528131140),(1355,7140255034235639892578951104208921),(1356,37783433354953238614933524),(1357,309521886228275893918706802729),(1359,66528037314601),(1360,881516070650809633274893770793),(1362,107599010100150317097525289),(1363,9445818439364708245664),(1364,4612068861783069401113),(1365,2535603289261842402441629530554413),(1367,309521885896220999688657412137),(1368,309521886228302930912586727472),(1369,314474553079809162984064254000),(1372,126456790769831),(1378,267426484283635825972804730948),(1382,1582216129874555527191914881269764),(1383,1810629),(1384,633898146455031147735266369681),(1385,96718677547956825762431021),(1386,1607853793696514108),(1388,37783433354953239219109968),(1391,2576145827663652890332513010057222),(1392,1711436585126092892),(1393,940942028867007175288410570820),(1394,104465953988767),(1395,2535581007550171765673003126726697),(1396,520009946601979083047069390682692925489239),(1401,12987070831177568526368),(1404,837764097080401978),(1406,14020088505352483135548),(1407,140200081875097),(1408,96718529973994889230417949),(1410,1153061708514517151),(1412,12483108922),(1413,109959283810345),(1414,1085496718383702182),(1415,1085496718316462281),(1421,9408924951217557668016),(1422,7895778489426350932008),(1423,777463219196379063835288641562),(1424,37783433305411991768399901),(1425,12544348967910376710164),(1427,65289373785569761890058384),(1429,15436791927),(1430,55615273738279747003916336),(1431,14056991003448674394150),(1432,309521885637935054160797081625),(1433,633902075796035834800296558766),(1434,14056563113100126093320),(1435,309521886228262389718572482633),(1436,828757450199113881),(1437,38388006967746293205270566),(1438,13208440776058035019814),(1439,13134590746619634556964),(1440,13134644792563942072356),(1441,9445602263834016809136),(1442,37783433251362199170162713),(1444,864785694039113777),(1445,14020097521898190544941),(1448,8560194582591138570249),(1449,12752191637),(1450,37782916796570231319535641),(1451,309521886043731894736724926489),(1452,14093884498194169970782),(1453,14899929286),(1454,7121298997547969544253),(1455,13171538285659498971196),(1456,1144036915731415198),(1457,128657491853432),(1458,15532703504998895231012),(1459,12544348973407935168532),(1460,881516070650823149021578207252),(1461,777463219196383572382852685850),(1463,1157494381520748640),(1466,16107110509),(1467,13134824933800324931682),(1468,860244),(1469,130870057148278909912268808),(1470,107599010140682712871411717),(1472,16107044969),(1474,2535568624824531810044838058237984),(1475,66527366225961),(1476,1153027620231151792),(1478,905319193217540233),(1479,1337619672703082516),(1481,8121016376),(1482,8121024615),(1483,8523817064),(1484,7121298999746992775321),(1485,130307833036845),(1486,14020088513050473627693),(1488,1148544910921769104),(1489,6789108968389319205000),(1490,1085497816954896428),(1492,106114550341785),(1494,9408924951217289175193),(1497,105561237405760),(1500,309521886228262385870080385053),(1501,4612235510914549817373),(1502,1884313),(1507,545000432876322857),(1508,118761685713049),(1509,64682217385393313702125628),(1510,13134644787066249257001),(1512,972878685320454292),(1513,14497276057),(1515,96718677692073663508447261),(1516,103366442385429),(1519,684613668176338968),(1523,4362543129),(1524,4848080273700389191806966281101452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29420c5c4b50ae5 0x212c0c587ff1512 0x54c0f088491726 0x88a088c3d30222) (w 0x1b7436b86710e36 0x5f42c64153800a 0x19a433588910c06 0x1e620bec00505de)) (q (w 0x88e00281a380ba 0x274c02f852f091d 0x19b436f88910d0a 0x51c11186670cd2) (w 0xc744a8817d0272 0x20843f8815308fe 0x17e24f84730e7a 0x51e39086710345))) (q (q (w 0xf9c19380a100bd 0x254440283ef07ca 0x2dd442c844508aa 0x20843f8886702a6) (w 0x63a02fc1110e7a 0x15442ab8609121a 0xc642588a6b08fe 0x17c43089b1100a)) (q (w 0x21645ba886702a6 0x44439e88210fe2 0x21cc2b9405f888a 0x26c4401857282fb) (w 0x444222805f02fa 0x5f6449858c80bf 0x213c0a4841705de 0x21220c7c00516ea)))) (q (q (q (w 0x63c0f0884d1302 0x76202fc11100be 0x15bc2b088630a2e 0x44602f886d10b6) (w 0x21b408881ab10d1 0x904246405f80be 0x2f344428411031a 0x187c4a48317135e)) (q (w 0x194436f887d0daa 0x11cc1e086670cd2 0x44605184a50af6 0x29140dc818d1109) (w 0x22140e38274831b 0x194433a861f0b86 0xc840c6862b0c5a 0x26bc30583790822))) (q (q (w 0x28c252857b0782 0x18d4527818c8147 0x4f405e80a30d56 0x1294002811105d6) (w 0x1adc33882968147 0x1e6405780a30b3a 0x142d482d70f8a 0x1fc4410873d0b62)) (q (w 0x2cac04283bf00c6 0x218421581970886 0x28e02f884310b2 0x1de42468647062d) (w 0x6243cc804d094a 0x5412982570486 0x13f428a85a516c6 0x148c15184430146))))) (q (q (q (q (w 0x15c02c88430782 0x11cc02f8b2b010a 0x3e2026c85910c2 0x186411f80cf0006) (w 0x13bc276889f0baa 0x15ec4ba86a10d56 0x1f1409e8421062e 0x16ac00582d70ef2)) (q (w 0x1cf42d8804d14fa 0x18c42183c10fe2 0x17c595808500b2 0xe42c886108e6) (w 0x109412982430211 0x14545b18015007a 0x115429182a3003e 0x15c02c88430782))) (q (q (w 0x2443bc8163011a 0x2e40c6400b810a 0x19ac356862f07ba 0x20640dc40158cce) (w 0x1adc35786350c3e 0x4e406080b70b3a 0x1e64057801505d6 0xb5c3e2857b0d66)) (q (w 0x10ac221800b0b4a 0x208439e85b1000a 0x210c1e088590fe2 0x2cac04283bf00c6) (w 0xc049886100be 0xc048877903c6 0xe04280590b62 0xafc06f865316d5)))) (q (q (q (w 0x22fc00e8101056e 0x108420e81830ef2 0x25d43d984090822 0x1fc11880770f32) (w 0xc9c0c484d90426 0x262c24c853d0a8a 0x1cf429180050546 0xf0442c87f11042)) (q (w 0x15c031805f1086 0x169c2158085077e 0x16a416b87c50af6 0x2e2d880030a2e) (w 0x8c0c48b7b0d55 0x2014057849b128e 0x127426187990666 0x216402f88430016))) (q (q (w 0x169c2218085077e 0x2e2d880030a2e 0x107415b863d13f5 0x60c2c5801d0822) (w 0x1e6419c87b30032 0x62426c82130462 0x14f42a283270666 0x208439e898b0932)) (q (w 0x210c1e088590fe2 0xefc02b806300be 0x15ec2d3842b010a 0x145c2d482d70f8a) (w 0x24c04885b10006 0x18cc1e440158016 0x8c20481890372 0x64c057849b0632)))))) (q (q (q (q (q (w 0x130c3cc8333100a 0x1de40b18015093a 0x169c221800b0122 0x2141df80030a2e) (w 0x2d442188590782 0x1f12001c5b100be 0x22543bc857b008e 0xc002884f061a)) (q (w 0x60c03887c48007 0x22442c389350af6 0x1e6402e84b30cd2 0x51c304400b90b2) (w 0x2c16b87c50af6 0x2dd40a983c10d52 0x1fc4433884310b2 0x17c002873d1042))) (q (q (w 0xc0c784550006 0x1242c3400390da 0x1efc118857b0f56 0x298c16b892309b2) (w 0x1641df82e30ffa 0x145c0c58b0500c6 0x78441d85b1010a 0x203c39c8b93107e)) (q (w 0x2e02f87e90006 0x20f400589811081 0x2e001805f108a 0x2a00ac4ad0f25) (w 0xe5f3800311fa 0x1e7418d82a310de 0x256400182a310ba 0x1de2001c2a30006)))) (q (q (q (w 0x1f141488281044e 0x154424b400b850a 0x2c00140198b0a 0xb5c027400b90da) (w 0x8641d8401d8006 0xf608685ba803f 0x2c1428b090ae5 0x292a00ec003003a)) (q (w 0x2fa00ec01d016a 0xb5c2d885a90a2e 0xc1488768808f 0xedc03040498016) (w 0x4a437284d70986 0xca44f2891b100e 0x76c16b877b0a2e 0x21440d382f30426))) (q (q (w 0x1e6c54f8869008e 0x1ed416b86171206 0x1243bd813d051a 0x740058281000a) (w 0xa143b240058006 0xa0c3bd400b8522 0x74002800b0f8e 0xec03040058006)) (q (w 0xb5c01c400b9132 0x1f14142879a803b 0xa443cd401d803a 0x96c12f801d0073) (w 0x1ac001c003000a 0xa8c0018118800b 0x206c2b94005800a 0xc4ac8004803b))))) (q (q (q (q (w 0x163c680038546 0x352023c26504a1 0x2f7a024c1691752 0x9843a4404d84be) (w 0x2be2026c04d0f06 0x13e2c4858d0af6 0x60c27789570a25 0x24d202ec4b90436)) (q (w 0xf1c2b7405f89de 0x332035c6691122 0x11743bf806f007a 0x23f41e3871f0d9e) (w 0x29d420d81490ade 0x1e9c12f829100d6 0xa440358a7503e6 0x75c07b403d84be))) (q (q (w 0x1b0422083fd04ee 0x186451085eb1262 0xe5408e86510baa 0xf1c5dd87150e42) (w 0x15bc47e854f0a92 0x24ac0a4803d0442 0x1ac53a81f30836 0x41a01ec25f0522)) (q (w 0x179448886c10d2e 0x1bc293822d0bd6 0x17543678a2108ba 0x1c8438f8395023a) (w 0x23f42a483c71776 0x24ac0a4856f0ae6 0x1ac53a81f30836 0xf40ea825f0522)))) (q (q (q (w 0x1be10f81ac807b 0x13ea038c8e3128d 0x15b203bc36706de 0x21625986d708b6) (w 0xae413881f90b2d 0x28e27784f48127 0xaec13981170b31 0x2de1de8544815f)) (q (w 0x2e643e889113bd 0x2f62bb84df0b09 0x2fe27582930b19 0x22c2060c6d91799) (w 0xef459940cd8d9a 0x2632080c07d00b2 0x226c1e841078a2e 0x10842c2871f0122))) (q (q (w 0x7941be8486821b 0x13bc5af411189e2 0x4660b38308822f 0x9cc48a80e10e21) (w 0x45c5e641398afe 0x4f6054861a822f 0x23a0a3c41b017d 0xe2c1924149859a)) (q (w 0x354026892a82a7 0x58e22a87e30abe 0x1340c5c31b0fb1 0x63e408806c831b) (w 0x1f340b1818d0c1a 0x58e3f08a790fba 0x96435384ab1671 0x105c52e857310ea))))))) (q (q (q (q (q (q (w 0x1342b941938982 0x58c26087d90326 0x1f620b1c7e10fa6 0x1f840b187a109de) (w 0x65e2a48a5c82c7 0x96436b8b770491 0x65c2c2818b0e36 0x23840c6809f0542)) (q (w 0x1f4c20b8163096e 0xfcc3e641978fc2 0x1b5c3ea8aa101b2 0x1c6c12c85630d4a) (w 0x15ec2c2818b0ad6 0x105c25b81970f72 0x27c0b187e10fa6 0x24e20b1c7d9031a))) (q (q (w 0xf620c5c6d51122 0x12c423f418d871e 0x224402f419789ca 0x60c58086690daa) (w 0x17a0d1c291096e 0x17e44886d50306 0x6ec08781fb00d1 0x18d433882ed0366)) (q (w 0x9cc4548586834f 0x5ce15d81728357 0xc0d6cbbd0ead 0x1ac5eb41b98fb6) (w 0x6e4418403d807a 0x71e05488fe8373 0x275a0ebc09b12b5 0x22aa0ecc2650582)))) (q (q (q (w 0x6e413289d71572 0x6b2065c8610196 0x32c3ca886104c2 0x33635280cc8197) (w 0x1c920d6c41911d1 0xa245ce407180e2 0x76e10f86908373 0x7862bc840d0b09)) (q (w 0xc0c184823b0585 0x3962bc80e483c7 0xc2418182350585 0x7ee1f989a483e7) (w 0x6210cc41711d9 0x148200cc71f0db6 0x15ec0dc42118422 0x88621589948373))) (q (q (w 0xf220e7c411039d 0x122426242238bee 0x8b62448334844f 0xcda120c4890a41) (w 0x145c06542438912 0x9d624c80ca84af 0x32a13bc49b0195 0x147406542978986)) (q (w 0xade24880ca8547 0x32a15cc5190195 0x125406542bf8662 0x6560ca80ca858b) (w 0x32a170c9b50195 0x243c06542e387d2 0xbae4fb80ca85cb 0x32a176cb050195))))) (q (q (q (q (w 0x2c3c06542f3961a 0xc3e4c580ca861b 0x32a194c9290195 0x22b4065432b9242) (w 0xcd648380ca8663 0x32a103c489040d 0x298c065433794a2 0xd1e4df80ca8687)) (q (w 0x32a1a6c4891655 0xba4065434f9742 0x32e08380ca85d3 0x842080c4890201) (w 0x157c00341078912 0x15542ad89748423 0x146c16785ac86b7 0x10dc509845886c3))) (q (q (w 0xdae533883286cf 0x18209cc2870271 0xc0c100812100fe 0x93e055824e86ef) (w 0xc0c184823b1045 0xb245d4437984d2 0x4e21bdc3790602 0x95c2d3437d8566)) (q (w 0xe0612e856c86ff 0xdec1c5c1550f75 0xe3e0c1872486f7 0xe6e210882b062d) (w 0x226c38d8afd079d 0x12e424386db0dae 0x2ac59343ad8632 0xf1e12b85a8876f)))) (q (q (q (w 0x214c1e7c55f14b9 0x94c3c882cd07ab 0x2a44248267109e 0x3540e387c087af) (w 0x99c42885490af6 0xffc53840d587ae 0x1c842b186711076 0x1eb414785870ada)) (q (w 0x213c12e80d510a2 0x212206ac3d70fae 0x1eb442880d509de 0x3563c8884f0e02) (w 0x16c18081670fc9 0xf5e130831a80b7 0x1e421ecc5490ad5 0x212406a875307ae))) (q (q (w 0x9842b840d5909e 0x65a1eec4ad07b7 0x65e35385511102 0xa943c88b1b07a9) (w 0x213c3eb80d51092 0x59c411806c87ab 0x35415283d511ca 0x23c44e443d58fae)) (q (w 0x8dc0aa80ab0596 0x1f5c15283d5114a 0x213c130825d0ea6 0x35612c879101aa) (w 0x8dc13585b300b5 0x213c06a80c480b7 0x356093808a818b 0x28aa0aacb491065)))))) (q (q (q (q (q (w 0x59406243d5882e 0xf9e2da80c482cb 0x3121f4c4670189 0x117c06243f98b6e) (w 0x57e0af80c487f7 0x3121ffc5b10189 0xed4062440b884a 0x103622280c4876b)) (q (w 0x312212c4430189 0x111c062442f8892 0x10f623080c48877 0x31221fc4630189) (w 0xeec06243b98772 0x110e23280c48777 0x3121dfc3bf0189 0xfbc06243f587ea))) (q (q (w 0xfc61f880c487df 0x3120b5c16b0189 0x56406244238846 0x55e0ab80c482b3) (w 0x3120b6c16d0189 0x11c4062416982d2 0x111e23480c4888b 0x312224c46d0189)) (q (w 0x11bc062445788d6 0x113e22a844e818b 0x16f2228c45508a1 0x1154213445988aa) (w 0x5be22a816e884f 0x16e21fbc45507ed 0x8440cd445588aa 0x12602c80488337)))) (q (q (q (w 0x2b92108c5b306c1 0x9a41bd41238246 0x2be2bf80ae86c3 0x6aa049c57f0125) (w 0x139400c41ab8af6 0xdee143837c8033 0xdf61fa816b0889 0x1843dd82b90a89)) (q (w 0x1114092816d08bf 0x12f43c44125888e 0x118612e8788888f 0x1eec231c8230601) (w 0x119646f815902da 0x119e3e780030e95 0x1f3a234c40d014d 0x12b43c4446188c2))) (q (q (w 0x95c225837088d7 0x158c234882888db 0x14c028804b0abe 0x11a61af835d06b2) (w 0xe4427284af0a51 0x1e22237c825072e 0x236c237447194ba 0x244223ec82509ca)) (q (w 0x524414448984c2 0x1d2c3e7855f014e 0x122440a856b1326 0x14c028804b0982) (w 0x20841af835d06b2 0x5c3e744898f12 0x202c1ff83f91052 0xfac23340179042))))) (q (q (q (q (w 0x202c1f7846907ce 0x29c15f855f1052 0x1441ac835d0ac6 0x15841af804b00a6) (w 0xcdc22c43eb9042 0x29c15f855f1052 0x1441ac835d0ac6 0x15841af804b00a6)) (q (w 0x205a233c3eb1042 0x119c2d9881d09ca 0x20a41f5841715b2 0xe541c885490abe) (w 0x1fdc41088251016 0x111c40e43eb8912 0xad4414856b0b66 0x20941ea86c90e46))) (q (q (w 0x11841f588211016 0x11861f588210ade 0x5c40e84470ad5 0x5e41083eb08c2) (w 0x25aa1f5c56f1041 0x1a0436a84830a96 0xe4425a8319068a 0x111e410880b0726)) (q (w 0xd4615f83ef06a1 0xc3a230c56b1041 0x158c41480a7057e 0x14c028804b0abe) (w 0x20841af835d06b2 0x2084238804b852e 0x205c0bc84470fee 0x1bec36a89a280a3)))) (q (q (q (w 0x2084412846f09ca 0x14c028881c80a7 0xf92028c81702f2 0x2f62029c2bf07de) (w 0xfac1e8828104b2 0x1b2c2a6887d133e 0xe4420b83d5118a 0x29e412880b072a)) (q (w 0x150a187c96b1041 0x102412b84490406 0x27cc1e4882909b2 0x152c2a6855f08d2) (w 0x29c340887d061e 0xa5c3fb8319068a 0x202c1c98391093a 0x14440b80171042))) (q (q (w 0xc6411589f28407 0x20a43fb8257096a 0xe442a5855f0096 0x5c410880b0726) (w 0x20842388203102e 0x11b44144203902e 0x12c0cf8b59061a 0xf5436486ad0e46)) (q (w 0xe541cb83b30772 0x80c00b880b104a 0x103422582148097 0x158c0644017802e) (w 0x20844058395101e 0xed412b80168193 0x3241018051014e 0xe4c1a2867f0d5a)))))))) (q (q (q (q (q (q (q (w 0x1fdc25a880b0632 0xe4441088170096 0x20a42af82b4802f 0xd1433f8723002e) (w 0x12c3fb84b50632 0x208440583930722 0x14c3fb4017902e 0x152c234847d0632)) (q (w 0x1b3c49780c907aa 0x12bc37c87030d5a 0x205c00b881d08de 0x5e410880b104a) (w 0x12e13282a50409 0x1461dd816d0189 0x5c2b0846b08c1 0xc3d040179042))) (q (q (w 0xb2c45240538e8e 0x249c053c3030612 0x67e1dd83528193 0x208a101c36106f1) (w 0xed4222420582da 0x8ae00b8886842b 0x24c215ac0170bad 0x5c2e5430f802e)) (q (w 0xd6600b85e4868b 0x17421aec0170bd5 0x5c34a435f802e 0xde600b86b486c3) (w 0x233a1c8c01713f5 0x5c1e24393802e 0xe5e00b8acc872b 0xc421ddc0170c61)))) (q (q (q (w 0x5c0094311802e 0x1a600b80688027 0x21ea089c0170225 0x5c0a543c5802e) (w 0x72600b81c88297 0x4e21eac01713e1 0x5c0d34139802e 0x5e00b837a834f)) (q (w 0x1baa1bdc5c50689 0x2de434543e596f2 0x56422f43eb9072 0x11a223c3f902da) (w 0x26ac192445f832a 0xafc2238351088a 0xc961dc829707de 0x1186153816511bd))) (q (q (w 0x76130892b0039 0x2172233c40708a1 0x1d0407687c9072a 0x64c42e44698fea) (w 0x11a4078897d030e 0x20242a4809b0116 0x250c16583a30cca 0x211c056883904ce)) (q (w 0x202440a87e30ac6 0x1d7c2b188470cca 0x297442e4193803a 0x45a0c9c1930747) (w 0x208c4a144698af6 0x5ac06d846b8052 0x2f4a236c0ad04d2 0x158c423846f87e2))))) (q (q (q (q (w 0xede02b83b688e3 0x11f63dd80ab0c35 0x1d7c0c984710745 0x16842a04193803a) (w 0x10342d543a38a8e 0x150c27c8a3088e3 0x84421284431366 0xfe40ac80610a36)) (q (w 0x13dc5184211846e 0xa94182444389f2 0x8dc1fc87e50422 0x12261eb874e8423) (w 0x2e22245c25d0f19 0x123614f88a5058e 0x20b2122c24504a5 0x1d3c01e85e7081a))) (q (q (w 0x9243b6825900da 0x12343e9808701d6 0x9ec0948835106e 0x224122403d853e) (w 0xa7c13d859f007a 0x73201ec98d0b4a 0x5b41824087853e 0x67441c4089914a)) (q (w 0x2240e6c7d3033b 0x114414f808700c2 0x1f4a043c129080e 0xf4043819d0582) (w 0x5640b68060810f 0x21c14f89328113 0x16aa01ec03d039a 0xf60ce803d05ae)))) (q (q (q (w 0x7cc18081231149 0x21e160829f04ca 0x32201ec03d0fa6 0x80a064c2ab04ca) (w 0x9843e9874f054a 0x157c25b856d04ba 0x736417878d033b 0x95c2b1844b1059)) (q (w 0x1e3425b8b870ada 0x20e402587d30916 0x20d4221882f039a 0x7ce375878c839b) (w 0x20bc41a8833095e 0x157c4974245839a 0x1db2182c83904f7 0x20ca221c28b0192))) (q (q (w 0x73641781cd060a 0x734122804b0fa5 0x1bac3e9404b906a 0x73641982370f1a) (w 0xe14122cbe903dd 0x2de40e6853f0a8e 0x20cc1b4804b007a 0x1c6c5b2882e8897)) (q (w 0x20e40f6891902f2 0x82e28d820b0572 0x1c6c108841b0b15 0x247c5c386d70fa6) (w 0x67441c42118482 0x1e341088257033b 0xa2c2bd8179105e 0x84601e87bd106e)))))) (q (q (q (q (q (w 0x95c417819d0f19 0x8440e981ec833b 0xfc3b6828b0416 0x20dc02582450082) (w 0xfe1b4803d0f7a 0x8241e38b971071 0xe1444c81ef044e 0x73401f85430766)) (q (w 0x12c01e844b093a 0xed201fc83306d2 0x1e320e9c3a10e2e 0x150c0ce81ed970e) (w 0x1f4c419804b039a 0x1f4c0e98b79054a 0xfc15582a50eda 0x1e3201fc8371066))) (q (q (w 0x7360f9819d897a 0x27fc41141d3807e 0x7ce1b483010592 0x20bc45282db0609) (w 0x9940f98209814e 0xf40e987d3054a 0x9c201fc04b007e 0x5e40de882f13b2)) (q (w 0x20ba0e9c1f103de 0x74c03a87e5060a 0x1c5438d86510dae 0xf43de857b0b0e) (w 0x12c0ce8837054a 0xc041848443055a 0x994152803d0f7a 0xa941328209106e)))) (q (q (q (w 0x74c03a8042833b 0x1b5c5c482ad16f2 0x161c38a871b0ca2 0x1ef42bd876d0516) (w 0x8dc1528837007a 0x12c01f819d1066 0x20cc15288df0192 0x2de42b9403f833a)) (q (w 0xfc1f287d28087 0x2294180403f8f1a 0x20d2025c2cd05b6 0x7b441a403f807e) (w 0x1e3412e83ea8193 0x28c44088346833b 0x10bc0bf83bf076a 0x169c2158bbb084a))) (q (q (w 0xfc26c819d04ae 0xf43de857b106a 0x1db401f836b0192 0xdbc213810483a7) (w 0x26dc1df80810016 0xba40bf82d900f2 0x95c17683c70462 0x136401e836b033a)) (q (w 0xaac0648835007e 0xf6a01ec7d303a6 0x1e345bc874f0abe 0xdac02582031072) (w 0xf41528265014e 0xf641b8835007e 0xfe419892f105d 0xb6c180807f02dd))))) (q (q (q (q (w 0x20e41328a57059a 0x259c3e9803f0abe 0x20cc41784af01e6 0x117c492403f8e9e) (w 0x158441c8a57059a 0x259c3e9856b0abe 0x12bc3a7803f0eda 0xdd201fc833105e)) (q (w 0x524416404b830e 0x1e625788391326 0xfe01f8833105e 0x20cc01f827b105d) (w 0x3260e687d2807f 0x20ca01fc833007e 0x12bc34540c98192 0xc0c0b5874e820b))) (q (q (w 0x1c6a0b7c25904c2 0x5bc41b81b900ca 0xf43d4878d0306 0x67607183c482df) (w 0x5bc08282cd1071 0x15643288016820b 0x190455787150062 0x1db414388370372)) (q (w 0x20e4031857f0096 0x9843a782cd1046 0x1cdc3f3821f020a 0xab4257803d0f52) (w 0x20cc01f80c902de 0x297200bc78d105e 0x20dc2bd8aaf0a96 0x5c3c68281095e)))) (q (q (q (w 0x20cc417803d0f52 0x14ac0ff830e802f 0x1bec09b814114e2 0x68c12e802b0cd2) (w 0x1e3425784e700be 0x20dc3b687d302aa 0x1cdc14082a10532 0x20cc417803d0f52)) (q (w 0x20da01fc0170f7a 0x13f44c688391696 0x21438d86fd0a56 0x1f4c0aa878d04ba) (w 0x12bc01e87a909ce 0x5c3de8833105e 0x8f410082508097 0x9945a1830300fe))) (q (q (w 0xf401f804b0582 0x5e41a80170f7a 0x67420a85930801 0x2bc56f83970272) (w 0x155c0338a09001a 0x4442438ab30ab2 0x190422d8a850f46 0x87c2598a9b155e)) (q (w 0xa242ba84e70306 0x2e5201fc7230ca2 0x20d4417804b8942 0x216144887880ff) (w 0x3260ac843b0189 0xe4a082c2610f19 0x24c24383fd063e 0x265405781ab0272))))))) (q (q (q (q (q (q (w 0x11d423b86510dae 0x1c5438d87270ab2 0x157c477805f155e 0x1ef441c82ad0af6) (w 0xa644f183070eda 0x8ec0b38281054e 0x60c172820300c6 0x4143a7878d16f2)) (q (w 0x5c39b87e704b2 0x20dc277807f106a 0xf6417803d0f52 0x8ec0b389e314c9) (w 0x1fc41a801705ca 0x5e5bc826b007a 0xf641784890f19 0x1e3200bc017106a))) (q (q (w 0x5c3e9848b0636 0xdfa00bc82f106a 0x83c023407f884a 0x2d0c09187ba820b) (w 0x48e132829911be 0x145453e842f02fd 0x16a41df88108273 0x104c20f836082ab)) (q (w 0x11dc00783c90b9e 0x2da42438a7f0aae 0x3e25a831908fe 0x7ec05680490fa1) (w 0x6761fc8aa682df 0xf120d1c4ef0b19 0x154423f8255063a 0x6ae05e87a30b0a)))) (q (q (q (w 0x7361fc816b060d 0x74e0e181bf0725 0x1d9a0f6c8d70e89 0xee429e416382c6) (w 0x7c61dc844483df 0x55e0b4815700c1 0x219a0f9c4210171 0x235440241fb87f2)) (q (w 0x82e19d885a8413 0x36a108c2cb049d 0x1544139423d82d2 0x2a2c10c42418ab2) (w 0x38c0708392849f 0x26c06a825281c3 0x1ea06ac2670156 0x2a404d807b84ce))) (q (q (w 0xb6e25b86ea84ab 0x8340308b8d0479 0xc9c02a423d849a 0x2e340b4819f01b6) (w 0xfc406c405580c2 0x2cd4496419f84ce 0x13bc5ab42e9827e 0x151c269810685db)) (q (w 0x2cbc16941078a8a 0xc7e0448306860b 0xf9c18f434787f2 0x190c36b803e863f) (w 0xb4c38a87210e36 0x11f40e6403f8512 0xf0421982ea86d7 0xdd60a283a685d7))))) (q (q (q (q (w 0x1e843d988150f49 0x29743bf437f8efe 0x23721c2c7b30ac6 0x1eac195877f04ba) (w 0x1e843d987af070a 0xfd411e405380a6 0x1ea4029837e847b 0xb861ff82e080a7)) (q (w 0x1dfa1bfc4bd0efd 0x9843bf43858982 0xf743bf43939256 0x16b21cbc7b30ac2) (w 0xe9e12b87bb025a 0x16b41a3842b1661 0x1ec42d98257074e 0x98449587b70d8a))) (q (q (w 0xe5c128877f032a 0x297c21082810f66 0xa643cf857b0f52 0xe5e12980530f6a) (w 0x1ecc2b584b70f5d 0xece5d681cc874f 0x1dfc3d58563074d 0x1ecc1cb87471286)) (q (w 0x5660ac87ba872f 0xc02090c12100c1 0x2d4c124437786ee 0xe4c3a34397872e) (w 0xb343db82490136 0xe4e3d98053072e 0x15141de83850f49 0x1ec21c2c49d0f66)))) (q (q (q (w 0x165c27e838506fe 0x2a042b587150e46 0xbdc17c8a5f0f6a 0x1e7c2af857f0726) (w 0xb3416088230f6e 0x1ea40298397055a 0x227406e437f8f66 0xfd402c802900aa)) (q (w 0x61c1bf40558782 0xc0c0ac830086ff 0x984512415987f2 0xb341d943858982) (w 0x14c132837e8727 0x155c1ce81c880a7 0xdfe12b85ae8393 0x113a1cbc12908cd))) (q (q (w 0x23a2094c4070252 0x1443f2439d8836 0xe9e1f7840d08e2 0x212112c2251239) (w 0xc741dd408589de 0xd421d9c4730632 0x28a1a8c3b9052e 0x28e2ba84170306)) (q (w 0x1b5444881e10355 0x51446641ab882e 0x178c1b043b58836 0x4e627b81388777) (w 0xc641e48197166d 0xa6c02941978782 0x14540aa81388537 0x55611b80528273)))))) (q (q (q (q (q (w 0x1b544a481c90791 0x72625c831910fa 0x208a11bc4170b09 0x186c51c816f0052) (w 0x3121e2c0ad04d2 0x157c40643c782ae 0xf76275852a87b7 0xf721f5c2930d51)) (q (w 0xf7625e80bf1186 0x1d521fec4eb15cd 0x13bc2c544138006 0x10cc59044158aea) (w 0xdf220fc575027e 0x100c062437d8772 0xee41fa844706fa 0x110e19588428877))) (q (q (w 0x53e1ae861d029d 0xd5a1e3c3b9078d 0x17a225c3bd0052 0x964128444f8526) (w 0x5360a6875488a3 0x15cc12c8a390099 0x157c3af814d0162 0xca20a6c5630ea2)) (q (w 0x10342d6445f852e 0xa5c223446787fe 0x139c38744478772 0x11ce10f88b688e3) (w 0x14a1afc35f0d3d 0x5ac135819d833a 0x12263718b3c88ff 0xe9a245ca8d0b15)))) (q (q (q (w 0x276c2b943a787ce 0x1e5a246c79704c2 0x123e3cb86eb13b6 0x21042af814910d5) (w 0x276c42b899314ba 0x123c3ee87590f2e 0xa641bb448d891a 0x123e16089dd11ea)) (q (w 0x14a248c48d10cd 0xaac02942a5854a 0xaa615480528557 0x14a11ac23500a5) (w 0x13dc029429f853e 0x1060208052892b 0x61a24cc89900a5 0x7a4029418783aa))) (q (q (w 0x8be117805283d3 0x14a11cc23900a5 0xec02941e783ce 0x8c611880528077) (w 0x14a24dc6c300a5 0x2294029449f8dce 0x12ae0ea89e68953 0x14a258c8f700a5)) (q (w 0x183402941eb83d6 0x130e59c8052897f 0x14a13ec27d00a5 0x754027400b8016) (w 0x1de0ea8076809f 0x14a02dc05b00a5 0x21c02940a7814e 0x7561228052810f))))) (q (q (q (q (w 0x14a0bfc17f00a5 0x66418240538272 0x91620987d88273 0xcfa182c3270e31) (w 0xc841d9433f8452 0x916122882e8767 0x1932066c0cd135d 0x24404a82630002)) (q (w 0xfe408383468003 0x1e740c98870820f 0x82c42e419390de 0x104e14c82028417) (w 0xd7a262c29305d9 0x3e403383b10126 0x107e149841e86bf 0x78e161816d03c5))) (q (q (w 0x13260b282a90211 0x60c27782930315 0x133658e879c8997 0x2d8a267c0991331) (w 0xec02082c30936 0x264075827d01fe 0x1d6c3e2815d099e 0x266147805e8083)) (q (w 0xb0e3a182610ec1 0x15843b084ad0ad5 0x163c00e449b8ef2 0x13461fc837c899f) (w 0xa5614a865906c1 0x24da26bc25d0ec1 0x99c06a808f047a 0x75e13381d689bb)))) (q (q (q (w 0x2b8226fc2c100d9 0x224436a8aa509de 0x157c52e877289c7 0x8ec0b389e30efa) (w 0x9843b3874305ca 0x1de40bd825904ba 0x126e3b087770936 0x157c3b084bd0ad5)) (q (w 0x264a279c7790936 0x5243b0876f097a 0x1d9a24dc7790936 0x5ec3bc849b09ae) (w 0x1de416184f30efa 0xefc0bf417b82f6 0x68e14781a282ff 0x562161c02903ad))) (q (q (w 0x23b20f1c3f903c6 0xb7c46b449b8516 0x12bc12b879689af 0x5940bd44f38942) (w 0x11145b080c482cb 0x57e0af817a89eb 0x64a0b7c46b02dd 0xee4170407f80fe)) (q (w 0xab4233818085c3 0x1112233c79b15a6 0xfd40b4844b159e 0x119c12c804d069e) (w 0x84c04287210ce2 0x32c27982e10f02 0x1e6c015819307fe 0x12843cb87870772))))))))) (q (q (q (q (q (q (q (q (w 0xb7c24e84af096a 0x95c29a84f4810b 0xb7c12a804c8197 0x15ac1a083d085c3) (w 0x273c365854d08ba 0x1e4a233c41903e6 0xe841d184d9001e 0xdd422e82130f2e)) (q (w 0x1b5c33886cf05e2 0x1c8438d871f0d4a 0x1e04141879b1502 0x66c162819313ca) (w 0x1e1c1168493055a 0xf8c3c681450832 0xfc449b83f31286 0x13412c872f0f0a))) (q (q (w 0xbc2007c2e105be 0xab434e835d003e 0x2941b982530bf6 0x1b3c4ce845d0142) (w 0x1c7c21a86ad0ce2 0x93c5dd87150e42 0xf040a2857b1502 0x1c4a00fc2910832)) (q (w 0xb144ce89e50d5a 0xc9c47f81710142 0x1e0400f879a82e3 0x64c1a7806302e2) (w 0x5143c6819b0832 0xccc2b1833907ea 0xc9c007878f0486 0x13412f82590e5e)))) (q (q (q (w 0x75a007c2e105be 0xc4c24e83550102 0x1b2c43e83c90ad6 0xa420c83c10ac6) (w 0xf24173856a803f 0x126c3cd40818d4a 0x20438d81c70f02 0xa400f845d0742)) (q (w 0xb7c0268259069e 0x64c1e08563001e 0x234c20c81450336 0xb8416f804d07ee) (w 0x12d43c9400f8f1e 0xfd42b5801f8f0e 0xb8416f804d001e 0x3e3c6878f0ac6))) (q (q (w 0x15ac2a6824f0f35 0x1e0414187930632 0x66c0c9801f11fe 0x2b43c684190f0e) (w 0x96400783f107e6 0x3e17082df009a 0x1e042a68285049d 0xc640c988ff12d6)) (q (w 0x1e3401584170f0e 0x9641f883f3015a 0xb7c026879b05c2 0x158c4b541718f26) (w 0x157411f8096845b 0x15ac38d801108f2 0x105c4bf8219049e 0x15ec116878707ea))))) (q (q (q (q (w 0x97c3978785050a 0xf042b187930f36 0x3c17081710f1e 0x1e02007c2df009a) (w 0x66c0c9800f038e 0x1e3416f804d04b2 0x1e6a04bc8fd001f 0x51415682ef00d6)) (q (w 0x25c3c783f11286 0x15ca01cc039001e 0x63c014806b90ee 0x1e4a04bc79303ae) (w 0x34c04b406b80d6 0x3c0c9803902f6 0x263c3c940398056 0x25c0a4878e812f))) (q (q (w 0x25e3cc83930f2e 0x1e4a0b8c7bb0399 0x26720c7c19307b6 0xcf42fa82bb014a) (w 0x43c386490566 0x1542b583c904c6 0x15c1e0856f1646 0x63c23782e50f1e)) (q (w 0x1c6c32886ad0d4a 0x64c2af89bd0e2a 0x1cbc3c288d9012e 0x108415287990502) (w 0xa643c082a702f6 0x7b43a287830f36 0xf7c33d832c80ab 0x28e413180a10c96)))) (q (q (q (w 0x133400f833903da 0x158c1e0856f0ad6 0x1c54356878307a6 0x5243a2401f8432) (w 0xd6c04940978f1e 0x18c159835d0002 0x193c17282ad0296 0x5cc131808f0c96)) (q (w 0x64c2af892b0b02 0x1e1400f878f012e 0x1d1421087830e5e 0x86438a87230ca2) (w 0x7e0a4816e8003 0x1d1402a88d30001 0x5ec15287990502 0x1e6c14c8781054e))) (q (q (w 0xad417440018f06 0xbc018811300ab 0x25e09f80f901ea 0x41c2a288230209) (w 0x3243dd83510202 0xfbc1fc83b906ae 0x1e5c2538330814b 0xce404b83ef014a)) (q (w 0x157c2b5849d0f1e 0x64c4de87210c32 0x70c3398914812f 0xd0418a81ad0236) (w 0x25c3c382d50976 0x1c9c32880af0126 0x9642ad83130d96 0x2aa405c80e50e2a)))))) (q (q (q (q (q (w 0x26f4495856b168a 0x10843c281930abe 0x25e3c780910af6 0x1e5c27584bb1561) (w 0x25a418f82130476 0x28ec2d6820f09fa 0x10341f38265059a 0x1e1c04b878f0af6)) (q (w 0x8644868466814b 0x15ec3c380a5027e 0x9c06340a58122 0x28e435f80a10bb6) (w 0x964220802f0062 0x18642b7813501f2 0x231c390854d0c02 0x8645a280b901ca))) (q (q (w 0x2442bd8421027e 0x29419c80970b1e 0x1e3c04b80a5074e 0x15ec0008091129e) (w 0x1e6c0bd87810842 0x1e0c15282a70532 0x602000c7990502 0x1e641e98001001e)) (q (w 0x99c01c8bc8804f 0x1e643c780030e8a 0x1e0a000c001004e 0x43c6402784ca) (w 0x9c00287448003 0x160028782804f 0x1e0a01cc0070fbd 0x2963ef809782c6)))) (q (q (q (w 0x9c458f81bf01c1 0x11d42708480815f 0x5625080148173 0x67a063c02b0fb1) (w 0x65409040c9811a 0x2dba070c25104a6 0x39629183f90072 0x40613582990605)) (q (w 0x2d72082c02b0325 0x8ec42f820b055a 0xb9441e8b790092 0x64c2af84ad003e) (w 0x12f442b84c11002 0x12dc3ec875504d6 0xc9c0404049820a 0xef401483c109aa))) (q (q (w 0x105c00f82e5107a 0x1a4c417826b0abe 0x64c024872b0e52 0x215c2608801095a) (w 0x12dc3ec8755097a 0x133c25b885b020a 0x2b44172401f8326 0x743aa837d0876)) (q (w 0x215c3ec801f07f2 0x1304082849d1002 0x7625e84b7095a 0x5545cc84bf1045) (w 0xcbc402401f8552 0x77401981d28093 0xa243e2403383ca 0x45608a8866820f))))) (q (q (q (q (w 0x46e13283f908c9 0x151a090c9d71085 0x4d641182f7077e 0x67414082ed02f5) (w 0xfe413288df08c2 0x111c192886d1086 0x4143ef804907f2 0x12cc5c084a5106a)) (q (w 0x743e2857f10b2 0x105c436414b8326 0x2d5421b835e82c7 0x231c32887230c32) (w 0x156c2a6847b063a 0xa2c04887150e42 0x26244b98aa9027e 0xb24070416f8afe))) (q (q (w 0x2f2a0b9c92502c2 0x8ec0aa80b30512 0x11c17f8253032a 0x14cc00540b384ca) (w 0x2744be8329030e 0x9940b988df061a 0x1b3c54b400b854e 0x1c9c395887d0d26)) (q (w 0xbec005884310be 0x2cc15682cb0592 0x5ec153817311be 0x58c132886d02de) (w 0x64c24e87c50296 0x1f7c39e80490672 0x2e042528835020a 0x2e00e88590966)))) (q (q (q (w 0xa644d480e90f75 0x2ce3ef82c104ca 0x4fc04880cd0241 0x58c0ca80b302f6) (w 0x99408d82c113ba 0x2ce3ef8299106a 0x1b2c0678b510739 0x43451b83130c02)) (q (w 0xc92067c13f0122 0x2cc00540e987f2 0x216425284b31702 0x2e00e8193020a) (w 0x1c54059c2eb0885 0x15d427781630b0a 0xa74135886d03c6 0x1274136829d0082))) (q (q (w 0x129441a80490326 0x1f7c42c84b31702 0x74005875b020a 0x12cc1018b808083) (w 0x1d6c08287df10b2 0x2f4a090c01d0016 0x52e19d88430412 0x7c19c81930512)) (q (w 0x12409080e510da 0x2e0441a81050fbe 0x2c3ad88590966 0xa9c00e80410f8a) (w 0x7e00e81050fbe 0x8ec368815306a9 0xb941de81670052 0x1d6c2528049093a))))))) (q (q (q (q (q (q (w 0x21642598b810016 0x10600e81050fbe 0x6fc0e0814f0455 0x35c0ee821d011a) (w 0x4b410986190c86 0x13d41cc87210216 0x3140c184ef082a 0x6741fa837d0876)) (q (w 0x210c19d84470772 0x1f141458041057e 0x127443684210826 0x1cf43f880490326) (w 0x12cc5c084a5106a 0x9ac00f817b10b2 0x743ef800b0eb6 0xa2c0a54041820a))) (q (q (w 0x20d402483390326 0x7c0bd800b0eb6 0x2e04020886d01ca 0x7e00e88590966) (w 0x1d6c00f84df0f89 0x41400e87df0016 0x1f7c02d81148017 0x2c14082910526)) (q (w 0x7e133834e803b 0x1f7c156814506d9 0x136400f823b0b52 0x95c2a283430426) (w 0x7dc019830e8083 0x77445c840f023a 0x19c432186cf05e2 0x2334390871f0352)))) (q (q (q (w 0x1084005858f0b1a 0x13bc42c4033828a 0x1fc410982390066 0x2c2d987df0e7a) (w 0x7fc178403380c6 0x11dc0e282170be2 0x19dc2e283590646 0xec42bb869b0d2e)) (q (w 0xdcc04a843507aa 0xf241e588b9081e 0x1c7c33886a50d9e 0x1c5c390871b0e3a) (w 0xcc2a084d90b1a 0x1cf43f8849d00c6 0xf0421082570a46 0x2c2d987df028a))) (q (q (w 0x12741a58041003e 0x2c08a801d0672 0xfd446a88350842 0x2c08a833704aa) (w 0x7e1428218803b 0x99c06982c3069d 0x27b4005801d02f6 0x1b5c2778799179a)) (q (w 0x24ec0f5403390b2 0x5ec078801d06de 0x75c5d1811f00ea 0x6540938061171a) (w 0x234c445808b00da 0x1e6413382470152 0x6141ea404190b2 0xbbc1788229034a))))) (q (q (q (q (w 0x16ac1bf845880b7 0xd3c031805b055a 0x1e643f88339003a 0x1d63ef814504ce) (w 0x16e02d82af0689 0x2344033826f01ed 0x157450785c500b6 0x117403a834d094a)) (q (w 0x10b433886190d9e 0x1c8438f842b086a 0x51400f8bbb0e2a 0xa9419d87df0326) (w 0x130c124817b0502 0xcc42c831d0082 0x234008879904ce 0xf0420b89790792))) (q (q (w 0x20d41fa87f10e7a 0x15ec1e986d70d4a 0x372008c3390f8a 0x82200fc02902d2) (w 0x210c06c819f072a 0x99c3cc873d0fe2 0x219c5dc817a8067 0xfdc23f83e90992)) (q (w 0x201441a83d30782 0x1a0418283ec8083 0x67c20b8945072e 0x1cc40280411086) (w 0x15ec03d801b0052 0x2a404581d70016 0x127c0bc82cd0f8a 0x59c12482ff0612)))) (q (q (q (w 0x1e6417282a5046a 0x234c42c886d04ce 0x2dbc029400b906a 0x13642728b750932) (w 0x5ea014c19310da 0x102421080418212 0x1cc03e80290c22 0x12e41fb816903ae)) (q (w 0x1643cc83390632 0x234c054807b069e 0x15ec142803307a6 0x64c13381c70f8a) (w 0x20d400587df0072 0x42014c86d10b2 0x1c5438d86510482 0xa440283f50432))) (q (q (w 0x1f142bd82850066 0x71c03d80df055a 0x99c054808b00da 0x1f7c41a886d10b2) (w 0x4600580390326 0x1b3c188807508b9 0xc7440286710dae 0x1c7c04a842b085a)) (q (w 0x93c1ca87210e36 0x8644bf81451776 0x1f7c3cc873d0fe2 0x15ec21080390326) (w 0x7a014c8350782 0x95c0bf401f87ea 0x13642728b7516de 0x12440283190c22)))))) (q (q (q (q (q (w 0x15ec0198029003e 0xa7c0bd87c50842 0xd3c00882810556 0x2c01c819301aa) (w 0x21b43cc8267106a 0x2cfa005c8d310b2 0x1c6c36b8b2d0272 0x26c005401185a6)) (q (w 0x1b243948ae88017 0x122014c6ad0d62 0x2b4a00ec4a5003a 0xce10d80990cd2) (w 0xa2440280491555 0x772029c4170af6 0x8fc3d181770342 0x1660c184770382))) (q (q (w 0x24ac02dc2610f25 0x44c006805480e7 0x119c07a80f90126 0x2d14048813f0ab6) (w 0x194449582611552 0x1c6c35287210c32 0x157c38a872306ce 0x105c2c4871f0d9e)) (q (w 0x52441e400d8aea 0x1562af85630326 0x216425e80758ad6 0xddc049c5b310ae) (w 0x9ac51c87931476 0xf7442c4095859a 0xc1c10987bb10ae 0x239c27e820f1752)))) (q (q (q (w 0xa9c0bd841b0126 0x2bfc3c9885b012a 0x64c13582cd1476 0x25620681928127) (w 0x10a069c3ff0325 0xb5c0c9404384be 0x10e021883481bf 0x3de41a83e50f19)) (q (w 0x3e2082c2a102f5 0x94a07cc091027e 0x426132804706ee 0x1f4a085c4250325) (w 0x974007411381ee 0x1265858048801f 0x11b208ac2690421 0x994247411d87ea))) (q (q (w 0x48612e8a70823f 0x8f2093c261178d 0xfd41e341398496 0x5262598472828b) (w 0x2120a5c4b308e1 0x106407c4085896e 0x4d617c813481f3 0x32a0a7c2910769)) (q (w 0xf840c640cb8a6e 0x2be14380ae82a7 0x64a0b1c5b30325 0x95c0c941698b4a) (w 0x5ce28a819282df 0x64a0bbc51b0325 0xb340c9417f8b46 0x61616381928303))))) (q (q (q (q (w 0x64a0c6c44d0325 0xb3c0c9418f85b2 0x67616881928337 0x64a0d0c2a30325) (w 0x10bc0c941a587ce 0x6fe2d681928353 0x64a0e0c5a90325 0x169c0c941c38b56)) (q (w 0x64e2d78192838b 0x11520e3c58f08a5 0x3ac0bd41d38b1e 0x3b6076817a81d7) (w 0x5ea07dc0fb02f5 0x2740bd409f813e 0x78e153817a813b 0x5ea0aec15d02f5))) (q (q (w 0x5840bd415b82b6 0x3f607e817a82c3 0x5ea01dc03b02f5 0x108c0bd415182a2) (w 0x7fe205817a83d7 0x5ea104c2ab02f5 0x3fc0bd41038206 0x3c607980f081ff)) (q (w 0x71413b80950665 0x3ac13e40f38342 0x64e06f819282f7 0x7ba0d0c0df0381) (w 0x157c09341ef852e 0xa5c05b420b8fbe 0x83e0c081c0816f 0x2d5a083c10710d9)))) (q (q (q (w 0x21b4421875b0aea 0x51404f812a8423 0x408d412b825e 0xa5c1ab421784c2) (w 0x78c08d42198772 0x96c13087df0453 0x1410b87988457 0x8a4026422b8456)) (q (w 0xe34214822b0eb6 0x70e0c081c28457 0x8b608d80770549 0x8e6115875b009a) (w 0x1f7a10bc2170099 0x85c3cc825b045a 0x10a2115c22b0472 0x3ee09880fb080a))) (q (q (w 0x15d442c811705c9 0x8ec05580fb0352 0x10240e6817102aa 0xa040b5886d071a) (w 0x71a07dc0e50406 0xb2c20183fb17a6 0x2162098c0fb0302 0x1c6c35286d71542)) (q (w 0x51440288350b16 0x60416485750262 0x1024101828101f6 0x394436825909b2) (w 0x8cc09587ba81f7 0x5ac0f181590612 0x1e6407d822a8257 0x4c61c6842881f7)))))))) (q (q (q (q (q (q (w 0x3ca116c8d300fd 0x15ec00f824d022e 0xfec3e2806101ae 0x7040e280df031e) (w 0x134c42c815f013e 0xa3c1168b630262 0x1f7c01c80d50016 0x21b4072879901f6)) (q (w 0x8ac12c838d0812 0x4c62b18a5c81f7 0x27c0cf87d50fb2 0xe341b78428845b) (w 0x3c1158783045a 0x8ce1c68b9b01f6 0x157c2b080d300fd 0x1f6443284b70ad6))) (q (q (w 0xe343c18233092a 0x10a203fc0fb001e 0xe3423f812b00ee 0x10a407e407787f2) (w 0x31420181c701b2 0x60441182cb077e 0x3661fc820302d6 0x8ac03f825900ed)) (q (w 0x10fc0bb81be80ef 0xfe40c08307068e 0x3f606981c481f7 0x66e0ce819b00c1) (w 0x8ae3ad80030fbd 0x24ac119c8dd02dd 0x5ba11cc0770fb2 0x8e403b802b1726)))) (q (q (q (w 0x8f6152811a8473 0x1d6c3ef822b0085 0x8f411c800b0087 0xe342698b9a8473) (w 0xe341b842398472 0x73613581cc847f 0x8f2120c4290451 0x902123c38d1736)) (q (w 0x9061c6824706de 0x91e201823901f9 0x91c125c2410071 0x6cc0c480f2848f) (w 0x45c02481830436 0x39403b8799051e 0x18d4125838d16c6 0xa3c2bd858b0e42))) (q (q (w 0x21645d282410fbe 0x1364204886d048e 0x4e4115801681e7 0x7140e082750352) (w 0x3cc3cc8117052e 0x39420487c50af6 0x21641c68b6309a6 0x9043ef828f0496)) (q (w 0x6844368247174a 0x91c5b184d30496 0x712079c38d01ca 0x4843ea4139812a) (w 0x20f40c586690482 0x70404a82ad0956 0x34c26c8409038a 0xe345cd84d301e6))))) (q (q (q (q (w 0x5c18c8ac48317 0x10242b8854b0a9a 0x34c079807709b2 0x92e20181c4848f) (w 0x8e409c895d0ff9 0x3cc03b824701a6 0x1e4a123c0f310ee 0x93612380f31616)) (q (w 0x4e4127c95d1079 0x93407980d300ee 0x702123c239048e 0x1dc4ae424d831e) (w 0x15b212ac49d01e6 0x1dc3c98783010a 0x15b212bc0f30ac6 0x48212dc0f300ee))) (q (q (w 0x216c3ec828f02fa 0x704156825b096e 0x125407984d90812 0x3cc2b1825701a6) (w 0x6a40df4121892a 0x48411d87bb0336 0x34c11f82550a8a 0x1eea090c2470772)) (q (w 0x62a0bec1bf0352 0x1f54147878f010a 0xdc441e84950482 0x3cc1c68121108a) (w 0x34c09c80d30496 0x1dc49541218472 0x211203bc0f30242 0x201c25a895d0272)))) (q (q (q (w 0x21b403b80d303de 0x7bc4e2880681e7 0x157c01587e107f2 0x3ce436807701e6) (w 0x3cc0b7855f03a1 0x237443640f390da 0x1d7410b80f381e6 0x24dc065412190da)) (q (w 0x4d44e38227056e 0xedc3dd817101b2 0x32e0b583f900ee 0x15fc2ac84f1015d) (w 0x120c5428487055a 0x1944440817101f6 0x1a9c03180570476 0x128c1e482e50d42))) (q (q (w 0x20dc42283190782 0x102440380cb07e2 0x60c25b87f30e7e 0x1f1c12c812b0236) (w 0x21b43cd80f30826 0x3ea02bc12107f2 0x2be20187bb038e 0x23400d8b8f0369)) (q (w 0x36c0c48213106e 0x4b408a81cd01ae 0x31442280af025e 0x15c1dc83f5023a) (w 0x4840b580f304b2 0x10243cd84b70306 0x5a202bc3f910da 0x3142a18403038e)))))) (q (q (q (q (q (w 0x32c10140af80ee 0x3ac08140cb87f2 0x36625e879a81af 0x29c17f81d30301) (w 0x211206dc2a5046a 0x157c2b18181011e 0x3ce0c0813c81d7 0x15aa07dc00f0ae5)) (q (w 0xc1a06cc0eb01b2 0x702075c181034a 0xc1a08ec16f02c6 0x922090c23b02c6) (w 0x56c3e8412d813e 0x66c08e40d181a2 0x4d604f8244825f 0x1e4a09cc0df00d9))) (q (q (w 0x151209ec859153e 0x2c2c00a83b902de 0x15ca0b4c0d3093a 0x34401d86d10092) (w 0x2a40c7807b00c2 0x1e4c06a823100da 0x215c42c8135001e 0x91413380c7027a)) (q (w 0x19c45eb40d185be 0x126c203872101fa 0x5bc04587c301e2 0x2a446982ad01be) (w 0x3c06a809b00da 0x31c09e885710b2 0x34421082df048a 0x382036c0f710b6)))) (q (q (q (w 0x2a60ad8061031e 0x222c0eb81951719 0x5405480d184ce 0x2a642c80d504ce) (w 0x3ea078c1870491 0x2a601588590152 0x2a402480fb10b1 0x2a616f82450f26)) (q (w 0x37c04788fd1079 0xb7c063824504ba 0x3c16e40c78f26 0x91441e808f0f26) (w 0x13c390867105be 0x216c0638421051a 0x1b603680a901ee 0x2164036800f11f9))) (q (q (w 0xc0c117808880db 0x12a423140a98602 0x31e053815102c2 0x42207bc07310b1) (w 0x1f6407b80fd8302 0xb043e1413580da 0x10ac07b81c2827b 0xa0420d813f118e)) (q (w 0xa643e1857b03c6 0x3de03687d9026a 0x12b40b4816f02f9 0x254127415193b6) (w 0x266c558416990b2 0x6fc27e816f10ae 0x224075821302d2 0x1f640c08047032a))))) (q (q (q (q (w 0x9840a8836500da 0x15ec152828110b2 0x3dc09a82990f86 0x1e4c03687d90302) (w 0xbfa039c85900e6 0x276c3c940898336 0x1f642b9892b02c6 0x16c42c807300da)) (q (w 0x1b43ec826510b2 0x6fc0d4817080b7 0x6043ec407382c6 0x9ac1b540eb80da) (w 0x3de075806d0fb2 0xc0c184819d0f75 0x58c13581e302ba 0xc0404982a4826b))) (q (q (w 0x1b43ec816304d6 0x3ac02d875501ee 0x3ac049815481d7 0x1d5403687d901ee) (w 0x54172409380b6 0x216403687d91326 0x20f200ac05b0eaa 0x11f43ec40eb811e)) (q (w 0x3de02d875500da 0x59c04780151079 0x1f6407b826b05fe 0x5602d875500da) (w 0x1d54075833b105d 0x73400a828100b6 0x1d5403687d901ee 0x15aa00ac09300b6)))) (q (q (w 0x1d5402a80eb8092 0x216403687d900b6 0xf1441e40f78f26 0x54638a87231202) (w 0xb2c46980d101d5 0x16c3aa805502ba 0x5442c806d0fb2 0x54407b40eb8f26)) (q (w 0x16c3aa80551312 0x24c2ba806d0fb2 0x3ac00a82ad10b2 0x5403687d9027a) (w 0x1d7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1548328),(1,5704785945),(2,12885229593),(3,8523808833),(5,10268639276),(6,172884214037682627154423246087076029079568),(7,8120705081),(8,3732277841624987158159330065743913),(9,2804112281281264459785),(10,132503902855268),(11,2097236),(12,129359674893746038485884964),(14,46246024826767679743664157),(15,7416419864085248745568),(18,14430027871),(19,12416385064),(20,56994565289852844675973744008282996823),(21,1040449),(25,309516445619190120037050851369),(28,12885942392),(29,79724055724060),(30,10201538644),(31,2576175538829464432596203228962822),(32,8117414157133011845148),(33,12886147192),(34,2760987),(35,12953567398),(36,13422633001),(37,8121016421),(38,105563317805113),(39,14020363234275601383469),(40,77379443782593027605930080),(41,4056791442011656697495836667781161),(42,869278848843178084),(43,72845934961924891980070957),(44,68628616563011850228200275941207121955),(45,8389427225),(46,2535551286409799707734708096147464),(47,126035128849273409461657641),(48,11678236816),(50,1042383296474774176751472156708),(52,29015916919841163728584713),(53,109959283408936),(54,819265),(55,89464680070537568997154854),(56,279804977465557526442846486548),(57,596759037143119360483698655328),(58,869278848843055204),(59,132507057758304),(60,58336316067612493888659540),(61,118757524684948),(63,8892398118148611244089),(64,69954842517090499997864210710387138642),(66,4464584999330365579309),(67,140750441898028),(68,58337607600936671668994174),(71,14429962393),(73,132499607887972),(74,122609975935072),(75,864757655418699804),(76,126035128849273409797201961),(78,1220636),(79,10268876828),(81,314474552637028745773414981673),(82,105559626350620),(83,9445602263833815285804),(84,77378373754336014710341676),(87,348489191203361384366363328370541159759968),(89,68626101299122471017543025178960470101),(91,77380144857947019230191718),(92,13134563722822712401956),(93,38388006895679902000291865),(94,1711436585059000412),(95,14020088508101261893661),(96,14056981990751726837801),(98,9445732883617782431840),(99,9445602263833814335516),(100,118207768428565),(101,596753900056981266646502154336),(102,38386973855493776128344084),(103,2587160062953485217909906347828913486162010137),(104,905311496636145766),(105,141303418437728),(106,1302681),(107,8117414171977224192028),(108,869278849044521073),(109,72542670448840504467267628),(111,12819325054),(112,855785095075856486),(114,141303418388576),(115,1270060728543592475),(116,8892299027961759973472),(117,132499540574305),(118,14698111004),(119,83567246254121),(120,103366442254381),(121,12953264254),(124,85837312243827926678839308),(125,8121024577),(126,140750441906302),(127,6936696432327499284508),(128,9445602264933528240281),(129,8117414157133414563868),(130,12685107228),(131,102262634946605),(132,140750441922748),(133,122610244370528),(134,37783433354946640403996697),(136,7221280614359363798183568682098724),(137,1572948),(138,106114013454489),(139,309521885859327508242703425577),(140,77378373745326615895941265),(141,132504104697952),(142,1085473625820086374),(143,17181450427),(144,72844901930778954671726718),(145,140753663172795),(146,5192893615759578259755803716927584),(147,545000432876199961),(148,122609909063777),(149,77380144655275688605777948),(150,846777896022515740),(151,1085473622733078630),(152,66527232188457),(154,1085473623337058332),(156,12550611070),(161,12987016787981905403921),(162,77380144785889425058111584),(163,14020088508101597437981),(164,13577312605488040747049),(165,13577312600538829135913),(166,83571004858392),(167,37782916796561984714047517),(169,56826890396706565444829101049417842692),(170,132504104607788),(171,95668317397088),(172,8892199942722308997216),(173,88520954880028),(174,106113677860892),(175,88520954478620),(176,106113677795356),(177,141303418986622),(178,106113677393948),(181,106113677860960),(182,106113677795424),(183,132507191197798),(184,72844901930778954537574496),(185,132507192090750),(186,1531292598890307652),(187,132507191599230),(189,1058449279074795548),(191,141302211010686),(192,12953575550),(194,106115691405438),(198,122609976205438),(199,12819226750),(200,13134590743870720811049),(201,130856783405182),(202,11745419366),(203,37783101282031965806698569),(205,106115691053182),(206,106115691176062),(207,118207768854624),(208,140753461796990),(209,14020088501504192290861),(210,141300197212256),(211,4828252908898573475156243050080639426922512408),(212,122606217838688),(213,69288544848915680617545254947134971910),(214,12986944723789992402969),(220,1711436585461309485),(223,1153052361390276734),(224,140753461821566),(225,140752388104318),(226,140753462083710),(228,69288544831580892699687180014222254086),(231,1531292598890307604),(233,141303351337057),(234,591806674035692040015498543148),(235,10738671752),(236,14429987003),(237,732894659248524229666949767173),(240,1711436585126076507),(241,12953559068),(243,97317853175852),(244,130303202009132),(245,121510732496924),(246,101709120864280),(247,77380144857966262361047136),(248,77380144776890473952575584),(249,15385147554160458309652),(250,111225344864159682825560109),(253,1157531215160279136),(255,121509792972828),(257,1153054008711544985),(258,106115691192416),(259,11476983911),(260,12683935772),(261,7084121736986776379417),(263,140753461846142),(264,529884280681301599622307217437),(266,77380144776890474221011040),(267,8892015257198260592665),(268,72845750530552536670978144),(270,742796666782169733297973993489),(272,14094316844858378993726),(273,304565894498710824090092585028),(274,111225344855152483302219793),(276,132504103944220),(277,105563317796949),(278,58034084590177091273957404),(281,8892407073116298977336),(283,14020088513050138386517),(286,132504103944236),(289,14362927207),(294,140753461698686),(314,130857454321766),(317,69827109462117),(330,2150158270166174264547489607942172),(331,132506789159014),(333,106115557187628),(338,12953559084),(348,132507191599206),(351,118210990497894),(365,66527232008233),(369,118761685852262),(370,106113140916326),(372,2576175533992248354471762892849160),(377,1085496718383169638),(389,1603340847951945795),(390,1085496717242605670),(395,12544348967910376710169),(397,66527231934505),(405,118210990121062),(410,999917328266346598),(415,2535581005434108737881447718002720),(432,1837526928123854914),(433,309521886228262385869476298788),(435,945892580172179116144766713887),(444,1769972933713297474),(445,19948973277235043740205060),(448,545000433077723177),(450,89464975092333711976595481),(453,1085473624947957913),(455,107598567364772951415431209),(456,27404360062709431466254141568975897514718521327620),(458,20771662138204163540961468759979401222),(461,37783433354947741056475161),(463,3006801),(469,13134568225872583958569),(470,20771378184468201260301011912183021588),(471,12396644407632368042000),(472,12396716465226405969936),(473,487303126885849986572636982142785829486598),(476,132505178546272),(477,1211526579919355970),(479,132505178087520),(482,968384433756512374),(486,12544240880419607224340),(487,69827109363753),(491,66527231811609),(492,8255381608),(500,141302077005920),(501,37782916742528134296084505),(503,119311441666144),(504,119311441272928),(506,119310501748832),(508,141303418986592),(509,122610379333728),(510,309519165813086324480763338793),(512,124826092304153396034289690),(521,1153054008711536793),(522,114852638899389978756218925),(527,38388006895679899315707929),(531,121510666272865),(542,122610379268192),(546,9445723876418527690848),(548,9445732885816805687392),(549,72846340893919642593206417),(551,126035128849273408454991901),(552,12752044089),(555,8191345279406278180960),(557,13134617770966043172905),(559,1085498366510047334),(564,309516143387856812470385877033),(567,14429659232),(578,195720318050340),(580,38387564200851425773183014),(581,309521886043754412735398903828),(582,16107118704),(584,1966192),(587,107598567396306946577735716),(588,584378427639960483573290598444),(595,8121098343),(600,64986884103286065670127660),(610,309521885785477477703784570905),(613,1032479775533247787902085439517),(616,8892321545959897243744),(618,12618144956902162473030),(619,106115288473640),(621,13134590746069945851940),(622,118210990121056),(625,126035128849273411609141289),(628,37783433354953238615048212),(648,13503584176538450182190),(663,500914421643819637894367853433639535886352),(718,12618104422856248696854),(743,1842008533760000004),(748,103366441345045),(753,3350797),(766,2535558722512516134796365530431500),(770,10957618198956470353928),(772,14020088513050473963580),(780,3547421),(781,106115624018070),(794,3547433),(795,3219755),(801,3547437),(808,3383611),(817,3350847),(824,3547457),(834,3481969),(835,3514697),(841,3514711),(850,3449173),(871,3514721),(874,3416421),(875,3449189),(913,3383679),(977,13134568226422339739683),(989,132504104607902),(1041,12953575568),(1071,14093884498192760496190),(1086,3416405),(1096,3416445),(1101,3514709),(1109,14429913254),(1113,12348547095),(1114,12752191643),(1119,10000203804),(1123,37783433305411993916112928),(1126,309517654212968340239942025248),(1134,66527366520888),(1143,14020097521898190503981),(1173,8523817016),(1174,14020097521897922068509),(1175,66528373252197),(1193,1531274456680013892),(1198,66527433515064),(1201,12752191527),(1204,968380035106193552),(1205,66528373153865),(1206,309519165960714326864380264496),(1212,12544348973407935283220),(1213,309517654655852345188011106340),(1216,66528037609528),(1223,66528037609559),(1225,8121024599),(1226,14093884498194169839678),(1232,13134626775416720629796),(1235,106115221536912),(1238,11678310503),(1259,14429962424),(1261,131949516365865),(1262,106115422945446),(1282,14094172729670101811310),(1299,262463237744553761434945765380),(1302,103367843595034403728433174),(1316,684615321202262057),(1326,66528373153833),(1327,106115556016156),(1344,1711436583582261277),(1346,13134563722822712401961),(1353,1042402339380700344102528131140),(1355,7140255034235639892578951104208921),(1356,37783433354953238614933524),(1360,881516070650809633274893770793),(1362,107599010100150317097525289),(1365,2535603289261842402441629530554413),(1385,96718677547956825762431021),(1386,1607853793696514108),(1391,2576145827663652890332513010057222),(1393,940942028867007175288410570820),(1396,520009946601979083047069390682692925489239),(1401,12987070831177568526368),(1422,7895778489426350932008),(1437,38388006967746293205270566),(1439,13134590746619634556964),(1440,13134644792563942072356),(1449,12752191637),(1450,37782916796570231319535641),(1451,309521886043731894736724926489),(1453,14899929286),(1457,128657491853432),(1459,12544348973407935168532),(1463,1157494381520748640),(1466,16107110509),(1468,860244),(1470,107599010140682712871411717),(1472,16107044969),(1474,2535568624824531810044838058237984),(1478,905319193217540233),(1483,8523817064),(1485,130307833036845),(1490,1085497816954896428),(1492,106114550341785),(1497,105561237405760),(1508,118761685713049),(1510,13134644787066249257001),(1512,972878685320454292),(1516,103366442385429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2e5a057c0af0889 0x32a07bc3f50092 0x3dc0578445078a 0x208c16582f7077e) (w 0x9ac42c80550406 0x5ac1fc80150126 0x1f6402d875501d6 0x1d200ac79300da)) (q (w 0x1b43ec879313b6 0x216400a805b0eaa 0x1563dd8118802b 0x16e05382050151) (w 0x83a00ac01510b5 0x6140e0406d89fa 0x7bc03b812480eb 0x4ba049c3b9052e))) (q (q (w 0x942053c163016e 0x7f403440a981be 0x1bc0dd852b021e 0x19a431686fb05ea) (w 0x219c259805f0066 0x86c0c1828f09de 0x19c40d382f48067 0x17400d81d680bf)) (q (w 0x1e640af88050632 0x17600a800b0fbe 0x2f34252805f0db9 0x1dc5b1817303de) (w 0xee422281eb03fe 0x60c147815f07ea 0x2d401980e50436 0x17c02e801680bf)))) (q (q (q (w 0x1f7c3cc803301ca 0x5e05a80150016 0xc742bc857b0529 0x1b545718585017a) (w 0x25743ea40339122 0x27c3c184b7033e 0x5202ec017002a 0x5c02e805f85b6)) (q (w 0x174035801680bb 0x237406a80d080bb 0x5c00a805d02be 0x1f8202ec86d002f) (w 0x17600b805d00be 0x1e6a02fc95d1089 0x17a00bc01700ba 0x5c021405d812a))) (q (q (w 0x2244019858c8087 0x5418d80428067 0x17e0c781be8087 0x1a625b814d0701) (w 0x1d12035c0030225 0x5c021806f800a 0x1f7c00580ee802f 0x2de09887d48087)) (q (w 0x3c026809f033e 0x2f600b80150086 0x65c40283f517a1 0xd2065c86702be) (w 0x17f400485770776 0xc6403883a906c6 0x5fc4b181b480e3 0x37422284570036))))) (q (q (q (q (w 0x1074038880507ea 0x60c06584090822 0x1fc40af828f0436 0x1bec0a583a10c5a) (w 0x44c43384b30132 0x27c0cf88430fbe 0x37403e80ae80e3 0x9341fd843d00c2)) (q (w 0x2d8c0b981c1038a 0x3940af81eb03fe 0x84033834880fb 0x2420e87c50722) (w 0xf341e48175020a 0x190c343889b0082 0x17f436e86db005a 0x1244028319090e))) (q (q (w 0x1fc400a84ef0306 0xfd40f840098782 0x8400481128043 0x210c03880e500fa) (w 0x57c04f80d5033e 0x5c10d8259002a 0x3bc05e87df051e 0x2643687df002e)) (q (w 0x132016ca5d0029 0x2400b800f045a 0x1e0c00787988013 0x1f7a004c0170012) (w 0x1f7a00bc0150636 0x2aaa038c015016e 0x1f627783190446 0x17e0a2817700bd)))) (q (q (q (w 0x13403883f11791 0x5e00b82590fbe 0x6cc088838f0a5d 0x18b437d86430dae) (w 0x50409b87210e36 0x12cc19f80bf09c6 0x86c0c184210522 0xf0403e407189de)) (q (w 0x7bc1c48b9a80fb 0x5bc14b821905e6 0x1f1413380a88133 0xfd404c81170af6) (w 0x62400d807d100a 0x132c31681b30376 0x5400581830842 0x7600e80148133))) (q (q (w 0x60c14880c90759 0x2a6210800b09de 0x210c05484dd1009 0x1c4433801d0132) (w 0xa4400a800b0436 0x233409980208133 0x151426c80770426 0xee40b7829703de)) (q (w 0x2418d809880ef 0x21b400a8113002e 0x26418d80148133 0x2c038886c8133) (w 0x34c00a84910636 0x44c00b80090132 0xebc1cf851080e3 0x2a141c7819103f2)))))) (q (q (q (q (q (w 0x1b5c10e81dd0222 0x68c390871b0c86 0x132c1fe86fb03ea 0xa3410d81830842) (w 0x5443684e70966 0x1c412e800b0226 0x8204cc0170012 0x9d403f820102ae)) (q (w 0x45c14b81ef0a8a 0x2c0d087c50af6 0xd4a010c3b910da 0x2e341218215070e) (w 0x5dc0b78b6302ae 0x17c085802102e6 0x1f440283f50772 0x21b4210800b1086))) (q (q (w 0x2dbc436801d08de 0x354146809910ce 0x54038825d0016 0x8608980170012) (w 0x8400a80690eb5 0x5e00b81130006 0x2602010c29704e9 0x1dc3c3405f801e)) (q (w 0x1e5c07d84a1096a 0xa4400a800f00be 0x17c3cb40698842 0x44c00a806901a6) (w 0x5c3cc87830012 0x5c03780170f36 0x5e104812c8013 0x3f202fc00b0eb5)))) (q (q (q (w 0x240d2806983c6 0x1c60c2810080df 0x2014172809b003d 0x1c6c36b84870632) (w 0x1f142bd858b022e 0x5ac135801d00e2 0x1d6c0c184ef0526 0x240d2801500be)) (q (w 0x2a84402401f8842 0xa9407e4071906a 0x1f600481a500ef 0x2541f7805112d1) (w 0x131408b8843032a 0x47c02387c50af6 0xeb440282650302 0x1f40c184ef0526))) (q (q (w 0x20d4210801f0122 0x69400a879910da 0x9e200fc06f0012 0x26b408a40518532) (w 0x1fe0c0800880df 0x69413281e30605 0x26603f800902d6 0x113c37d806d0a55)) (q (w 0x12dc27781a5043e 0x2ac0b8848c8137 0x26404d82690c36 0x1f400f801500fe) (w 0x14ec224407f8012 0x1ce0b880730352 0x60413480010605 0x240d2816b00fe))))) (q (q (q (q (w 0x2660a68a5c80ff 0x7c00a807f0e8a 0x21a402b807280ff 0x604134830701b2) (w 0x1f403f875d02d6 0x7c00481a5002a 0x1bf4036814880af 0x9840c181a500ca)) (q (w 0x12dc4ae884080cb 0x237408e406d84c2 0x194130809500da 0x1f400a80090302) (w 0x1232036c01f00ae 0x1b40df823300ca 0x240d282610302 0x5403e8057003e))) (q (q (w 0x1b600080fc80cb 0x19600481a500ca 0x98400a84b700b9 0x15c00f80650f36) (w 0x2600481a50386 0x24421083190915 0x542578b80803f 0x2b41f9807a80af)) (q (w 0x1f344bc87d5011a 0xe54352854d0ac6 0x2a04145871b0ad6 0x12dc3e587330af6) (w 0x4e43dc405d8fbe 0x1e0c3f0874900ba 0x44c0048015014a 0x6c418e801280bb)))) (q (q (q (w 0x944421818912a6 0x77415681f7011e 0x18d43528ad303ca 0x99c09d86710c86) (w 0x53c5c287210e36 0x13bc14781a30eb6 0x17c0c1821b082e 0x44c004801510da)) (q (w 0x4e00a831b00ba 0x1e3c25a832b0f0d 0x15bc2b085630ae6 0x4c3a2879900cb) (w 0x5242484073802a 0x4a203dc4fd02de 0x37c0c9827f011e 0x1f14068805280fb))) (q (q (w 0x7740de80d500fa 0xa3c10d87210c86 0x1b5c1d5807b0306 0x1c7434284ef0e36) (w 0x5400484170346 0x3c02181130eb6 0x3c436807300ba 0x3c3cc805d00e6)) (q (w 0xdea021c05d00e6 0xc402c82b10e7a 0x1c5403e815b0f8a 0x7dc0de848503ca) (w 0x60c277864303ba 0x86c390867105e2 0x2f3403d828f0266 0x1c74342871b0dae))))))) (q (q (q (q (q (q (w 0x5400484170346 0xab4070875b00c6 0x19c436b82f1179a 0xa3c0d187210e36) (w 0x4cc0898009082e 0x17c10d82590086 0x5402e8013001e 0x174009800f10da)) (q (w 0x1e6400780648027 0x5400987830e8a 0x4e026831a801f 0x5400780b50fbe) (w 0x3c002800f00d6 0x4840378060801f 0x5dc13481811752 0x3c09a84908063))) (q (q (w 0x67402a819a8087 0xa1c20d8468809b 0x40b1820280ab 0x70202cc00f0f2e) (w 0xc60b181810062 0xa4c20d8ad51799 0x164018886909de 0x3c00480150086)) (q (w 0x10e04f80f08063 0x1b5c38d814703c6 0x1e640c1886d1682 0xc4007826b0012) (w 0xc601884a7002a 0x134180838b0605 0xc240b0819a809b 0x58c03440598602)))) (q (q (q (w 0x15409187c480bb 0x58c436879900ba 0x1560078009002a 0x76a030c0c1028d) (w 0x178c0ef803508a2 0x1441b081bd040e 0x1f1427f83a5030a 0x7840a482250a62)) (q (w 0x18d438d86fd0372 0x87c36e86d70c86 0x2dd44338bcd00c2 0x12943f8875b10da) (w 0x5402a87990306 0xc6018800f0012 0xc401ac04b0029 0x12e0b180fc8063))) (q (q (w 0x1b202ac04d0e89 0x604047406182c6 0x1e5c031c98f0f1e 0x1e64007801500c2) (w 0x1e3c0c089d680cb 0x1e5c0328027131e 0x3c00a879900c2 0x29c11d812e80c3)) (q (w 0x5bc03a87c500a6 0x3c004883502c6 0x5443680610062 0x3cc007405390ce) (w 0x158c0c6884480cb 0x1eec0ce8127037e 0x1ae0b78163014e 0xe12025c04b001d))))) (q (q (q (q (w 0x94c0c480a10c0a 0x4fc0c08265008e 0x201c011804b03c6 0x2400a818300d6) (w 0x3c032875d04c2 0x14c43480610062 0x1c6c36b89a08047 0xa4c20d804f0097)) (q (w 0x58c0b7807500d2 0x12dc0c18031001e 0x8c00a84ef00c2 0x14c246800900a6) (w 0x78c13580428047 0x22fc0784043801e 0x3c027c1e304ca 0x100421882bc80a7))) (q (q (w 0x198c0e580e304e6 0x1bbc37b863706f2 0x7e42a885570a22 0xc2c24b84db0f46) (w 0x190c36b814903ba 0x1c6c37d83a50ca2 0x25ec4b687150e42 0xa4c20d8147089e)) (q (w 0xb7c004886d00a6 0x139c0c18031001e 0x8c10f80150966 0x3cc524403180c2) (w 0x18400a84b3001e 0x15aa029c0230062 0x9842598043029a 0xc400a80230636)))) (q (q (q (w 0x116c2b5404380c2 0x12cc0a3871b0dae 0x8c01880530086 0x8e004801500c2) (w 0xc600780f30eb9 0x1e6c01883d710d9 0x55402c4031802a 0xca021ca5f02c6)) (q (w 0x532029c6d50616 0x15c3cb856b00c6 0x540f6804300af 0x8c02f800f05be) (w 0x3c02e84908087 0xec0f3808880b3 0x1024025858480bb 0x5e41ec805d0082))) (q (q (w 0x9ac04f801702ba 0x26402f4017854a 0x12dc02c84e5002e 0x17c00780150086) (w 0x15200bc0310046 0xb7c0f682a502c6 0x17c00a800f00ae 0x58c02640438046)) (q (w 0xf2c2ec89a08097 0x161438d86a50dae 0x1e42b585490a9a 0x9ac025849109ca) (w 0x17c25b841b054a 0x1360b180768097 0x5c021804b0131 0x54018800900be)))))) (q (q (q (q (q (w 0x219a00bc00f0046 0x10e0078023009a 0xecc0bc8bd909d1 0x1b5c54987a3167e) (w 0x8dc029871b0dc2 0x20d425984e5082e 0x81c02887c50af6 0xb7c0c08265008e)) (q (w 0x12e39e87f1054a 0x6544d3816101b5 0x12c0c08265008e 0x8c0188009002a) (w 0x10c2918061001e 0x6041328b52808f 0x226c18b88428097 0x20d40bc80190162))) (q (q (w 0x994129804b0492 0x10c023841b0302 0xa940188009002a 0x18400b800f0046) (w 0x3e20b80528013 0x5c03083d70011 0xa5c0594009802a 0x1c6c40286d7179a)) (q (w 0x20d411b80a30e2a 0x21b427785750f32 0x5e4338009002a 0x24003804f0fbd) (w 0x6bc05082e8800f 0xafc5528335019e 0x1c42ab842b052e 0x13bc04883eb15e6)))) (q (q (q (w 0x1a9420f8843027e 0x1c7c367871b0dae 0x15d4149811711de 0x20d420d80150012) (w 0x1d6c43680070f32 0x25a00bc867002e 0x3c200cc0090056 0x96400c81e3013a)) (q (w 0x2400b855f0ade 0x8e52e878c8033 0xac00b855f1765 0x29743cd40318012) (w 0x242af80150087 0x1e1a025c017008f 0x29740188b1d078a 0xa4c004855f12d6))) (q (q (w 0x5400b80190096 0x157c00a8a5d0e8a 0x39a018c0170012 0xbc00683b1008a) (w 0x10dc30c80f901ea 0x231c5aa8721063a 0xa4c496810d07d6 0x33402584ef0aea)) (q (w 0xc409f809112d6 0x5c2af80150832 0x20b2006c0190012 0x2de43fd8993078a) (w 0x25ac004855f0e9e 0x5400680228033 0x3600480170abe 0x21b200bcb970011))))) (q (q (q (q (w 0x2143c14023808e 0xe42af856b096e 0xbe00a800d0012 0xfd414b844b05c9) (w 0x121c1898319100a 0x105408b871b0dae 0x242ba84ef0842 0x540c18413020e)) (q (w 0x4ac0118799003a 0x20d4006826b07f2 0x200ec02f0eb6 0x13f40ac8093022e) (w 0x10ac4ca8595055a 0xee426880c50812 0x5ac2af857507ea 0xa4c47787150e46))) (q (q (w 0xbc1fc826b0256 0x8c004801d001a 0x29743c34001802a 0x54004855f12d6) (w 0xba000c01d0002 0x1d12017c00d0452 0x742af800114ba 0x12000c009002a)) (q (w 0x2400a80030416 0x1e62001c1130002 0x108410880e9022e 0x54277802f0526) (w 0x2d400480230aea 0x20d400680030002 0x1610b892a8007 0x405a80090006)))) (q (q (q (w 0xa4c00f4003801a 0x15d400a84ef005e 0x201400080090046 0x2d400288350006) (w 0x124400680090002 0x2e42828a268003 0x2df43d1814903ba 0x60c10f84b3007e)) (q (w 0x1fc427388350f32 0x1b5c39086430e7a 0x182438e86850e36 0x400a80070526) (w 0xe43680090aea 0xc2af892f0029 0x2c000c0090002 0x2401587828007))) (q (q (w 0xef40408728800b 0xb2c4118995171a 0xc9c30d82ad0592 0xa451684d50142) (w 0xf143c783c10866 0x135c152896b0f0e 0x242ba855f002a 0x5543cd84170f32)) (q (w 0x163cb8001000a 0x2d9c061802515e5 0x2244367823708f6 0x54393872b10fa) (w 0x882003c0090aea 0x364eb8b5b055a 0xafc00680070add 0x242af896b0f0e)))))))) (q (q (q (q (q (q (w 0x2ec4954007802a 0x15ac00480070f1e 0x143a28027006a 0x243cd87990abe) (w 0x1e2af802c800b 0x8f43cb400d8012 0x12c40b680e0803b 0x5425780168047)) (q (w 0xac3c18001003a 0x82006c00d0012 0x1e6200bc1950572 0x34436401d801a) (w 0xa9408d8b748043 0x34004802b0fbe 0x4417140258002 0xfbc11e82650922))) (q (q (w 0x2d5c00f8843100a 0x1f7c000805f004a 0x242bf80150056 0x1f14010828b003a) (w 0x2cec0114011801a 0x27741cd81891086 0x8f413281fb16ea 0x414d8015010e)) (q (w 0xb043ad84210aea 0x24015800d0fbe 0x2d8a008c0210022 0x35c0ff81eb02f6) (w 0x760b28a5f117e 0x40c01d88231169 0x99452f88bf0082 0x4204801f82ca)))) (q (q (q (w 0x34004802b0fbe 0xbfc15684888047 0x2d0429582130332 0x5425980090a06) (w 0x8e0088022804b 0x152c421843902a5 0x9240bc849705c6 0xd840e783c3011a)) (q (w 0x2454985cf063a 0x1e8c5be873d0fe2 0x1b5c55088050966 0x2d8c26380150d4a) (w 0x7c0ff81eb07d2 0x1abc37d86d7004a 0x12cc2c280330e36 0x9944338b7500b6))) (q (q (w 0x452f8015047a 0x15d401587df02ca 0x343e287f10012 0x1e6401080110046) (w 0x44000801d001a 0x24015800d0fbe 0x20d400680010016 0x1c001400b801a)) (q (w 0x9ec00240038012 0x2400580150f32 0x109a001c003000b 0x6c02080830706) (w 0x22c0db803b01da 0x2c40c4882305fa 0x9240bc88ab13ae 0x9940008a5f0016))))) (q (q (q (q (w 0x13b418e8a98800f 0x2c0048575002a 0x210c45f8006801b 0x18b43658ae9000f) (w 0x297c00284170aea 0x74c132800102aa 0x752008c00b0012 0x208c22f830d0076)) (q (w 0x275c10689ad0582 0x6e0aa8a5f1156 0xa442f88b30b39 0x6c42185670866) (w 0x2c20b80090aea 0x994000815514be 0x72426c8805003b 0x540008011001e))) (q (q (w 0x1fc400284170056 0x74c001875b0e7a 0x1a007c00b0012 0x21f434986cf152e) (w 0x1cb4393872b0c6a 0xc3ad8005001e 0x2c00481d302aa 0x58407f40078002)) (q (w 0x7a400b80ed134e 0x297c124801d174a 0x1425280490002 0x6a007c265002a) (w 0x2a5c11b884309b2 0x21f444886930d9e 0x22fc00787270e56 0x242ba804904ca)))) (q (q (q (w 0xc3ad80050016 0xda424c400f8002 0x1040768427174a 0x208c17e808b0076) (w 0x275c058820d0582 0x55452f800b1156 0x2ec42188bf0002 0x74c007800704b2)) (q (w 0x2c001875b0012 0x1c13280c6800f 0x2812003c00114be 0xd9c0a1810915be) (w 0xf0c3658727054a 0x12cc27481ab0a9a 0x443381d316ea 0x1cf43f880050aea))) (q (q (w 0x24420b8015001a 0x1d6c0058009000e 0x7643e2400f8006 0x4fc06688430516) (w 0x240038091082e 0x46001875b0016 0x1a7c2f18321006d 0x3e41e880670762)) (q (w 0x1b2c30c86a5035a 0x16240f987210e36 0x3c2918011072a 0x1d6c0038091001a) (w 0x5400087f10e7a 0x2c20b80090aea 0x541e78003000a 0x8aa000c0050012)))))) (q (q (w 0x5400180010026 0xe4368001800a 0xc2af80010085 0x20d4000c0150012) (w 0x16000803c8007 0x44c2af80190029 0x1405a80090002 0x6)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h44 h58 h64 h73 h84 h90 h91 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z4108 u114 114),(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u71 Z1161 71),Z2299,Z3433⟩,⟨(R u71 Z369 71),Z1500,(R Z2563 u58 58),Z3653⟩,⟨Z700,Z1654,Z2808,Z3830⟩,⟨Z876,(R u37 Z1915 37),(R u57 Z3124 57),(R Z3983 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4126 u124 124),Z160,Z160⟩,Z1196,Z2348,Z3481⟩,⟨Z493,(R u90 Z1532 90),Z2649,Z3707⟩,⟨(R u71 Z736 71),Z1732,Z2858,Z3879⟩,⟨Z977,Z2011,Z3246,Z4002⟩⟩,⟨⟨⟨Z293,Z4143,Z293,Z293⟩,(R (R (R Z1256 u9 9) u26 26) u27 27),Z2408,Z3531⟩,⟨Z557,(R u91 Z1580 91),Z2667,Z3754⟩,⟨Z772,Z1830,Z2908,Z3937⟩,⟨Z1028,(R u57 Z2067 57),Z3319,Z4058⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4159 u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1414,Z2463,Z3611⟩,⟨Z602,Z1607,Z2760,Z3786⟩,⟨Z798,(R u37 Z1885 37),(R u57 Z3001 57),(R Z3960 u84 84)⟩,⟨Z1100,(R Z2195 u44 44),Z3375,(R Z4077 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4113,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1169 71),Z2329,Z3439⟩,⟨(R u73 (R u65 Z424 65) 73),Z1509,Z2594,Z3660⟩,⟨Z704,Z1658,Z2821,Z3835⟩,⟨Z917,(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64),(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,Z1200,(R (R Z2380 u106 106) u126 126),Z3506⟩,⟨(R u91 (R u73 Z522 73) 91),Z1540,Z2654,Z3713⟩,⟨(R u71 Z746 71),Z1773,(R Z2880 u64 64),Z3883⟩,⟨Z985,Z2030,(R (R Z3259 u123 123) u125 125),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4147 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u90 (R Z1335 u89 89) 90),Z2418,Z3581⟩,⟨(R Z569 u44 44),(R u91 Z1584 91),(R u37 Z2703 37),Z3758⟩,⟨Z777,(R Z1844 u44 44),(R u57 Z2919 57),Z3945⟩,⟨(R Z1046 u5 5),(R (R Z2138 u44 44) u58 58),Z3324,Z4064⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4163 u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u91 Z1426 91),Z2482,Z3615⟩,⟨Z628,Z1618,Z2767,Z3806⟩,⟨Z802,(R u101 Z1892 101),(R u57 Z3013 57),Z3968⟩,⟨Z1121,(R (R Z2220 u105 105) u123 123),Z3385,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1175 71),Z2335,Z3449⟩,⟨Z453,Z1516,Z2627,Z3666⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2832,Z3866⟩,⟨(R Z942 u27 27),(R u37 (R u7 Z1962 7) 37),Z3230,(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z264,(R Z4135 u106 106),Z264,Z264⟩,Z1212,Z2386,Z3512⟩,⟨(R u91 (R u73 Z535 73) 91),Z1556,Z2659,Z3719⟩,⟨Z754,Z1799,(R Z2885 u64 64),Z3901⟩,⟨Z991,Z2034,Z3298,Z4013⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4151 u126 126),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2432,Z3589⟩,⟨Z579,Z1589,Z2722,Z3763⟩,⟨Z787,Z1865,(R u57 Z2923 57),Z3952⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2143 u44 44) u58 58),Z3328,Z4069⟩⟩,⟨⟨⟨Z360,(R Z4167 u126 126),Z360,Z360⟩,Z1469,Z2487,Z3619⟩,⟨(R Z649 u69 69),(R Z1630 u64 64),Z2772,Z3821⟩,⟨(R u1 Z814 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3076 u44 44) u58 58) u188 188),Z3973⟩,⟨Z1128,Z2256,Z3395,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4121 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2342,Z3458⟩,⟨(R u73 Z467 73),(R u90 Z1527 90),(R (R Z2642 u113 113) u123 123),Z3690⟩,⟨(R u7 Z722 7),Z1726,Z2839,Z3875⟩,⟨Z971,(R u101 (R u71 Z1988 71) 101),(R Z3234 u64 64),(R (R Z3996 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4139 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1224,Z2394,Z3521⟩,⟨Z548,Z1568,Z2663,Z3733⟩,⟨Z764,Z1818,Z2894,Z3923⟩,⟨Z995,Z2054,(R (R Z3311 u124 124) u126 126),Z4050⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4155 u114 114) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1394,(R (R Z2458 u44 44) u64 64),Z3604⟩,⟨Z596,(R u91 Z1597 91),Z2753,Z3780⟩,⟨Z794,(R u37 Z1873 37),(R u57 Z2927 57),Z3956⟩,⟨Z1089,(R Z2191 u44 44),Z3352,(R Z4073 u114 114)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1495 u89 89) u125 125),Z2544,Z3645⟩,⟨Z678,Z1636,Z2795,Z3826⟩,⟨Z864,(R u37 Z1910 37),(R u57 Z3111 57),(R Z3977 u124 124)⟩,⟨(R u7 Z1145 7),(R (R Z2273 u106 106) u124 124),Z3425,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4110,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1163 71),(R u101 Z2304 101),Z3434⟩,⟨Z386,Z1503,(R Z2565 u58 58),Z3654⟩,⟨Z701,Z1655,Z2811,Z3831⟩,⟨Z877,(R u101 Z1933 101),Z3178,(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4127 u124 124),Z161,Z161⟩,Z1197,Z2359,Z3500⟩,⟨Z500,Z1534,Z2650,Z3708⟩,⟨(R u71 Z739 71),Z1735,Z2859,Z3880⟩,⟨Z980,Z2023,Z3247,Z4003⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4144 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u122 (R u90 Z1327 90) 122),Z2411,Z3534⟩,⟨Z558,Z1581,Z2679,Z3755⟩,⟨Z773,Z1834,Z2909,Z3939⟩,⟨Z1032,(R u57 Z2070 57),Z3321,(R Z4059 u114 114)⟩⟩,⟨⟨⟨Z334,(R Z4160 u126 126),Z334,Z334⟩,(R (R Z1415 u26 26) u27 27),Z2465,Z3612⟩,⟨Z609,Z1608,Z2762,Z3787⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57),Z3961⟩,⟨Z1101,Z2201,Z3380,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4114 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1171 71),Z2330,Z3443⟩,⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1510,Z2615,Z3661⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2824,Z3837⟩,⟨Z921,(R u101 Z1938 101),(R Z3183 u58 58),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4131,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1202,Z2382,Z3508⟩,⟨(R u91 Z525 91),(R u90 Z1543 90),Z2655,Z3715⟩,⟨(R u71 Z748 71),Z1787,(R Z2881 u64 64),Z3885⟩,⟨Z986,Z2031,(R (R Z3260 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4148,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1372 91),Z2420,Z3585⟩,⟨(R Z570 u44 44),(R u91 Z1585 91),(R u37 Z2710 37),Z3759⟩,⟨Z778,Z1849,(R u57 Z2920 57),Z3949⟩,⟨(R Z1049 u5 5),(R (R Z2140 u44 44) u58 58),Z3325,Z4065⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4164,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1432 90),Z2483,Z3616⟩,⟨(R u73 Z631 73),Z1627,Z2768,Z3816⟩,⟨Z803,(R u101 Z1895 101),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z3969⟩,⟨Z1123,(R Z2221 u123 123),Z3386,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4118,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,Z2336,Z3452⟩,⟨Z455,Z1520,Z2630,Z3668⟩,⟨(R u7 Z716 7),Z1712,Z2833,Z3868⟩,⟨(R Z943 u27 27),(R u37 (R u7 Z1971 7) 37),Z3231,(R (R Z3993 u84 84) u114 114)⟩⟩,⟨⟨⟨Z267,(R Z4136 u106 106),Z267,Z267⟩,Z1217,Z2388,Z3514⟩,⟨(R u91 Z538 91),Z1557,Z2660,Z3721⟩,⟨Z758,(R (R Z1813 u67 67) u97 97),Z2887,Z3909⟩,⟨Z992,Z2049,Z3299,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4152,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2434,Z3591⟩,⟨Z591,(R u91 Z1590 91),(R u101 Z2729 101),Z3764⟩,⟨Z788,Z1866,(R u57 Z2924 57),Z3953⟩,⟨(R (R Z1075 u69 69) u81 81),Z2170,Z3337,(R Z4070 u106 106)⟩⟩,⟨⟨(R u71 Z361 71),Z1470,(R u57 Z2490 57),Z3620⟩,⟨Z652,(R Z1631 u64 64),Z2773,Z3823⟩,⟨(R u1 Z819 1),(R u37 Z1906 37),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R Z3974 u114 114)⟩,⟨(R u7 Z1137 7),Z2258,Z3417,(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z1193,Z2345,Z3469⟩,⟨(R u90 (R u73 Z469 73) 90),Z1528,(R (R Z2646 u113 113) u123 123),Z3691⟩,⟨(R u7 Z723 7),Z1728,Z2841,Z3876⟩,⟨Z972,(R u101 (R u71 Z1997 71) 101),(R Z3235 u64 64),(R (R Z3997 u84 84) u126 126)⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1228,Z2401,Z3527⟩,⟨Z549,Z1569,Z2664,Z3739⟩,⟨Z768,Z1819,Z2895,(R Z3927 u114 114)⟩,⟨Z996,Z2055,(R (R Z3313 u124 124) u126 126),Z4055⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4156 u114 114) u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1411,(R (R Z2460 u44 44) u64 64),Z3608⟩,⟨Z597,(R u91 Z1598 91),Z2754,Z3782⟩,⟨Z795,(R u37 Z1875 37),(R u57 Z2928 57),(R Z3957 u124 124)⟩,⟨Z1097,(R Z2192 u44 44),Z3353,Z4074⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1496 u89 89) u125 125),Z2553,Z3647⟩,⟨Z688,Z1641,(R (R Z2804 u114 114) u126 126),Z3827⟩,⟨Z865,(R u37 Z1911 37),(R u57 Z3112 57),(R Z3978 u126 126)⟩,⟨(R u7 Z1146 7),(R u37 Z2278 37),Z3427,(R Z4105 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z4111 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1165 71),(R u101 Z2311 101),Z3436⟩,⟨(R u73 (R u65 Z415 65) 73),Z1504,(R Z2566 u58 58),Z3656⟩,⟨Z702,Z1656,Z2815,Z3832⟩,⟨Z880,(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64),(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4128 u126 126),Z163,Z163⟩,Z1198,Z2370,Z3501⟩,⟨(R (R Z514 u9 9) u27 27),(R u90 Z1537 90),Z2651,Z3710⟩,⟨(R u71 Z740 71),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z2871,Z3881⟩,⟨Z981,Z2025,Z3257,Z4005⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4145 u126 126),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u122 (R u90 Z1329 90) 122),Z2414,Z3545⟩,⟨Z567,Z1582,(R (R (R Z2697 u84 84) u114 114) u124 124),Z3756⟩,⟨Z774,(R Z1839 u44 44),Z2910,(R Z3940 u84 84)⟩,⟨Z1036,Z2126,Z3322,(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4161,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 (R u90 Z1421 90) 91),Z2470,Z3613⟩,⟨(R (R Z621 u5 5) u9 9),Z1609,Z2764,Z3789⟩,⟨Z800,(R u101 Z1889 101),(R u57 Z3010 57),Z3964⟩,⟨Z1102,(R (R Z2217 u105 105) u123 123),Z3382,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4115 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),Z2332,Z3445⟩,⟨Z440,Z1514,Z2616,Z3663⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),Z2829,Z3854⟩,⟨Z924,(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64),(R (R Z3990 u84 84) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z4132 u106 106),Z247,Z247⟩,Z1205,Z2383,Z3509⟩,⟨(R u91 Z529 91),Z1553,Z2656,Z3716⟩,⟨(R u71 Z749 71),Z1788,(R Z2883 u64 64),Z3886⟩,⟨Z989,Z2032,(R Z3262 u123 123),Z4010⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4149,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u91 Z1384 91),Z2427,Z3586⟩,⟨(R Z571 u44 44),(R u91 Z1586 91),(R u37 Z2712 37),Z3760⟩,⟨Z780,Z1853,(R u57 Z2921 57),Z3950⟩,⟨Z1051,(R (R Z2141 u44 44) u58 58),Z3326,Z4067⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4165 u124 124) u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1447,Z2485,Z3617⟩,⟨(R u73 Z632 73),(R Z1628 u64 64),Z2770,Z3818⟩,⟨Z804,(R u101 Z1896 101),(R (R (R Z3074 u58 58) u64 64) u188 188),(R Z3971 u106 106)⟩,⟨Z1124,(R (R Z2222 u105 105) u123 123),Z3388,(R Z4091 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4119,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,Z2339,Z3454⟩,⟨Z458,(R Z1521 u26 26),Z2639,Z3670⟩,⟨(R u7 Z719 7),Z1723,Z2834,Z3873⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1973 7) 37),(R Z3232 u64 64),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4137 u106 106) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1222,Z2389,Z3515⟩,⟨Z546,Z1562,Z2661,Z3722⟩,⟨Z759,(R (R Z1814 u67 67) u97 97),Z2890,Z3918⟩,⟨Z993,Z2051,Z3300,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4153 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2435,Z3593⟩,⟨Z593,(R u91 Z1591 91),(R u101 Z2742 101),Z3776⟩,⟨Z790,Z1867,(R u57 Z2925 57),(R Z3954 u114 114)⟩,⟨Z1076,Z2183,Z3339,Z4071⟩⟩,⟨⟨(R u71 Z362 71),Z1471,(R u57 Z2493 57),Z3632⟩,⟨Z675,(R Z1632 u64 64),Z2776,Z3824⟩,⟨(R u1 Z825 1),(R u37 Z1907 37),(R u57 Z3106 57),Z3975⟩,⟨(R u7 Z1139 7),Z2267,Z3422,Z4101⟩⟩⟩,⟨⟨⟨⟨Z155,Z4124,Z155,Z155⟩,Z1194,Z2346,Z3472⟩,⟨(R u90 (R u73 Z472 73) 90),Z1529,Z2647,Z3692⟩,⟨(R u7 Z725 7),Z1729,Z2843,Z3877⟩,⟨Z973,(R u101 (R u71 Z1999 71) 101),(R Z3236 u64 64),(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z4141 u114 114),Z288,Z288⟩,(R Z1231 u84 84),Z2404,Z3528⟩,⟨Z551,(R Z1578 u27 27),Z2665,Z3752⟩,⟨Z770,Z1821,Z2906,(R Z3933 u124 124)⟩,⟨Z1023,Z2056,(R (R Z3316 u124 124) u126 126),(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4157 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1412,(R (R Z2461 u44 44) u64 64),Z3609⟩,⟨Z598,Z1603,Z2755,Z3783⟩,⟨Z796,(R u37 Z1879 37),(R (R u57 Z2929 57) u58 58),(R Z3958 u126 126)⟩,⟨Z1098,(R Z2193 u44 44),Z3372,Z4075⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1498 u89 89) u125 125),Z2560,Z3651⟩,⟨Z697,Z1642,Z2806,Z3828⟩,⟨Z868,(R u37 Z1912 37),(R u57 Z3116 57),Z3979⟩,⟨(R u7 Z1148 7),(R u37 Z2291 37),Z3428,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z4112 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1167 71),(R u101 Z2317 101),Z3437⟩,⟨(R u73 (R u65 Z418 65) 73),Z1508,(R Z2567 u58 58),Z3658⟩,⟨Z703,Z1657,Z2817,Z3833⟩,⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114),(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),(R Z3987 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4129 u126 126),Z164,Z164⟩,Z1199,(R (R Z2376 u106 106) u126 126),Z3505⟩,⟨(R (R Z519 u9 9) u27 27),(R u90 Z1538 90),Z2652,Z3712⟩,⟨(R u71 Z745 71),Z1765,Z2878,Z3882⟩,⟨Z982,Z2028,(R (R Z3258 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4146,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u122 (R u90 Z1332 90) 122),Z2415,Z3555⟩,⟨(R Z568 u44 44),Z1583,Z2700,Z3757⟩,⟨Z775,(R Z1842 u44 44),Z2911,Z3941⟩,⟨Z1038,Z2135,Z3323,(R Z4063 u126 126)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4162 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 (R u90 Z1423 90) 91),Z2473,Z3614⟩,⟨(R (R Z625 u5 5) u9 9),Z1612,Z2766,Z3801⟩,⟨Z801,(R u101 Z1891 101),(R u57 Z3011 57),Z3965⟩,⟨Z1114,(R (R Z2219 u105 105) u123 123),Z3384,(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1174 71),Z2333,Z3446⟩,⟨Z451,Z1515,Z2618,Z3665⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),Z2831,Z3861⟩,⟨(R Z938 u27 27),Z1958,Z3211,(R Z3991 u84 84)⟩⟩,⟨⟨⟨Z261,(R (R Z4134 u106 106) u114 114),Z261,Z261⟩,Z1210,Z2385,Z3510⟩,⟨(R u91 (R u73 Z531 73) 91),Z1555,Z2658,Z3718⟩,⟨(R u71 Z751 71),Z1791,(R Z2884 u64 64),(R Z3899 u84 84)⟩,⟨Z990,Z2033,(R (R Z3263 u123 123) u125 125),(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4150 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u91 (R Z1388 u89 89) 91),Z2430,Z3587⟩,⟨(R Z572 u44 44),Z1588,(R u37 Z2716 37),Z3762⟩,⟨Z783,Z1864,(R u57 Z2922 57),(R Z3951 u106 106)⟩,⟨Z1058,(R Z2142 u58 58),Z3327,Z4068⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4166 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1459,Z2486,Z3618⟩,⟨Z635,(R Z1629 u64 64),Z2771,Z3820⟩,⟨Z806,(R u101 Z1901 101),(R (R (R (R Z3075 u44 44) u58 58) u64 64) u188 188),Z3972⟩,⟨Z1126,Z2254,Z3390,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4120 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1187,Z2341,Z3456⟩,⟨(R (R Z461 u9 9) u26 26),(R Z1525 u26 26),(R (R Z2641 u113 113) u123 123),Z3689⟩,⟨(R u7 Z720 7),Z1724,Z2837,Z3874⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u37 (R u7 Z1974 7) 37),(R Z3233 u64 64),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4138 u106 106) u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1223,Z2392,Z3519⟩,⟨Z547,Z1563,Z2662,Z3724⟩,⟨Z761,(R (R Z1817 u67 67) u97 97),Z2891,(R Z3921 u106 106)⟩,⟨Z994,Z2053,Z3310,Z4016⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4154 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3602⟩,⟨Z595,(R u91 Z1592 91),(R (R Z2748 u113 113) u125 125),Z3778⟩,⟨Z791,Z1870,(R u57 Z2926 57),Z3955⟩,⟨Z1079,Z2188,Z3351,Z4072⟩⟩,⟨⟨(R u71 Z363 71),Z1472,(R u57 Z2497 57),Z3635⟩,⟨Z676,Z1634,Z2783,Z3825⟩,⟨Z833,(R u37 Z1908 37),(R u57 Z3110 57),Z3976⟩,⟨(R u7 Z1143 7),(R (R Z2270 u106 106) u124 124),Z3424,Z4103⟩⟩⟩,⟨⟨⟨⟨Z158,Z4125,Z158,Z158⟩,Z1195,Z2347,Z3477⟩,⟨(R u90 Z478 90),(R u90 Z1531 90),Z2648,Z3696⟩,⟨(R u71 Z733 71),Z1731,Z2850,Z3878⟩,⟨Z976,(R u101 (R u71 Z2000 71) 101),Z3245,Z4001⟩⟩,⟨⟨⟨Z289,Z4142,Z289,Z289⟩,(R u57 Z1253 57),Z2406,Z3530⟩,⟨Z552,(R Z1579 u27 27),Z2666,Z3753⟩,⟨Z771,Z1824,Z2907,(R Z3935 u126 126)⟩,⟨Z1025,Z2057,Z3318,Z4057⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4158,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1413,Z2462,Z3610⟩,⟨Z599,Z1606,Z2758,Z3784⟩,⟨Z797,(R u37 Z1880 37),(R u57 Z3000 57),Z3959⟩,⟨Z1099,(R Z2194 u44 44),Z3373,(R Z4076 u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1499 u89 89) u125 125),(R Z2562 u58 58),Z3652⟩,⟨Z699,Z1653,Z2807,Z3829⟩,⟨Z871,(R u37 Z1913 37),(R u57 Z3118 57),(R Z3980 u84 84)⟩,⟨(R u7 Z1149 7),(R u37 Z2294 37),Z3432,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
