import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2281241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956831289446) (lf 57349) (lf 57349)) (lf 12819226795) (lf 123710025212113) (lf 3228009)) (node (lf 1695919) (lf 1414164371814563866) (lf 68727060930637) (lf 1106044)) (node (lf 120409073885339) (lf 1597507) (lf 141304358887615) (lf 13892943916)) (node (lf 56628540153895) (lf 62128917192777) (lf 3457321) (lf 1597540))) (node (node (lf 872488965) (lf 62126769446953) (lf 127558852591782) (lf 3408249)) (node (lf 14027202705) (lf 35738356244511) (lf 62129856897071) (lf 123155503644696)) (node (lf 4228112407) (lf 1646665) (lf 3187075) (lf 13893025846)) (node (lf 57727649128457) (lf 1761367) (lf 3309887) (lf 126457259802696))) (node (node (lf 22541666164741) (lf 132504104607913) (lf 66527500738633) (lf 10200743943)) (node (lf 30238247673875) (lf 140200686117039) (lf 13577312605488242360368) (lf 1695900)) (node (lf 53330676293657) (lf 876611) (lf 3211535) (lf 12482936890)) (node (lf 102815948431523) (lf 14967087323) (lf 3490121) (lf 983119))) (node (node (lf 112710479126669) (lf 104465886920854) (lf 7315742763) (lf 1105999)) (node (lf 18143619768329) (lf 35738356228129) (lf 991287) (lf 13892911144)) (node (lf 8265006124671490523280) (lf 7315628109) (lf 3522841) (lf 123158187999296)) (node (lf 129754184655018) (lf 123160135041180) (lf 3490139) (lf 126458199326806)))) (node (node (node (node (lf 286727) (lf 16107110512) (lf 286727) (lf 286727)) (lf 1450033) (lf 9445746397715736690848) (lf 3285391)) (node (lf 2214731785) (lf 104466155389082) (lf 68726792233005) (lf 92369177608216)) (node (lf 981886983952621714) (lf 1613893) (lf 140754602934462) (lf 11543543852)) (node (lf 127004935774371) (lf 101553901350691461298487312) (lf 3522861) (lf 16107724912))) (node (node (lf 4630814725) (lf 106114751783085) (lf 62129454243941) (lf 3506553)) (node (lf 150634838016019) (lf 69823350956087) (lf 132507192058031) (lf 10201530392)) (node (lf 12819112095) (lf 12101532526851584983048) (lf 3285391) (lf 12214632502)) (node (lf 89464347826477860678565896) (lf 999917878962077846) (lf 3408193) (lf 139651399532616))) (node (node (lf 79791760533807327459983364) (lf 8855301943827497320616) (lf 66528037642281) (lf 11275395112)) (node (lf 47832447000599) (lf 140200551866551) (lf 141303419347177) (lf 1278052)) (node (lf 123705863954589) (lf 1794253) (lf 3326223) (lf 126456320278586)) (node (lf 129205167022243) (lf 53332555817045) (lf 3260747) (lf 17046683727))) (node (node (lf 253969) (lf 66524816023607) (lf 15906726059) (lf 14362001415)) (node (lf 10330428900450345598984) (lf 11806208975238779568160) (lf 843863) (lf 11275108392)) (node (lf 11476983971) (lf 15906611405) (lf 3211553) (lf 12885884992)) (node (lf 129754184654988) (lf 140202833862875) (lf 3277151) (lf 139652339056726)))) (node (node (node (node (lf 1335429) (lf 17046683768) (lf 1335429) (lf 1335429)) (lf 62126769446959) (lf 1603340847951945796) (lf 3408241)) (node (lf 9731940489) (lf 68723570860077) (lf 131957302050988) (lf 105563317338136)) (node (lf 14832345229) (lf 55531042021381) (lf 141304358904001) (lf 11543740460)) (node (lf 127005875298467) (lf 132506252353737) (lf 3522871) (lf 1597564))) (node (node (lf 188423) (lf 132504104607919) (lf 66528037642343) (lf 3375485)) (node (lf 1253523) (lf 96114251522628260181950494) (lf 8855513644349823500462) (lf 11544002604)) (node (lf 12819095703) (lf 119310502109321) (lf 3514795) (lf 12214829110)) (node (lf 1044931881915957384) (lf 123709622509769) (lf 3547567) (lf 15033172047))) (node (node (lf 110511187435657) (lf 8855301943827363070096) (lf 132506789404873) (lf 12214919222)) (node (lf 100615985504407) (lf 140200551833759) (lf 9445818464107210014928) (lf 1278076)) (node (lf 106113677893777) (lf 1794243) (lf 3490067) (lf 139650460008506)) (node (lf 1417261) (lf 68725987057749) (lf 3211601) (lf 819284))) (node (node (lf 647199) (lf 35737953443865) (lf 62129722712165) (lf 819207)) (node (lf 972865490711134344) (lf 141300197744817) (lf 68726792364093) (lf 11275305000)) (node (lf 24741763391493) (lf 778319) (lf 3178789) (lf 1695939)) (node (lf 4228243499) (lf 140202699612319) (lf 3490145) (lf 15033368672)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 1892455) (lf 3506545)) (node (lf 11879456905) (lf 1423205656265465900) (lf 62129856929895) (lf 10201194520)) (node (lf 2214846487) (lf 98531217821735768159698950) (lf 141304291786944) (lf 12214362166)) (node (lf 8486322024707295297670) (lf 186923151433796) (lf 3326269) (lf 13893173320))) (node (node (lf 1237127) (lf 106114751766673) (lf 57731273269289) (lf 3473789)) (node (lf 1286277) (lf 140200686117051) (lf 62129722499121) (lf 1278019)) (node (lf 35736342749209) (lf 745549) (lf 3178765) (lf 13087752250)) (node (lf 58827831861283) (lf 119311374549144) (lf 3227975) (lf 15435874383))) (node (node (lf 7379454317793297612932) (lf 104465886920854) (lf 131957033582792) (lf 12886007872)) (node (lf 6715326495144419672198) (lf 1581121) (lf 9445818464106941382832) (lf 102265856147496)) (node (lf 123705863905425) (lf 6241787981) (lf 3408153) (lf 12885549120)) (node (lf 90673421184014633310388236) (lf 123709890977949) (lf 3424597) (lf 1015892))) (node (node (lf 1433745) (lf 1531963) (lf 68726792478765) (lf 16107233392)) (node (lf 1270064576834289691) (lf 140750441922720) (lf 1711436585126035516) (lf 105564659515436)) (node (lf 1368103) (lf 1827023) (lf 3326247) (lf 14362894422)) (node (lf 7449600047) (lf 1585320401457348688) (lf 3424613) (lf 16107044964))))) (node (node (node (node (node (lf 155653) (lf 15436021862) (lf 155653) (lf 155653)) (lf 16040452267) (lf 8302034753247350751392) (lf 3309929)) (node (lf 927837191354318982) (lf 105015911211163) (lf 68727060930605) (lf 17046683655)) (node (lf 120409073901723) (lf 565315) (lf 141304358756543) (lf 11543412780)) (node (lf 88859811120685952419553286) (lf 62128917192721) (lf 3522857) (lf 15435874371))) (node (node (lf 2483101701) (lf 62125695639569) (lf 1071984270166769830) (lf 3424633)) (node (lf 7674638256168252833928) (lf 69823350956091) (lf 110621361574202983892762670) (lf 10201366552)) (node (lf 6375596055) (lf 57729796874309) (lf 3195139) (lf 12214501430)) (node (lf 89464347826477860678582308) (lf 119311441649815) (lf 3326271) (lf 131954818023496))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 66527500738601) (lf 10201653272)) (node (lf 47830433718291) (lf 140200686117023) (lf 13577312604388730732592) (lf 1278036)) (node (lf 10625756950164884619280) (lf 876635) (lf 3244303) (lf 117660227125306)) (node (lf 129204227498147) (lf 14967070875) (lf 3162443) (lf 1695864))) (node (node (lf 95118293049477) (lf 104465886920854) (lf 7449960491) (lf 1695879)) (node (lf 10330428900450345598984) (lf 35738356162593) (lf 1040487) (lf 11274977320)) (node (lf 1335331) (lf 14832771277) (lf 3195163) (lf 12885721152)) (node (lf 1062946280693907596) (lf 1826911) (lf 3277149) (lf 131955757547606)))) (node (node (node (node (lf 548883) (lf 16107143280) (lf 548883) (lf 548883)) (lf 35737416622125) (lf 9445746396616225063072) (lf 3309935)) (node (lf 3288473609) (lf 12550750362) (lf 132507057873069) (lf 94568200896536)) (node (lf 10805813403) (lf 55531042054213) (lf 1153061708313116862) (lf 126455380754476)) (node (lf 100617059377319) (lf 132506252353741) (lf 3359031) (lf 983107))) (node (node (lf 1122437) (lf 132503030849709) (lf 66527500755045) (lf 3539321)) (node (lf 1237139) (lf 69823350956079) (lf 140203907735727) (lf 10201563160)) (node (lf 10671579287) (lf 12101532530700077023240) (lf 3326211) (lf 126456051843126)) (node (lf 96768366002312) (lf 122060287959190) (lf 3440961) (lf 688207))) (node (node (lf 79791760605864921497911300) (lf 8855234388183685070992) (lf 62129453998121) (lf 11543085063)) (node (lf 84023517546408279781031942) (lf 140200551866543) (lf 132507057856689) (lf 15436316774)) (node (lf 106113677910169) (lf 1925325) (lf 3358995) (lf 131953878499386)) (node (lf 1053937981860438178) (lf 68725987057755) (lf 3293515) (lf 17047347326))) (node (node (lf 385041) (lf 31339772715033) (lf 16040943787) (lf 14362402902)) (node (lf 1261038684137005064) (lf 11806208975238779502624) (lf 843831) (lf 126455112319016)) (node (lf 11409866915) (lf 8707854109071898083468) (lf 3244321) (lf 12885917760)) (node (lf 1433647) (lf 140202833862871) (lf 3318163) (lf 15033204832)))) (node (node (node (node (lf 1597573) (lf 17046683772) (lf 1597573) (lf 1597573)) (lf 35737416605737) (lf 1603340847951945764) (lf 3441009)) (node (lf 10805715085) (lf 68723839311917) (lf 130307833036972) (lf 10201096216)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 141304358772929) (lf 139649520484396)) (node (lf 127005875364007) (lf 123709085524113) (lf 3359035) (lf 17046683715))) (node (node (lf 319495) (lf 106114751766697) (lf 62129454243881) (lf 3391869)) (node (lf 1286291) (lf 106115691405495) (lf 9372026984762365821102) (lf 12215091254)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 3547567) (lf 139650191573046)) (node (lf 127555161366664) (lf 123709622509721) (lf 3178821) (lf 15034081376))) (node (node (lf 110512261177481) (lf 1499191) (lf 132506789404841) (lf 12482723847)) (node (lf 118209782161559) (lf 7084410014100092207262) (lf 9445818464107210014896) (lf 17046929534)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 3211543) (lf 12885450816)) (node (lf 59926403964965) (lf 68725987057741) (lf 3244369) (lf 15435874388))) (node (node (lf 647215) (lf 66524816023593) (lf 68727060930667) (lf 1106020)) (node (lf 1269787) (lf 141300197744801) (lf 208915598770268) (lf 139649252048936)) (node (lf 55528357437477) (lf 909391) (lf 3309861) (lf 688195)) (node (lf 7449468971) (lf 140202699579551) (lf 3514795) (lf 15033401440)))) (node (node (node (lf 1597587) (lf 62126769446957) (lf 130857454854342) (lf 3539313)) (node (lf 14026940553) (lf 1564735) (lf 69826572574827) (lf 13892780056)) (node (lf 4228128799) (lf 127008023060679) (lf 141304291655872) (lf 13087719478)) (node (lf 1384489) (lf 22817767509) (lf 3211583) (lf 117661166649416))) (node (node (lf 1368199) (lf 132504104607917) (lf 66528037642341) (lf 3506557)) (node (lf 85772108710020) (lf 106115691372719) (lf 13577312605488510992464) (lf 1597596)) (node (lf 53328528793625) (lf 876621) (lf 3195149) (lf 109963645616186)) (node (lf 10994520702001000833058) (lf 123159866572952) (lf 3342663) (lf 15436734566))) (node (node (lf 1207006482650996740) (lf 12752183462) (lf 131957033337000) (lf 548871)) (node (lf 7895918115861830975622) (lf 35738356260921) (lf 1040505) (lf 105564391079976)) (node (lf 123708011454617) (lf 7315529805) (lf 3424537) (lf 13893107776)) (node (lf 90673421238059478307651596) (lf 123709890863261) (lf 3473749) (lf 17046683732))) (node (node (lf 1695889) (lf 1414164371881812010) (lf 68727060930661) (lf 983047)) (node (lf 102815008792731) (lf 1153027620231053472) (lf 1711436585126035516) (lf 11543273516)) (node (lf 25841275035683) (lf 1958095) (lf 3375401) (lf 15033172035)) (node (lf 11879702695) (lf 1585320401457348640) (lf 3457381) (lf 983140))))) (node (node (node (node (node (lf 548869) (lf 15436054630) (lf 548869) (lf 548869)) (lf 12819226791) (lf 9445746397716005191840) (lf 3391851)) (node (lf 1187857) (lf 12752216234) (lf 68726792429645) (lf 17046757502)) (node (lf 120409073868947) (lf 581699) (lf 140754603065566) (lf 117659287601196)) (node (lf 88859811120685952352403462) (lf 101553310987325458780586000) (lf 3260715) (lf 15436636262))) (node (node (lf 4630585349) (lf 62126769446929) (lf 130857387475110) (lf 3449251)) (node (lf 1204243) (lf 35738356211759) (lf 140203907735787) (lf 126454038577176)) (node (lf 6375858207) (lf 57729259970569) (lf 3227907) (lf 117659958689846)) (node (lf 89464347826474012186542088) (lf 122609976533143) (lf 3350935) (lf 13422755912))) (node (node (lf 40133852274697) (lf 132504104607889) (lf 57731139051561) (lf 1277959)) (node (lf 30238650343447) (lf 105015911309487) (lf 141303419363565) (lf 14362574934)) (node (lf 10625756967207516225552) (lf 12175328519692063703106) (lf 3260687) (lf 123157785346106)) (node (lf 129205167038635) (lf 122060556427418) (lf 3195211) (lf 1015887))) (node (node (lf 112711552835717) (lf 35737953558569) (lf 1630363545496281130) (lf 688135)) (node (lf 1261038684137005078) (lf 35738221944865) (lf 1040471) (lf 117659019165736)) (node (lf 2617548835) (lf 15906513101) (lf 3326235) (lf 126456722931776)) (node (lf 1062946280693907596) (lf 105785658228184424395685918) (lf 3162463) (lf 14362280022)))) (node (node (node (node (lf 9518817198302440767492) (lf 139654083887216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416622121) (lf 59930430971973) (lf 3342703)) (node (lf 5436088337) (lf 35738222026797) (lf 132507057627309) (lf 100065759117336)) (node (lf 10537361549) (lf 46734143692805) (lf 140203706269886) (lf 131952938975276)) (node (lf 127005875314855) (lf 123709085556881) (lf 3408183) (lf 1597560))) (node (node (lf 1105927) (lf 106114751783081) (lf 57731273498697) (lf 3187075)) (node (lf 1269907) (lf 69823350956063) (lf 140203773485287) (lf 139648178307096)) (node (lf 12819095707) (lf 12101532530700077006856) (lf 3350935) (lf 131953610063926)) (node (lf 127555161366694) (lf 118761685827734) (lf 3506497) (lf 1695828))) (node (node (lf 92918464454789) (lf 8855301943827497320592) (lf 66527500509225) (lf 11543830572)) (node (lf 100615582834835) (lf 140200551866527) (lf 132507057660081) (lf 16107405424)) (node (lf 123705863954585) (lf 1794255) (lf 3391763) (lf 12483231802)) (node (lf 1053944579064430763) (lf 68725718605909) (lf 3342667) (lf 14362001492))) (node (node (lf 647185) (lf 66524279136297) (lf 130857723322538) (lf 15033171975)) (node (lf 10268893321) (lf 11806208975238511067168) (lf 712759) (lf 131952670539816)) (node (lf 24741763391523) (lf 663631) (lf 3326241) (lf 139650862661696)) (node (lf 4228259887) (lf 140202833862815) (lf 3408225) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 1603338648727093284) (lf 3457393)) (node (lf 11879456909) (lf 1423172670715281452) (lf 131957301805228) (lf 13087473688)) (node (lf 1302559) (lf 97926681079912863791333380) (lf 141303419248833) (lf 102266795671606)) (node (lf 8486285992611741450374) (lf 132505178546321) (lf 3178813) (lf 17047249022))) (node (node (lf 581639) (lf 97318390276241) (lf 66527500755017) (lf 3416479)) (node (lf 1286297) (lf 106115691405487) (lf 1974385) (lf 12483526714)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 3178761) (lf 105565599039546)) (node (lf 1400875) (lf 119311441666201) (lf 3195205) (lf 819279))) (node (node (lf 110512261243017) (lf 11437260579666835849238) (lf 128108608430249) (lf 12483354682)) (node (lf 118209782145171) (lf 9371810785588751483038) (lf 8892402629997261095088) (lf 94569274638376)) (node (lf 123708011454621) (lf 1679437) (lf 3277079) (lf 13087801408)) (node (lf 59926672416805) (lf 68725718556749) (lf 3342673) (lf 16107044948))) (node (node (lf 9961593105864873607174) (lf 66524816023577) (lf 68726792478821) (lf 15435874311)) (node (lf 50031738707987) (lf 106115624206496) (lf 208915598770236) (lf 100067101294636)) (node (lf 55528088969221) (lf 1712335) (lf 3227943) (lf 1597524)) (node (lf 4228243495) (lf 1843297) (lf 3375461) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 62125695672337) (lf 130857454854310) (lf 3252619)) (node (lf 11879587985) (lf 35738356244535) (lf 62129856929839) (lf 10201235480)) (node (lf 2080595991) (lf 7896134315035445444742) (lf 141303352131776) (lf 109963377180726)) (node (lf 26940786663433) (lf 22817710148) (lf 3244351) (lf 123158724870216))) (node (node (lf 1630343) (lf 132503030833297) (lf 62129454227529) (lf 3539325)) (node (lf 1237015) (lf 106115691372703) (lf 13577312605488510992432) (lf 13423050824)) (node (lf 35736342700049) (lf 745551) (lf 3326221) (lf 12482895930)) (node (lf 96218878664867) (lf 1794139) (lf 3375433) (lf 16107044943))) (node (node (lf 95117487743109) (lf 12752183446) (lf 1925227) (lf 1597447)) (node (lf 7896026205551422750854) (lf 35738356260913) (lf 991335) (lf 13087604776)) (node (lf 123708011454609) (lf 5436448781) (lf 3473689) (lf 12885590080)) (node (lf 90673421238057828838834188) (lf 123160135155868) (lf 3490133) (lf 123159664394326))) (node (node (lf 1433759) (lf 1414164371881811994) (lf 62129722662989) (lf 1106040)) (node (lf 120407194837147) (lf 1153027620231053472) (lf 2089087) (lf 13087637548)) (node (lf 30239321546787) (lf 1712209) (lf 3408169) (lf 15033983072)) (node (lf 12819243183) (lf 1585320401457250336) (lf 3506533) (lf 1015908))))) (node (node (node (node (node (lf 155655) (lf 139653412798566) (lf 155655) (lf 155655)) (lf 16040583343) (lf 9445746397716005126304) (lf 3457387)) (node (lf 1140957193) (lf 12752216218) (lf 68726792429613) (lf 10470227992)) (node (lf 981871590655615122) (lf 1630403) (lf 140754603065534) (lf 123156845821996)) (node (lf 100616656707747) (lf 101553901283135817486237712) (lf 3391789) (lf 16107044931))) (node (node (lf 2483134469) (lf 97318524526761) (lf 1908841) (lf 3473785)) (node (lf 1812127763) (lf 35738356211743) (lf 140203907735783) (lf 131951596797976)) (node (lf 10805829783) (lf 12101532530700077023300) (lf 3252619) (lf 123157516910646)) (node (lf 89464347826477860678582280) (lf 122060287959238) (lf 3375425) (lf 13422788680))) (node (node (lf 40134926082057) (lf 7084346957107568115856) (lf 66528037642313) (lf 1278087)) (node (lf 47830836387863) (lf 105015911309471) (lf 141303419363505) (lf 15033663584)) (node (lf 106113677910173) (lf 1695949) (lf 3293455) (lf 12483067962)) (node (lf 102816082649251) (lf 1810525) (lf 3244363) (lf 1695868))) (node (node (lf 112711552966797) (lf 35737953558553) (lf 16040960235) (lf 1106004)) (node (lf 1261038683667218440) (lf 11806208975238779568176) (lf 1040439) (lf 123156577386536)) (node (lf 1306066984232058915) (lf 14832738501) (lf 3178785) (lf 131954281152576)) (node (lf 129753983303820) (lf 105785658223678075989245982) (lf 3211615) (lf 14362312790)))) (node (node (node (node (lf 1106053) (lf 1015928) (lf 1106053) (lf 1106053)) (lf 62125695688745) (lf 59930162274341) (lf 3375473)) (node (lf 5436219409) (lf 68723839311931) (lf 131957302051020) (lf 102264782405656)) (node (lf 10805813389) (lf 55531042086981) (lf 141304358904033) (lf 11543707692)) (node (lf 100617059360931) (lf 132505178579089) (lf 3506487) (lf 1015875))) (node (node (lf 73735) (lf 132503030849705) (lf 57731273498665) (lf 3219847)) (node (lf 10403111059) (lf 96114251527134608588390430) (lf 140203773452463) (lf 11275567144)) (node (lf 14966579355) (lf 128107668906183) (lf 3416479) (lf 12214796342)) (node (lf 127554691580040) (lf 122060220711062) (lf 3522881) (lf 14362001487))) (node (node (lf 92919001391241) (lf 8855301943827497287824) (lf 108807456308923179341512744) (lf 12214255623)) (node (lf 118207768879251) (lf 140200551833775) (lf 141303419314353) (lf 1278072)) (node (lf 123708011454623) (lf 1925327) (lf 3424531) (lf 12483264570)) (node (lf 1053944579064422562) (lf 53332555767885) (lf 3178833) (lf 15033172052))) (node (node (lf 253959) (lf 66524279136281) (lf 1941613) (lf 15033491552)) (node (lf 88520954929289) (lf 11806208974138999439392) (lf 206716307046456) (lf 11275272232)) (node (lf 55528088969251) (lf 647239) (lf 3359011) (lf 1597519)) (node (lf 7449485359) (lf 140202699612375) (lf 3440993) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 13134568226422339960868) (lf 3482023)) (node (lf 10805715081) (lf 1423205656064114732) (lf 1957999) (lf 109961363914776)) (node (lf 2214846491) (lf 1630279) (lf 141304291786976) (lf 105565330604086)) (node (lf 8486322024707362447494) (lf 132506252353681) (lf 3277117) (lf 13422420040))) (node (node (lf 1122439) (lf 132503030833321) (lf 66527500754985) (lf 3441021)) (node (lf 1253509) (lf 106115691405471) (lf 62129722695729) (lf 12886179904)) (node (lf 1318945) (lf 647245) (lf 3227913) (lf 12482797626)) (node (lf 58827831877675) (lf 123709622395033) (lf 3227973) (lf 1695844))) (node (node (lf 7379382255801213173892) (lf 105015642742935) (lf 132506789159081) (lf 12885426183)) (node (lf 118209782210711) (lf 9371810785588483047582) (lf 9445818464107209818288) (lf 100066832859176)) (node (lf 106113677861009) (lf 5436448837) (lf 3375385) (lf 109964048269376)) (node (lf 90673421238059478307651620) (lf 12839492374438441861196) (lf 3391829) (lf 983124))) (node (node (lf 1302673) (lf 66524279021593) (lf 59930565189677) (lf 15436144742)) (node (lf 1270064574955216914) (lf 140750441922736) (lf 208915598639164) (lf 102266124582956)) (node (lf 10773348923200854310916) (lf 1695943) (lf 3309863) (lf 14362001475)) (node (lf 7449468967) (lf 53332555735073) (lf 3391845) (lf 15435874404)))) (node (node (node (lf 873787397950718084) (lf 35737416572945) (lf 1071984270166769830) (lf 3375481)) (node (lf 14027071633) (lf 35738356244527) (lf 69826572574823) (lf 117657945423896)) (node (lf 4228112411) (lf 8486430125394151096454) (lf 3162371) (lf 12214460470)) (node (lf 26940786647049) (lf 186923151433796) (lf 3277119) (lf 13422592072))) (node (node (lf 1122313) (lf 106114751733905) (lf 62129454227497) (lf 3383707)) (node (lf 17044108140563) (lf 140200686117047) (lf 13577312605488510795824) (lf 1278031)) (node (lf 53328528744465) (lf 876623) (lf 3162383) (lf 13893058618)) (node (lf 102816082665643) (lf 1558297154291458074) (lf 3408201) (lf 16107823216))) (node (node (lf 95118293082253) (lf 12282282134) (lf 7449976939) (lf 1105987)) (node (lf 1253401) (lf 35738356260897) (lf 991319) (lf 109962437656616)) (node (lf 8265006124671624773784) (lf 6241755205) (lf 3490073) (lf 117660629778496)) (node (lf 96768634470540) (lf 121510666272924) (lf 3539285) (lf 14362116182))) (node (node (lf 1695903) (lf 1414163272302936090) (lf 62129722662957) (lf 1015815)) (node (lf 102814874558611) (lf 140750441808032) (lf 69826438225983) (lf 11543371820)) (node (lf 30239724216359) (lf 62128917192781) (lf 3424553) (lf 819267)) (node (lf 11745452199) (lf 1585320401323032608) (lf 3539301) (lf 17046683748))))))
set_option maxRecDepth 524288 in
private def p2281241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a302c6bb003d18063c0801e8be71e5400f45eb8dba007a2f2c6fd003d17863b8801e8b971dbc00f45a58cba007a1a8c351003d0c1e183801e86030c0400f45a38b4a168a2ccc5a50b3115e62d285788adb16942b645658b4a159229ec5a50a790d162f5834480eb17ac03a45c58c3a18022bac61d0ae916e630e85b88b8318bc2e2400d8c5e00322dac62f0b6914ee317853a8a7f18b429f45b18c5a17922c1c5b10b0516262d885888a9f18942a7454b8c6a152a2a3c6350a8d0efe2f983be8a9b17cc2a6456f8be61702232c61708c9154630b861482cf18fc0b340a98c7e02a2232c60708c9152e3028464877f17841df43458b960d120b3c56f02cd02a62a580a88a9f153c054454d8aa202a22a3c54d015101d62a380748a7f14fc03a45438a8601d246cc03111b1227613b889c906f00bc41b47398e7e1ce23d0c4410f4106160198184830700cc0c1438786da0e1a18ac3030629128e1b984a287cf0dc41f3431386060c4a025c02f009501260178048863300d418c438586da0e121c4c36d07110f961b883e4819700c406549138592143202bc03700ad036e01c80da81bb00e406e40d9807203620ccc1ff0331065e01d8196832b00ec0ca44b186f612c2259c37b09650c76183831c863f0c1c18f4059806e0162471c20311c50bf615f851105f9151628983eb08090cd618d83348a47151403a400d8a460032488c04d035506961858328830306040d2490f888611243fc490d838607822c9c63f0b25215e04e88569217035412e4909847a08ac041490783820a12482c1c302d5240e06b825c92030fac28648ff91a613da1d4c0d3075123f604188fb807200ec12c48e58e7e239247cc1c50509207e40f84f286c70d8c1b484d691ef144425384d28acf01d429f862d0acd182622486e48a8b18242a248bb89b622ea47ac4df09c21c92479c48d09ad20ee15c82fa8e731ce441d86b491e3114425384d891df129424584d691db0c6c1d340cf819e0eaa434c25d04b6034443448eb8262020a1e0c3c1074d22b626d88ac91d30af415d808290ab08fc42a48e7859e0b4404146238c46189431b84f687c3121c24187f887bb0f841a483dc91cb195404148e388d6072a470c1c103bd237e0e0816a91bb014c0d8451f8c5a147c00645b78c3a16da29bc61d0a6d106e253841a8b9b17341a2488f887611ec44784ee90fb236c43e84f68ac311bc2438560866b015419a48db87a20e6a46cc0c50182149a46bc30b082123561c0832c91a721f41cd48d189ea210426148cf830e2112466c2390452020a42ec4110bf721742fd48cb88f613d22adc6250ab515860f487128a6714cc2b048c9843609d441545418a8201d2463c0ad021104be0978108918b0e1c461c0750b9e18b429f48c1831a096a415c82b09dd15fe312857e90530bb4414857e917f0e041ff48bd81aa097a45dc4e10e65171e2e38344917306d413d48398d5a160605a86d28abb160430b855c8baf20e42eb48b790a215f245ac14101c9228605788a091670c2c1ce48b18536096a457c04701d522b626e88069157034c12e40ef81de06aa454c18704b5229e0b881a88b930a341734529868a14a42e448a580ce07a2451c1ff02d2073a450c12b0211227602384ef113a039a44fc4ef01ca2276314855f8be6157a44dc8290ab522661c0832a912f034c12f489590660b9a449c2b3050d224603a82b10a8a18242cf488f903e13d2446c0d10105222e09b82e8911308bc041488591122214366488989de10ec364488589de221435e842709b6137426f86d30d961b1425388878636106a442c4ef08821b22441c4a7031a1072118c2450462020a2e1c3950105148629085c306892206069886082c30e0c261415f82be01dc0b0487f889a13ba43ec6370bb318942ec487b90f2020c163c0fb058e0a1a43cc1bf10f117162e2834490f30b141424877851a1d3a43ac7f305261c1a297c2ef0b5214bc2eb839c90e70b2c166808290e30fac28442b783820a2a15ac2b5056d21be113808290db0b2412e486b85820b0c04148698316020a433c4dd09be1bac18d86e490cb0b4412e48638956020a430c31b075920ae41582ee90bf121c27a485d8c2e18e242dc18704bd216615f8506856f0adc04145db8bf6185c2ed481d8316207242bc1fd0252020a40ec2bb04b117de40e85f690ab08b404148538c22214631a85f6909f20ac17645638c5e158a2c3c6350b0d213611981aa8eeb1dd400f45f98c4a17e2425c7390caa007a2c2c6090b0921260978106908f01d41a285410c5e1712422c25b04be04c406d484390660bba2f8c5f30be118ce1fd86330c6a17b2420c8310c2116462998590907f09c4176483d8c4a188a41dc3db07b20d4a41cc6350ab120de03a804b0a7e18b429a45dd878e13ca2ddc05f03d115262dd852d80ea14b42a4419982d20662298c5310bb920d60a082e909ee20ce2d488318c6a18ca417c397080d032606480e68b1718fc2c5482d85d220ae31188298c4a16aa293c00d00ea148c31785408a4b00342938524904f185c2fd45af8a6616ba412c6350bad208e1e3839a904300341a285250c3a171a295c00d0a5a14aa40fc633103b18d4310481b82a6052404147a18856110c3d0818d0dbd2066229818d0361205e1858398902b20543fb84310ff1205621d842b1001) (ReplayFast.packedGroup 6 0x114444341a19256202c3e2867f09b6137c270835f073a204c18881a10a221daa07ac80f0d5603d4388827709de188442882990ff90cee24e84bc853311fc44e417b923a069a07ac80f0d5609dc3ec80f50ed60ef41eb87fd0ed61d3c3e2878f0cfe13f428987f302f6083c111854104ee13bc31385510c5215bc3108851104a18ac299861f0b2624ac1a1840f09be138426e817506760a641ce417b8a261fcc13b84ef0c4220940bd440f8c4220942e0830f079e0e621dec3bd07af136c40943bd8a260ef43f9417b925605ea1dec13b113e02f4062816f0e610d0e496893908fa17020bfc0bf113d05ee13b84ef0c4e154431088510c56160c3e2878f0cfe05ec49681a3035205e4021896f08fa17042a0817f0e620ce615f825a82f709dc2778621104a103c13b84ef0c4e1544310882509860e6c1fb84e1113e1cc405e816f857e097207ac7fd101e1aac3a787d904ee1b4425a82d90a3a0fd428c85e309de189c2a8862110a2209431585830b5e1f143c7867f077a03d422e8343125a004c1eb806707da1a1207ac4b505b2146427e851d07ea1d3c35585e3044209dc27786270aa21884428862b0b0616bc3e2878f0cfe03d422581a30352010c0bd856281eb1aac13b84ef0c4220943a784b505b2147428c84fd07ea05d40b78553081e178c110827709de189c2a8862b0a66160c2d7861f0b261f143c7867f097a130c07a81a702f2182c49f813d05360a74074891b0e6103d619c804700860e142e985cf0a4a14fc07a829f03e60a022a9c4b505b214741fa827709de188441287c50aa50ef61fa8221077a0fa44b883d787ae103e207839c87af088425e84970a1a0a6c49f83d682f70d0c19c822104ee112c0d181a90082010c30584c1070a174c2e7853f053e05ec176852501c203d42a3460b83ee01d430584dd094525ce461838492e324b422581a30352010c2b1c96f08fa17042e88541070a158a4b7c4bd127207dc2a043d7897a130c2db83d70735004e3e3801d0026006c316496d82820ba24b5c5950b5518fe3d6863e92d308540d449678716101a4b2c7bf003a004c00d801e8a8b0ec42a249638722101a4b0c3e9080d257e0a0882a92bb085c11086f892b705bc209484b816602e442549598276048444f4957808604f4075494f914a007244cc1a30046069a43fc0b301721892006c00d0a4a150424e85c6909f00c401780e88bdf0db41b984c08bc709dc15081390b5916de1ac8357073d0f5e1eb85e30a46127429445b18b6e0c522d6c4490442213c2774595907a13ba0d0c14104ee06842af855b0b5a18a42f7887f0b2906860a08277115e03ac44c84ef088606844a18315053e16cc2da82ed0b6217442d683e7070e17c41fe48998c5618a42d785f10b2b253c29f85230b9e17a41c383e707f90a6648c853f00ea15042a485950b6616841578299062a011c44c4299923224b4238816f02e6003414c827b04fa118c05384bd033e039a4aac20f0982130c0fb840f0345254e1c385d30ba214942e0895183720a024a7c20d129b0a7c176494b86da0dc41fe4949841e189c2a8862b0b06011c1c081a70ac707dc2604029808200a40d4435f87360d7c1ce4553928e0e741cd835f0a52178c1eb40f7814e032c2a9856301ed251e181839c928b04e415082e89287246429f85230b66155418a80030082032c0734941841a0a7c173493f843e04f4176493d8272048c072493b8a7e16cc1cd839d06be0c522b3c567028924e64968417061e170249bc0b90bc124d623e85c692670af41184931870e0ff2497c20905fd15d62ba8184925b11c4209492b87920e6a494c49b08e212f2493c3b1074d249627287e4924701f403b824e92431c6c367463f802618fa48fc2ff05f20af4466491d82f2246e05e82628eab1d6c3aa4677802619da48cc031005e039a48bc2ab055a150a194c329082a245642885be91432284089489d82e6104a3cac46709611e4612d825f026202ac06d478d82821b1a3c4c721003a004c00d86168f0b20941cf478190a612f23bec0bd11691de62a887708eeb0f241e785cc8ee3125c25e4679802619e2337c0130cdd1dbe021813f01d5112e023844b035102a606080a88eab007400d80130c291c6e05c80b30c391bf627687428cc3198417646dd8166181a35dc37f108d069622281a48d2b22bc35e4685822602cc08445c98426172233cc01d0036212a33bc01d003617ca31fc01d0c7d19be00e801b0c3915261b785490631198644d80ea8cbf1fac22186e68cbb017c0ef464d842211cc423446d895a11b2180c3010b4a149a324c4db115a06442f2428985920a12114c22904720a22323c6e908f61bb2144c2b5010603ec1444105820a0d4231fc01b0c0d0d4e0df81c106a6020a31ac44d1139007e33c801e8c5f19bc31a462d8d0218ba312c6430c59187633e86248c2f194430e46158cb2185a303c6670ee9181633586148c0319dc30345f38c8e18122f5c6730c01179634285f28bc319242f545cb8c9a17922d2c6610b9500b601685a4860f00f418343018cbe0c020ccc03b03310c761bb831c863f0ddc18f43538cc6178218cc36f060a0c6200ec01d06a5004e00983528037006c1a9401f8f12007a31ac77d003d18be3c8801e8c5b1a5400f46258f1a007a30ec71b003d185e3aa801e8c2b1de400f46078f0a)) (q (ReplayFast.packedGroup 6 0x1884428895b0c56160c11083430c4e154425e84c3104a14cc4ab88b3017e0e1444f85d10baa04e42e0849d0a5901d62a980750d3a25fc49684ef130b09b4346868710fe261415f825b09ba0644352441590a20c440ba8414925b24b435385111309261e23a86a2925b24b4310883109e60f443508513130925fe348827309de1a441478621106213dc1e886a112fe1a9c287898589b61ab24bfc691051e188441884f5125b11ec35140758aa601d449687d512fe1444157498383d2017c47482f492ff09dc2778621106218ac2d787ab0ee619943ae828f128225144b884f509ee14b41b0897f0b9a0f2c3e7850f055d25fe3ae828f09de188441884f508ea1f42496c27709de1884418892d130625fc27b4983930609dc2778621106213cc4bfc3d112fe1454289898189b620324bfc7ef0a22136c3fa492d84ee13bc3108831125a1d9c4c0897f09ed26064c0898389e209dc3b7c4ef0c42179e412839a87f309dc27786290be21884412862b0a6624ac26f876f102e17042e885e7070e0ffc1fc813b07cd26063b3827709de188441884f312ff0f443b0850f1287136c3b6492d8c4220c4412862b0a6616bc13b828f128213d427b83d106c20f344968945128625c437d497d8cda1dec4234971843e255609e82ee92871ec43de84db0a1e1f22496c4750b43136c1cf454584ee255c48c84df09c2137413d839d054214fc4a185490b9e011c1c4832a873f1fe43f5850f0ffd01d62a985ef073e01d2231c47b0fa101d63e8875d00ea1f3c28982af89b61f6a0cfc2f51206233203ac47b0eba1eac3b98665096a09dc1fa851709de18ac31086270a6620c42a8876f09e60f4c1e580750a8a04ec1fb8847041e130a03ac27709de1884428895b0c5614cc3b786270aa2160c30f859309fa1d743d587730cca24b40ba84110a8a04ec1fb84bb09862554231800d033e01d407385a10182029c15782808a8b09dc44f84e1017a05bc391439f84ee13bc3108831073e223c27b83d10a8906e60208947037125be36380b3017218ba2a2c96f0ec50e7e1cf827709de18844128545114f13c41cd45458a8a09dc2778621106225ec313855109e624741e6819d0dfe25c20cec27709de188441884f3079a189c2a8891d104a251c4bd88a70339151613b84ef0c4220c44bd87590ec611ec45384f3079a1bfa1cfc27709de1884418897b07a213cc23d84730c5217c44a68621104a18ac299876f0a8a04ec1cf497b87aa252624084f2811b088c04684c2916b09dc27786270aa2247431585331232187c2c984bd116a118c08d811705010e7e31485f1129a1884412893b0c5614cc48c839f125625224a6c36d06e20fe24a4c62b0b06211c290820f129216cc4ba493b86060e622a2c94712562532232c4e111ea22ec39385450e39112e31385510c56160c261844b0709067613b84ef0c5614cc0758041115e1884412819d037314844bd419d84ee13bc315853301d6010c44f88af109e189c2a8861f0b2624ec0dc8465093a25f429f85cf070a130c0cf819d02cd25f6090811d050124ee13b84ef0c5614cc07580430082227c457884f0c4e15443108825017e083c49d817f0a3e25ee2d98979862a0e724bbc39f12eb00a418a497189e60f444b7c7eb0a26254e26d87fe8dff09dc277862110a2256c412862b0a6624644a3891b041e088c2b381190dfe039a4a6c5210b6622bc075839f00820c52499c5cf0709229e13b84ef0c4e1544310883108f613cc1e883cd07aa229c48ec36d06e612ea453c27709de1884428895b0c5614cc4278825128e229a48dc27709de189c2a8862b0a66188426184bd011a22d408c81170c6a039c1c280410ba6151c29248b5828a159c2b4849d0b81229e13b84ef0c4e154431088510c5614cc457889f01d6010402180bf0dff067c20940bf898612f41c285d30ba2173c29285c1017e127429f45ef8bc60a3c13b888f0fa1178e147822104ee13bc2f1882b0c561884313813d0b5e14cc41288310aa2250427a84f7090211cc1e685ef0df724644a388468c171bfc32586fb108d158e3da877f0ce2211a2a9c0a50de103d61d88404814b203c0d080f5101e02942a9417d85fe24cc17c416d82da149402088a682db05b40be81a28aa7136c3b5881309c21cc42a1c2bf05f1146609e854288fb05ec074429987d6101a052c80f01ea02943558277053213ba22fc3ed07d2020c02f8684853318ac29982770d021f1c26d84df09c2137440987e70e6220142538299115e05043f9840f87d620bc473850a8533204c25382990fcd029626d86ab0e9e02944054343808205d40d440a5902609dc277862b0a66255c11085e30c4e15442c187c50cfe137c3f380a50fe60fac203840506fa0ec426084c30f4e117c023860b034d029633f87c509c21cc413b84ef0c56137440284df0a66255c11086d10bc616bc0a08343116a16b429180bd0536155413180cb032202941dec0b90c5903d640780f50343110c3fe4165835205940d340f5901e1f643a780f50d560684034880b04ee13bc31485f10c42209431585330c3e164c3e2878f0cfe136c409850f0a221fcc3b5813b1256256445a893d02fe22bc075811d07f60ff4020835912a506863fe81a10d550d0e0a0894c8343202c0d087f30a1e0f5a0d0c27709de1884412862b0a661dbc0d042998f4e) (ReplayFast.packedGroup 6 0x18844188483042e13cc26183d106fa1d14203897b0a860fac37e871484571cfc32a891f068507de23a874682e300a40b8874b0aa61cd4149868f04ee1d04277862103ee1d144bf802904fe1ad207cc56500521ad439a868f04ee1d0427786210e6e194c03a822b0e2a212c07c81630a5610543a340f989de187c49680f9015108ae115884a84ff00a43a0868f04ee13bc31086f710a201d44bd884b04561c543a3841106161cec4b183eb0df908ae39f8655045620bc47385088457006439f865507d60fb422f80db059e063c13141f78d1e09dc0dcc4ef0c4205de1e885e682e300a42a9844b00521a3c13b874109de189c2a887350442130c1be8621106201d42a984f307a21d1420384db0e8a1d441f5814589be1d0a091c2f905fe08e4435408982ee068a014c55300ea00a4044869b0c86051409186a702fa045a091c69b0c8605c4241812282e313d431b883d09de09b426d868d0a861ab20a2c69b0c860a44091c68b123e045e270868c811b046409183fa81131a74348828f04e613bc310883109ee0f541e683d109ea18ac2c185af0c3e164c04686a7130e09cc08b86990d261a8413989410c82211c042821f05de0b9c044829b0546069c3568179028a0a7434641458d36190c13184df0d3e103c06b8862822f0a8408b82e8811b1a44139828f111e1a8a014c0750aa600a4046814502e1067611d82fe82e31f5433387ad02fa03d20a2c46304ee13bc3d686670c4220c427a82910e06247c07ac4e10e45023601480750aa61d742f782770eba0a3c3ea84ef0c5616bc4a289711282188441884f509ee02343e840bf81721b72046c6650f560d843b98475108e0f2c3e786670f5a136c26f84e109ba1f6c3e6872306561f4a014c55300ea02fc046802904ee13bc31088250736051404682d909e20f441e683d501ea11e43da827709de188441289470c5614cc48c85830c3e164c0b8416583ee07bc0d1414584ee13bc31088250736023424383d1033900a613b84ef0c4220941cd827709de188441289470902120c23d847305b218ac299858307a20f343da8345028a15cc0218223005105161ce89470b8215a413b81b902ca01040a2811901cd05964a385c10a4206e42b485b3028a08ac18a408d84ee13bc310883109ea13cc14883d1011a067407a402982ca06a40bb80290739067613b84ef0c42209426d88b3033903d626d80f503a508ae13b8635023222ba0e9c4e10e51067623280f58a860bfc389823b1019023616c80f504ee13bc3138551123a188441884f307aa0f341e888250c5614cc4a3819d0b82148437f808d0ad216cc0a281190c6a039c02089788377083c19d40f5868209dc27786270aa2188441884f307aa0f341e882d9033a023449788b4817f09dc27786211062154c03a80bf0376074c27b828f05221adc3b18475090a03d210ac4a50a0903d637c87670eb209dc2778621104a24ec26d876d07f203d43b041d38aa602fc13b84ef0c42209431585330b06187c2c984f107a20f341ea822b090e11e414c87590ea6195c0b8c5cd09361184021821502ca06a40e981710a5609fc05380e6893706e408d8117822e09f2230c5cd0ada05140dcc27701d622bc0dc429984ee13bc31585af12e225044a28562852b02cc05c85a48457154c05f822b128609dc277861f077218ac2998621104a18a42b781bb09e216bc4a0829505310ee626d87c8853309dc277862b0b5e25144a0897107aa0f3431088250a661bea115c55307a202fc0dd807504561d9c35b876101ea1be2115c27709de187c310882509e218ac2d789711282251411583d5079a06ec314856f0a660a5413b84ef0c42209431585330df61ef42b1827709de0a64310432b894e103a14cc825073a0c2c3cb84df07220a643d7429587aa0f44278833f08c211d42c9854484570f541e683d10f6225f423a87ea8377178c23d8762817f09dc27786211062154c03a84f509e60a3c14883d10df21adc3b080bf0ece250c07ac6590eb609dc27786290ade03d40dd837d07221d5c023832d06161d8a0ddc40711de08ac22f40f584ee13bc314856f01ea101c202837d07220ee43ab80470c6a0cac05e8317075d03d61f483ed0eaa019c34240bf84ee13bc310883109ea0a3c27983d5079a0f443b086b70cae1d4c3ac86270aa2067404680b3017218540b1891b041e159c26d81190eda18d426f87570ebe0fac07a407580ea1a3c3a08553017e06ec14a874a837706ec225c47b0e8d06ee13b84ef0c4220c414a874b037613d214ac51112f506ee13b84ef0e8e188441884f30c4221444ad82d90c4e154431585830e7a1cdc1e883cd07aa1d1428987510376085c0b9893903521744021844a83770a542cb85850a5224a424d820f0376152a05fc0bf00ea1cd434787410aa626244c7874693230504177498f84ee13bc31585af0e7a1cdc23d8475090a1d2c4c784db0ea2143c1fc8744931f25c439e87370ca60f441e687450a1e1d444c6c98b108e04e415682e89317083415582e6931302fc03a868f0e8209dc27786210aa625fe27885e6817f01d42a987410d1e09dc2778621017e1d2c41884f307a21d14287897b89b61d42496c13902fd12760c8841c817f12d428e868f04ee13bc310883109e625ec1e680be8687138438a40bf8d1e1cd41fa873d0e6e194c3a3827709de))) (q (q (ReplayFast.packedGroup 6 0x1e403b82d785ae241a2aec047034e1574073498f8b06069a4c6c9870e52262627087fa930f07040c8816a92ff1b8c3e884430fad258605e889e87af0f5c407441390a2104a1ebc3d703820a2448bc4e10e6115d62ba891692671484499465d802e1972470c961120d237e0c488de90df005c470823510dd25f63fd880908f6203a4bac6f309c61baa4b8c6e704421fba4b0c1c1002e017c15a8873051604b443d80d905ad22e623d84168e2b20443f8850f10110ade08082b68aab207c27744d3889217e420940958e461cbc45d87310e5223cc396847b08da1c9c0aa86510e42025428986d705f21594435446d87a205c204ac19b0e6223cc396872908f6194439081550a26247417c8123053621ac15c82c30dea094404a80a10e2a134c148855509ea25c4318872b0b2622e4236465d838208a432e89748f030ae4142449f893e1e02269c9610d090d9626c836509a523ce390865111e622ec39748f38a2224744798147046125ee03181e891e70bfc17c824510d523ae24388f28f1320c4279455587b20f6c3c4417182e213ca04cc101050d00de01b82ff05f207f404c88ea8197148c2aa80ca92e31b5c37a842f08bd245624283d309f520a613984ee8cc324b412d816b04020b522a2c221008e09c433044959052069a1e2c10107891246149854486970ddc1bd841e84a312441a584948493092403c82508baf08942eb41f584e207d20b6c26b02d900361b9800c885b10b448a457186da15c2061c03101850c0601683008b5b09cc2d64881876a2202467c017119d255e1388970922309c44ab487f846a244241ac42d11ad15262888834806b00d42a446498c9222ea39fc0b510fd19e639f86788cdf1f0c337431f807a0c7a295c169032902ae05580f0861b0c342954979913603924bac2b50509258e05c85e492a70acc12d432f875e0cbc1d5494192821594474484591e2211218ec03d0639250e474890301050b160c582c504b5250617b82f9045a19ca49dc47b09e524e60c4841c919f0064467493581aa0eba497c3d10d3924b612f813104b524a636480b90bd5247e1648506923b0bfc17b82c10ce5246e1ec83c4922b0f44479c8f311ad243641884f691e717ec27d48f1807200ec12f424d835a108c12648b583160b3c12d489381560972446c18d04bd214e24184f48e6f02bc39b412b8566097412d818b10a608fc041812b1125222623d83d1097a2104279487d91c614322f5c5eb01661b22431c87f0d0d217e149885e8ccf1b0c33380b3119e02fa430c75d04361c0a429c67305e9210e30a80b30d6d20fe15982f6906b0b042558506904f10a4209475386f60de4282473b80a606ca39bc12b01b51bfe1f485088d83064412f467787a213da211c1ad013206ba183c6c10ced081622a831b08450366100820502d5006e00d801d060e18141f583af074e0ecc06c46fd8916243223ac47509e91bee11f822d11d2020c130c0d104c11b76277874c8ce7054433946bb848206b2349c74d09ba137c27084db0e921d0c38a87510cb21d2c25384270e9a221c20e873b031a113436c4673828e020a32cc74d08761d1a2e1c8f10caa170a32bc3eb0a1e141232ac4a70a0a04d428340fd81fa0f12326c23709a5190e23c84f48c2f185c31e4641828218ce1e883fa8c2f14cc07345ef8822245419345e7879613da0fac5af0b0607d22f1c12704b916860a8814711d216820fac1a712e20bbc17381f5027222422edc47309e9175e32684f48b7718cc27b45b385260b9a2d0c8cd05ed04ce1d683a7026602ac06c45398a7e14e402d459788e224d22c2c853082115ce01f8209035515c61c186ba8ad311fc25e4567828220fa2b2c151047e0bfa2a5c4110bb60e622a2c21b09060bac41984f4839707fc0e5452781fe241c31640ff81fe0a1a0e5c1690395126e121888888ef23a412d825d03262232063c4771139030e06380c30a4d0e3e11e838f11e5119642184fa88c3210425e445f881e121c413863909e910de1e884f70c6e176440b440f890e22721fcc39d0bae039a11cc3cd047213da044c6cb017202221b0c6b30172185a1a0c0d510c10cee1e8832b847213ca14cc47b0616217427a41d38bf2104203ac3d1106900a601484430e8e00a422187d1005201d4221829903a50c5605985e483a7254c2a181d28533110c22487f90a22254a11cc6370bb20e62115c29b0a1501d62a98029088601d411588ff088611243fc83d1088610dc11c427f8f3a0c6c3ee423989c2137c26d87b70ce61fdc32f87ff0fbe0cac394422b8aa600a4221844900ea16840fbc3d110f905c631b85d911b5022636580b30c0101d61478762805300a434780750aa605c4044822b0dee195439f827709de188441884f509060a6207cc2390b75022601487410aa61a3c13b84ef0c4220c40b884f707aa0f3427a862b0b5e1cd44b888250b061cf439b865301121bdc1098479090e20ac1738521027216cc42381f5034e011c4ba839c811300a42a987410d1e09dc2778621106205c427b83d10e8a1ad41ea83cd09ea18ac2d7873512e2160c39e87370ca607440fb85210b9a15c413f875101f21d2c110888f10560b9c09c8847109607d40b18899011109fe4b8898c82e300a403a855302e21a3c3a0822b0dee195439f827f05331d2c0be834284ff09dc27786270aa2) (ReplayFast.packedGroup 6 0x1d4e3f284e910051c8638087f908821e8a38cc2c904c51c06223843b0f3d1bee1d884088dc30364195801d0c0918be19580d9003a18ba226c44d08861e7a300c32b003a0364300469b895a216233cc4a70cad19ce26f86e510ce249a331c3b111d91976287880a8c9f0644422461b894e114426843ad84420eb2307c451083517d631084ee875b1124415403d807200f41d643f3892a142428383f30bab12ac04145c38e6e0a1a20ec4a7083901ee39684eb1001012603d8048801b01ec006403780f600da2d0c07b10a9164603d891c8b1f01ec4c1458d80f61bea00dc07b003504ae03d812a8b1701ec4a1457f80f625022b6c07b0b41157603d85c28a9f01ec339412380f6048a23bc07b08ed126e03d849a8a8b01ec4a7419f80f6067a0bec07b02f9146e03d88cc803b01ec00e44d580f623a2267c07b10ad125603d88e6886f01ec43943d780f621aa1e2c07b10d10dee03d88fc86f301ec484423180f608c21bac07b10f50ad603d82b4810701ec041435980f6206a1a9c4ed0d890d3e43f816b0c3906c60c6845506361082050c09b014206c21a6c3d907890d1e23f843f11390b5e1fd835907f90a0e10d828d049f09a414e82e681830504464407b8f86153c3e1807b092a030203dc07b0dc1079624084fa81b302e4183407b8f860b5c3e381e501b21f0c3db82830eb6223c127807b0f8e0d341a78347051e0a4c18386790e020dd414542838f860f5c1bc837b057e14320f2c1e50f85093e1a6834f068e0caa03fc22105cd01ee1a7834d068e0c1c05a834d00fe01ec463408186b2211a03dc69b049e0d341a78347060e0a0c14280d9033612d4331808100fe01ec07f80b902160d4c12582f485070a141a6834f068e0c1c07f875b0506188441880d90f8e0d3403f810706ea1c041bbc483052613d21bac66300fe01ec2ae42838f8609dc2b6424f8f861a6c13b80d90892066c25a808100f60a6c14183750eb6093c4b580d904421f0c13b87c7069a0d3c1a385b30e020c1c08681de86eb1f0c15c83d6869725ac173432b81660c1a123c30b08f60caa0f3c3c7099d03663e183770f7e0dd41bd843709aa036434d81e704ee09d437082410eb5079e06c837b06ea0ddc3df843709a213543e181e7048e1f0c3d9869b04120de41bd823b046e1d6c28d86e10ada18ac2d7856705361432123c2470a8a1d6a123c08100f60b641a5824683cf1efc0f387c28af7033412f434b89ba12541a587ba8adb13bc22187b6886f1f1c3e187bf086e1ecc0f3c4db03ce143c3e5455d81720d4a267c137080d10de3e1855d06ee1efc267856d09ba1eec3db84510f3210dc3d6456d869a0d3c1a38293051e1c0433c83070cc601fc03d81e903c2018c05983528ad70f4431144cf899e079a2aec7c30f7e157437084530a9d15763e1875b03ca109c2ae87b309de188441287ad11b61f1a2aec7bf0a2a079a06cc34d069e0d1c06c43778f861efc1bb84c903cd153e26e87ba83cf136c0f3454d83a2124a0f2c34d069e0d1c0f245458a220f5e26d87ca86ef1f0c3df837707ae1f2c26e841b0f7514de41985b28a3f08dc0d6449589ba138424a449f8432211a24ac7bb031a1c8220ac27505cd0f5e26d87c285af138439041e78ea61f2a0f2c2770d36036605a830681830ddc1bd8424809324b41628082801b03044c380170382238402481e7050a0b340f280d90382030446f865d130e0a1408c829b05ae00343b442d78382030446f865d130e0a1408c829b001a138438b41e78182261c32e88df0092070447081df03ce05ac24681fb12460b5a15bc6ed121e2022144c12101c908a624f882683cb242424681e4832f0f443c44049838223840f388e10382005c0ef8229038205ac024819704ab1c5c2708768832f0a240c8876d09c61d920a1c26d0ed1012615b81c1003a122c02481430512203426d880882870adc00e848b0092036639684e11011012647081c1051603ec4378907009203644c381198dae138437740d9838205ac06c8197051225d2024c049018323840e0828b01f621bc48381c102d603640cb82890182204427188028183004400c86488093241c14d800d87ae263423d8221087e12d432e88df038223840b58995132605e4327828b09c203cc3eb800d04ca02d435487890b5216342be82ed04aa03840d3400d82f2021423d816307aa0f34024830b04ca088421f878b0cf602d435480470aba15140e981a702320304309857d097a10540064049810a058c0bc878b07a20f54132847b044210fc02485f50bfe17e42c585830c26069c44c84c30e320e12024c3d1079a0f54132847b044210fc28f8049092a069c2bd857f0b16184c12a84c3097a00c408c8385001a1754054856d0285147e21f8175062222e2024c02f0a3e186c26183850ba61c6429b85250b1e0124060854c8a3f00bc2d7859105da1c641c284c30c1e184c2a7851f0a6a012407082548a9f02a42a78049023214dc2b581428e3300bc2e985370a4a012406082548c9f005c0e0828510e602141eb898d08f610fc4c3872302d605e439782730e32193c38f80b50d1a265c27783d5103d26661e88554932f09c411084ef0b5a18ac3108627028204e42c187890aa2069c1e684c3008e0e142e885cf0b8206ec29f49938cba237c47081c1132626560ef816b03f6093a4c9c9870cba)) (q (ReplayFast.packedGroup 6 0xefa004c99d06be211a000c94305360a8c000812101ca227c2ac855b0abe209441881770b5618a426f82ef110a13d41ce84b7081a260c386400184f20a8c00080070012138444840098062227c2218670800f244444d8956800309e414d82a309c20ac42ce859f0b46171404585230002001c004864b0c8a02cc05c800d0601022e29c808b05de14bc41584dd0b5216ac181899d11fe20c42ad83d509ea03ac2e6840d008a176c227408b8412022c07585590abe2094418890d0c52251c4cd83d5110a14a426e84f5013202cc22e84750f6e11bc2a2851906c11c3638987070e1a1c1443bc50f10e1219622184ee83cb0f540f247b790f61bd237bc8a90551040e35a828f0da10196007805d00ca020c08183068187110c4a3839b018613c44ad452b801e018c295465b8dee0a4c43b45fb8cb6170227fc4ff0d5511e622b84d887f323043e942a389b600ca13ec8990d3908be3a488c10db102060c3861c80671f5c271880309ce1cbc04080331012114427e886506361f0c490417b8dde233c49040a7814e039207bc48908f21732073c5330b0605ec073408181021f5c3cf8033101213f427188651006063422987b7045e06b2040c6ef0f3e094c3eb85fb0e9a0a8c3fd880f10d209c43d28047088a0a3c3e0867b0f160c2c11c80810b2624941d0827d01ee0fe22fdc5fb0f3f139c39745fb8bf61fec40787a5124a1f5c162803310121edc3cf88028f6f22340c684530846035a3cfc9a5128517ee37787a50ff61f5c222880f061617ec4a1466185261bd2306c3d10b7518162bc8702817f02fc3a045798d8602fe00680be886b10d4215879e89ff0a3c4a044d38af2183216ac3d90cdd047608e80a70195081642888d683fb0ec418f404988f616f2019c4db09ce1cbc25a84db09c613f416c880f10ca200c01986ef031a096c49680490e9a0b54147820703fa08140d687fb12fa1e9421387b680930634024842308aa1fec33087a4806712d426d880f09a6088413880330e9a0a8c14782e70b5220c44be84f48067136c269880f04e2181426982710442136c40784e30ff613fc01944d3919a136c27384e309fa134a466c4db0d51134e432880311ce1cba24fc20b093d067e1b6819e8453085c114402f88f6134a010c02f00410eb613983ac866b115419a449f8526127a16bc94b05ad067e0178972810f23ec0cf4021810e0082024c8f1009100a60cd8028876b005c4664335876a0cd24c9c4bd09820d6c1c240d78072035c041498b807e039a44ac13d044a0bb2302c605128521ee460870a8c0b0a4c10d889506ed03a621d86a28097012c07440338f820a8c01989a70e99170e43d86aa832b170c0ca44d188de13422dec30b0b4f10f420845758272264a28cc8a91251020602385a70b7a18c44ab894513160cb427b847501010ef605c8604855b221c3d342ab82721462154c3bd0da1069e1818410806711ec11084f50c7a16bc4ab86370bf217642c182ad05560aa421f895b11a216dc0d380330ae916de01785b712e50996132868c93530264009499d879a23fa4b9c043008e25ca219c99d0d4d08a621982288e77115c24d873b031606b239dc45709361cec04147b3830e248238dc8a90f651986367843d05b21c6c14c8661134f0a4c4a1486990d21aa20a1c2d902851c7638e82690f49269642f84870c6e17e441a49a38d1a09a435441438286268c13486d69347050c37749a1843615a22fdc85f090e05cc2fd499f87aa17024cec0b50d99266e1e684f6845305cc23f8228932f10bc44e4351816223ec05a80b704ba096c143828501a205a41a88106932b22a44b74993827a15024c6c6ab04ea203a4c3c27104e61aa2444c293051e2222065c031019517ae3648709001a17aa4c1c00d1251043e08781e892eb03541d5494392861c3a3bec77d04b9253e368800d077b02cc1de4937926e1a2a4a1c9430d9d24de34789370d0d2226367870f12861d3227fc3d108f610fc27988890c7613fc2f886409287003438d49418d0e1a3c149868b126f003439f401f816602e400f45398d5e1b5400680b3126d00b605c802c8043008429c4927811603aa24fc643093d010602080ea8ae703ac2b982ec905b1b3c134882d1109248e05a86b0923b02dc05a85f2921702c42f94909850a242414546f78e220a3c37b4909825a041a47ec5ad1015099605a86b2828709940a1871684cb0994139872e91db084c2d948e9884e06ca473c0d30d82219a470c42f081d23360d58227046a020a463c0b50d9522e605a86c6913302d4361487b816a1b42439c0b50d8914ae1bc81e883ff07fc295486f832a21ae131816905090656131828503fe065216bc3fb05ae0f242e04869816a1b3a433c0b1016e18722fdc5fb082d19860c686608c9f00643274865924a204242cc62309dd207e06c801d103d215e25782cf0a19215606888648b1b06342c643ef87de1432422c1570296020a326c4530c99209e1f78504903f0cac312481b854a0844173401b81b2006a40cc3d900251f2e24d88188f8f08d40d547c3832210823dfc083092a240a1e2c8f1092a0f123dbc7b711951eee23d86c888c3118427a47b7861621723d9c90b0c39107e22984a7083d1eb625684248f3322ec408475b824a2242095c427113d03de08e80f6807704ac01d89528ea71d4c26e84df0fc1) (q (ReplayFast.packedGroup 6 0x241c14a41838526086c24184bf0c2220c427a411587862122032c7130da6009e006802181720c52000c00105260a6c1518021004d00b603281e880430a6c0008021005a0a1c056829b050a0a4c35881bf038a241c14383f505be0b6c16c85f300ca269c44286290be218cc1f1850d0a12147426284c703d1008600082df05b60a6c08a8021024b0494483828701f603fc0b3c0b906c223ec494886d04b602f444f844308761e842f0873b003d049648380ff0249058e246852a824b02e430e4115853600041428293022a1bd408f816904b5047e07f811e822b000414980f389c21c3a016c00105260a6c151802705360004142828705260b7416d80df0042045435886b30d8e07140df894301e62214313855107d621c4489850f092e12c436688c10d5e1124016411585260454383890712dd045607f8285050e0a4c06f806b120e06fc1b0894301520e84079c73710d902a61de80f307d6125c489406b850e01ac1d08737024901ae035828480631384367402d8f7612f2010c001052613844a1400185360a8c018802705360a8c0008031050e008417082e3027a04e413c80df015200b444881eb03f204541d0873702c621b4359416381fe0494483886d06c1049607f86f510d6047e05c85ca822b0504151802d050a04f413c80f30f1a1ae435886b30d8a22140e283eb10e218ac31086271226143c41885510d9a12c44cd85db03ca23042e086af0ba211240fa8047132503ce142806b120e25bc07f8907050a07141b083bd10e203cc28784ef0c4e154400f84bd08f624a2079c3eb10e2244c28784b11182007c224853880d71c1c38286f507d61434034c06904b500b63258645120e03fc01640318042137c054802100020b84171813d05360a8c14281b501e61e4c399810d0c5618842c488311336190c01885cd0a7a01ac24387fe821b13bc45688c10de6110c3ff40f385360a140da80a90042000417082e3028204f409b80f30f1a1ae4362888510e218ac310850f0b1220c4366899b0c8600c424185cd0a7a01aa079c29b050e037c07f80f30e4a1cdc43583bc81e70a6c14281b501e61dec39380f70c5618842c488311336190c01885cd0a7a01ac24387ea81ef13bc26e87ed1182197a079c28701f6026414281b503a20fac438850d0a1e080c23588e3002e0074041835507b60e3420183b10e4213bc31586210b12209441889471336190c2e6853d07c201aa054c4e1004101be3bb8669108d00c61ea8182804300844a140278e261b4c48380ff12c5008600082e3028204f409c827905360a8c06f8031021a120c33d889109ea07c40fc84830c7a18dc31c85890bb215440ed81d7097e009c1ae805b0a761744010839c80d7076c0eb802700b500c614d800105c60a9427682a3028204f409c867b055615d433d852d0a4617a41f2867b0f160a1c142892101e606d40b1806b01ee266c018863a80d701ac4cd8643133e13ea035c6310c7a02a42c4852503b6009c0eb40018536000413a8025004501a623581ca804b0a1412d81691241008e13a82670e5d008603581f9097e12f4191838480030004012806f05de16a4418899b0c860454011848305460bbc2d4858705360a140da81db03ae009c13c80210f16173429e85a300d2016a010c2ef0b52161c14d85ab0ab60a94153802081d71fc448087e480430a140da81db004203aa08ac3d509121192034c06b00d20ac2071c71510e21f92011c02500460e8414d82a301be13b4071402380de0bbc2d4802505360a8c06f80230216043640887f101c61c54438410b87a22432011c2a7054a0a8c012800100de0bbc2d488310b0e16ac27b829b050a24840e38017050e156c0118085010603ec36740e3850e0a1439b8811124205a438c872e80df059c00081ed0432082401282790546047c071810b00de0494180410b8c7a18ec29985f1109e1d6c31940e384f20a6c06f867b0fe20a1c1428891022a048405689210022005c0e381c90176020c080810d021600741c680a3007e038c4868558823f07b413c829b078e0f4433d881111220454090811f0fe20a1c056828503a2037c0728559104a13d4237848511c6080c2358011002e020c05d8099021a00741c6836b06120e7208fc11f0c79059e0008025054e059c469806f933601bc0c1c48909f5059e153800103da086410d802505460f341ea806f0c7a14cc2c484ed004719ec29683d5079a0f4414d840d050a03dc0da80e501d600840ee802311b2058c490406f8f1619ec24f402580020a6c151806f03da0bbc41585a90b56137c41288310ab613d433b84830912121c321899b081a03ac1ce85c7004a0c942d8406f80020a8c03782ef09c216a42d584df1062156c27a86770906266c13c829b081a03dc2d18289056101be00082790546086c10c821309c201bc31e8533109e0a24448406f80de13da08fc53301c901be321899b04f20a6c1ea83bf00de047c09084df07aa0f44321899b081a0a141a285cd036a15dc30180e5113e155c2ac882509ba13d42a3839d0306121c0ea8167061a113a242c48707c21fac22ec50f0a0d10363bd87930eee21dc3c343bf856222442fd859a8003000413a8942800300040f6894305de16ac41e85a9106220ac44284f5017214bc20685ea860305dc2f686328117266c23a884707aa121427d4031879a) (ReplayFast.packedGroup 6 0xa1c39b825c800f000436880e300021f9c340800705be0b7414d82d9021e1ff40858121092e01a43a7865b053e0a840a2851d098a131c25581e900be1efa0a2c3f50cba1bdc21d86f109de18ac31385330b06154423e84c1097a0d6c0cf406980020a6c0344121821600043f380e30ffa0a6c286811b07d613bc3f9862b0a660a6c3be411b884e10ac22082ad1009043e07180010fce1e3c3e2867f000e0b7c16e829b10e2142428387f307c6125c3fe810f101610ec27786290c4e17c42a883fb07fa268425e83c908e21dd42cc8297053e0a842b8410f80020482070c0e101cd043623582030961001e003806789be038a031c43f02e6068a003c0010fce001c14e827905360b64071810d07ea050403184b50a3a046c283406384f20a74086814107ea0004398829b05b2037c40581450de2043c0338063038d019e0af83dd0aa5018e00086f110160a7439887e704f20a6c10482130e2202cc37887fd0886018c4b0826280c7075403180670c5a1bf40b4801303c213141f741d583d2077c24588a2838f141c090c4a702410516460812189ba201208dc7310d020eb4378825d118222a445a87bf01aa2014258862d086211ac23388c910561c44104805d80ba078a086c29b00021f9c3f988710a1e197439880df021a04dc37b86f10aa611241e3876e821b1cc41d686f104ba230405e8815113d038e000880e800f00043a780070216038c000829b0fe6050414284b505b2203c28e83ad0a0e1bc42358203118212c2071c00105361f9c1f5810b0a1a01a6142894f00d1013648b880e800f0a6c00080e30216202c00087e70e9e00043f9814105360a8c47d82530002203c00386f1058a0974454890306f602f406a862d0936227c02688e8800f1f1433f8141000e043444881ed021f0684415410d83422562085c0010e62000407bc4e1101d038e32e88710fcd023e11e848d114901be3d7806e8097082410984d7091a1c3a005c1d5100500161ac83db105d0006000829b0546038c13a80050ea20a7c150829d0e6604341518751051e1e4c3e4868304ea037c315862103b616bc418880d133613dc1ea81eb0e26002c26f87e880171d4414784f508de13dc1e386d300960bbc09b80290de608dc005404b8ea21b4c14784f508de1e4c3e486830412002c379821f01161ffa005c8a904ba25ec06a85e4800b038c13a800105360b640eb811b051e0a7c15080050016147428483e300961ec43bd866d0fde076c07b404b82821832005c4b5051e09d406f800b0c5618842d78831133613dc27a83c707a20f5423787b10ef619b40f5804b05de04dc01489950dcd012e38386c704122654373810f0051002e13a84ef01ee19dc0a083d1021618f431b863b0b7614cc2ec85f106e2213c1cc83ff06ae0c8c04788c4800b0a3c13a8121000a04f400580cb111e051413a84ef0096137c30440cb89be1f8a005c005027a048414788fb04ea037c1f5800b111e032c0a2c6211062266c2ed81e50ac5032e13a84ef0892111c02586730dbd012e13a81c709dd002e36684dd0a1a200402584ad07b20f6c4b2400582420a3c47d827501be0014177882b0b5216ac26e800b106220f41f584f709ea22141e3804b075a071c323404b9002230442b86ed06b200a2002c121051e0014005c4df0ea61f8c46083ad0dc90016090828f04ea21c40a2862b0c4214cc41884f5109e00143de888f0f690016314856f0c4220c431585330742094c13a82a303e208940ed83ad096e12e429f8305000a002c181853501960c9c02541f187ea1e1c36681f10dda087c045839e83e322a400f4145851e09d427784dd028a0eb421d86e9038f230440a41459002230415b41218a1e21c428384a70ea5046e071827500020a6c16c811b0e8a1a4c36e86290be219041f185090a1a147425381f4821709d44c8810b0b51046e14d80e30002046c0f881f903da04843a582750cb21b743138551038d048628788710289046e07182750002046c0908693113d07d626e874883e3000439e865303ae0a6c15188fb04a6038c13a8891010a04f40ee874b044a07c434986dd0c42189c4128551028a0fac2868497114e12f20f8c3ad09ba08ba0eec50f0a12141c1f685d483af038c14d82d903ba075c147829d0e4e05041e884dd0b761cac1f185090a1a129c28e41d783ae038a0eec0e303ba23d20f5c2750c86127c4aa884683bb038c13a829b10e2143c0eb828f053a1cb4447872883b709d431586210b5e20c44cd85db03ca211c2eb895483af00041a141c7889612f2071c0e305462042071c0010e9a0a74150829f05361b3c3a6828f01c607160fb87f081c71cbc3e0874d051e0a8c06f83f501c607140bd81c703ae09c411084f50c7a18dc2ec88d10b6e039a0e3c7c10cf61e2c2408473000e267442341c587ea1c5440485090a0e1bfc1f681c481c70fd415183a110e2071c071850f044225f427a884103b506de460880308521fea004c1b70011076e1d080eb092e12f40e381d7887e1fea0eac1911241071e37780b90e35071633e84ab094a0d64041866f03070f6c0308684800300043e082a300021f2419f833d066e01cc038806d053609d40c187b10282252c2f6883109c219dc14986bf024a182a0c1c2a30f92137c3d7833f067a0cdc039807100da0dcc1b688710a1e1ef40c1860b0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x541ac828501320a1c0258509039203ec008850f003a020c124825107b601841c6840301460dac1988058809b0fd4004800701be01340e8800d016601fc129886d116a0b2416388c1017a036c28c808905520e84215889f05ca02a203fc05d009901ee1f581da80bb02cc006800909c20d82026c0df002e21b416482c701fe22a406d83eb009721f414240178012001c27086610e610056165828504061432007c015001e005c34082930b9500260038889101d001e1518007001209d4408400980120a8c00387930f921a0c0008813009620340cf81d50de6137c27788bb115a1fa4223805c8097001c1518813096a001c15187ff0546001c02586f300121e4c3e484dd100e137c45d87e9009a01760d887a88097002415180070f261f243418001088613bc31586210b5e20c417482e712ae04e4106808a804f009c389400985462044003c00105b2001c1388275004623c440786ef001225f4404804b0fe214740a083d109f618f431d85af0be20bac32088bf04120f8c3d28509092a014c0d581b3031a095c0f187528097001c13a80df04e2012c1d0817b0045012e1fa800704ea0024404880f12fa008c13886ef116a1f0433d87fb11e2000415187e50f7e0fac042804b00ba232c03a86370c721e942fc8551076206c402983ab1006095c21487c708221c3c085830f09222684261838502721284461405d8fca202445a80eb11821c6c24b81b709621e54235846104120174085404b87d6001c011827104ea1bbc45a88f10f7e0024404880f0ff621c428288cb0c72154402588030cc61e9403ac43d0531012e24b88090dde106421484b103b6268423580d504ae0d3c387403d890e10b2004c00704ea203c0e2802304e209d437788f10a1e077403b800909d2200c0c680a080131bbc47881dd0a1e22d43f283eb0079001e02584df0096001c33487af0eee1f9c3ef8009021e1f8a004c0070eee012c3d7866909ba1f840af87dd0cd601d425a850f03ba129c0268655010a01e41cb845d0f36186c164855d08de1d0c1bc8705001213d203ac04b000e23d2025c80f0096001c00080df10121fec03a88cb0c7a16bc03f817a80eb001c3f284ed0e5d012e025800100ea1fc2025c50f0236129c28283e90cfa01ec39781dd072e1fec0038121084e114c22886ef063a1e9402584251166011c0bc898f0bbd048603d872f0236129c24e8920807b085401e411b800e1d4a03dc007003713b43f240078002006c003880f0d021ff403d880b033e10ec37884ef116a1efc31580770b5e0ba417381370282082410d86d10fe61c4402f81df03d20aa4234848f0382060a03dc007101e1ff400d800100721fcc0a082e909ba16ac402883d094e046c27740398d02143c1f5865703ba085425583970da2054c0028819080d001e003803900f6057c3f7877b0f6219b43f5810f8876043a03dc00112fa1fc40a083d105d220cc27d4039800e0e841f5803900f613740908663111e1e1c3de804d0f45048640088150f7219d43c1810f83aa13ba03dc7f90ce21dfc3da81d509ba13bc3fb86630e0100e61f580070cf61f043c587fb12fa202401c807b1006198c2de87a480f7001c33d87c10f16202401c897d0ff60fac41a87a507620eac05e84290cf61f043c5803908220c4441a807b027204f408785a91062232a087c78b0f8219ec00082e700fe084408788370c2d01ee000897905d100e600085ff0bf216bc31b8168800f0e8425a8039000e057c3bd87b10fd613743f6804d0f3a09fc307404d82be0004185844109de08e4311862b0c4218a41ea85af106215bc1748475027a171c29085b90b9e0c641c48326800f001c01cc01b07d619e402681db0a1e195c25583eb0cf200e406b84dd0d960d640d18144809b006c287865709560fac10a867d07e600f6367867d06b2001416a882e8037048401e804d07d6006c000807b0cc604b439084ef0c5618842d7883105d20b9c4cd8139027a04c40ebc4e10e5904b633d87c10f161fec4be872f10121e94000830b087a04b42d482e91036225409c885d011504b642885bc80f7006c0968815000213bc31586210b5e20c417482e7133604e409e807b0263176c0f28211111e158a096c72f09d6200a00dc121007a000433c801a8243057c026403d8fe21384393401b85b2143c1f5865710e212ac01e86d1025a1a0400d8005086d00f625581210762075c01e813706b220b4359412189560fac28783a1063e0ebc01c8131010604841cb86cf0d66221441681e70c45028625384530936028426c41dd892a07720edc1db075d078e1d7832f063d076e0fe83aa828b051410a860083ab00040ea41d78a1e0e441f586fa83ab18ac31085af106205a200dc3eb0742143c1a688710cae0b3400d41c78592096a004c0010c6218f431b85930b5e176417389450416002413d41a387b220ba009c3d911de004a0c1c3490305067e11084490695012e104804b0426135c337848b0e1d001e00087f102820ba400385a882d30ba41738139021d04b643883eb0d02141410384a505a60d6409681451236004a0afc00100e905161ed896682430d6441783d9000a006e252801a821f07944cd85d682171c3c10d8714800f203c0bb87f080030a8c000881301be00044c6800681c70f9c1af893080cf227c05e886a800f019c00340698e62) (ReplayFast.packedGroup 6 0x2242bf41e5811215b20b1c08902c5078e044854e824702240914139811204e20eec089093505f6044817c820b022408241db8112146a0eac08909a9073e04484ce839b022424a41c9811210da0e2c08907ad06e60448378836f022411841b181120ad2041c089010506be23187d483471c5c35988f30e59031610b84bc8113031433e40678832019a03bc07701110106020808880bb01740444027804e02220d0c9390111067e44680888333230404441958d8202220c9c58d011106463278088831b193404441898f9602220c1c69b011106063d6808882ff1f0c044417b866a02220bcc41903fd05a646f808882cf220404441638aba02220afc8870111051620d8088827b1954044413988ee0222098c341011104be47b8088825b064c044412b83120222092c1910111048618d8088823f12a4044411d895e022208dc4ad011104560c68088821f114c044410d88aa0222085c4510111040e20c819881ff109404440fd88420222075c4a70111039e20c845881c7106418f40e187a2091a06dc73f0be5031627080c481af011c0c040a184de0282062c8f10ca1030e00e81ce815b02b403540af89a6128a01cc5070a1200e400c8115050d02a61c182230985029617c82ff048a0ad2051c3cb09e5028609d80c5113d026614888528113200c04484e10e55023617f82f9057a1682044c753011a026412e825b100a1fdc40188c70d4a028437582770112063c06b86cb02a2021c047870a8143026445480888133200c04682bf1159023e221808b0be902363b286cb016a1f4c00086a481172144207408588f6169a03fc83109f101ee05a875d0ed6066c015876307a2110c3b7407780aa11540d7406b878604ba034c2bf1155019e142810d0a0d018e1ca84d880c307340b5405d88a6107202cc5f9068d013610b80628097061c1da404188a6220a016c65b0ed61be414887348057009436d82770d21009613a82730d11001600087030fb20014016872300561f3c00380010fb20a4c012402b800200b4391850f0002001c38187d509060b644308293005613d201cc8e3050900ae31e85af005616ca016c4e1000d00160038001000a137c3e640058072001c00087d90e060a4c47880050f9e0096016802509e9001600087d90e060a4c16c83eb000a1f54284886109060a6c29b84f4805b000431e85af12da00ae14d84dd07f1001600080df0cce22d41f587bf042a090c002802d017600ac33c88710356095c03d402d81aa25d449a888d03f900160a98005005a20ba01cc007000203d2016c3d90c7d009e0c6841e804b1f6424387d0800f1f5c000c001000e0a8c0128751051e204a012c00105461b4c151800110260a8c00080070526009a000c00701be000413a8023004a1d34147898c804b0b24012401383d2017c041400f87e203f2000c007001e00040814009851e1ad2000c00f0da20024003800105262214358862b0c5216bc2f88013059221e447c8287120e00e435780410f1a1b1c17685ad0c82082436683e31226142425384c510de00b405785f28083002400382930d6200e406f83f500820024442862b059200e435780010d9a16b4224822101c216bc49f86270aa2188441285830d7e191435c80e70c6a012c364847b0f1206ec26183d5079a24ca025c1390442001c2ba85b70b6a130c278847b090225da020c2c9120e143c4388507094e065201cc2c911821374365401789c21aca009c04b0d65003e007804d0e9e19fc3c787c5002e094c00480130fe6050401c86f10342137c0a0889f09de18ac29988af000216bc176820d008224fc31485f10c3e164c2d682a3023a01640bf808d127a0f3c1fe83870ba61744292895105ad01662778621104a24ac3158533115e18a42f885230a7e17a42e780e280731a0406f88b50552061c467885b0f7e02f409584228027003c0268007002e196c004800101be00e437880130b5a04dc05283c7001211243b740138d02202c32e81dd00ee054c11e8397014a060c0094039809a1a04003800f002e196c06f88b506b20aa40c388cf02d624b43df80390386060c02f8235091e07a2026c007001e0024147804d0e8a001c147869303710136003828f001e002432d80170d2613bc315853300b21b64310882501be013409b882300510166425818710b624b405e898b076901360048007001e0a3c34984ef0c5614cc2d780170002037c02686d90b5a1d2c02c8743000e0a3c000869309de18ac2d782ed041a14cc020893f0c422144412873d113e030c3a340598a1e0fac32b8871042a12ac168873911ca054c014404d8002212c0c38572802f003c00489170012001c1478342801f0024000800f002e0b24163805911f2013402e86f10fe6149c4d4814102c623f202ec009059223ec04c8059009a0dd447c805d0282094c164812480bb0b643f5865f0c5e13bc04786270a3a25c43f785510a0e11ec3b8404d859226540a0804c80b30024003800110ea050402680590e221bc43fe8213088625ac2b340598282001c164800905261c2408f86d50886019a026c2c901fe0b1c12980091152059a00bc05d002d003e00781d1001a02cc02e8879129e002400382c70592094c1fa80df02ce21b417280db074202a2025c4e10011003e02683f5000e0b6406f800f002e094c164806b00960a4c1f580688097)) (q (ReplayFast.packedGroup 6 0x53c0fa413d8fa21f5400987030eba08f414688990d3a04f414184150e460a6c0dc8637031906e602c86e3035f13740cc413d80261c0c13a82a30fb616ac02c80050dc5030644c87d50fa210ec00987030d3a1b0c060813d0eb9063604c87d8827b136c26e84e10fb604f439140c1851a030209ec543057e07b40f140138fb21b0c11582270fae063423781af055e04f410c81b9059e004a162c36707bd0ad608a810f0a3d089e15a87228403053c0ae81db038a0bda0c6c7d70af21d043ec82010eba0a3c27a8637107a063411387d483e30a8c3ed418d858a1b8c0f884db0fb61374075818c858b15e43a087d904021d7414784f50c6e20f40cd827312fe13ba094c1e903c2024c09442018d86033c07a412982520802113c2c50fa107c63ec86c3058e089c3ae812303e2051c0ed42c7844e1d743ed86c3019e139c39142278af21d04147822709ea18dc41e87d1058e001c13e42c78faa0b16270872308761374447882909be09d437187cd0d3a045444b42278fae0ad43918227058a1f6c26e80eb09be209c3e642c58d86033c151875c856b13843eb427b82420f02128c1b909ad090e0a7815d010508d60c4869c845713743eb4227891a122c31f42018402020a10ac1dd09b107fe0ff86ad016e137c3f488bb112e02c432441ff84ee136c43287fe82fb03640be41ed825a096a0f2c24702ba053c15a41c3849208240dc82e704ae08aa0dec5b50625007600e8596832b00744104177803a211a0b5c01d0b99052e00e8540828b00742e34111829605f2084c2670665030e00681ed05ea0af40ea805f03be070c247834906d2030a067c1e500df0be417f82bd03b5012e05980b9016a003c30a804b0db61d8c3b4802b00f6110c2fa84e10e2e209426d84dd073a1db40c8830b04a601bc3ab40c38212044a02ec76909be1d7a025c0b5001e025405980b90c2a1da426e876900ba12d4006812b120a05ac0de84db09be13843b6875f0e2e067c49681ff044e012c009805f012e123c1a48369114101763b4876701861db426e805c8187136c3b4400f816a025400086ab001e11bc05a8001017202cc312800d0d1e030c35484dd024a05ac0da88b1051e13d4318859304f5003e05a8001017202cc312800d0d1e0a8c356800f04121aac14780cf044e08dc35386a90d46232c31e85af046a1a3416888a8819f000405a86ab0186000405a86a90d12261c0078209017202cc312800d0d1e0a3c06782ef026e00a41e388fe819f0004006868f051e16a441884f70cee13741e38125005205ac04e8149037a020a061c1170d51003e05a8001017202cc312800d05461ab40f081e9114a06f40e181110186003c00940958d16000437c4073812a1aca00ec7c109ba0072038c1eb03aa062c12d406d84ce05741114053830e22a449681d503ea014c0d5401d8f821eac3e287b5003a1ef416b843b0c3217c40388243058e0b6c185806f0f2d00763e083b90f6a01b43cb87ab061601c40a2807304a203ac00e407180e21f0200ec0cf04a6209c10a801c828b05143da80cf0f821eac1b7836d09b601b43e4879701d6110418584d10bdd05163da80cf0f821eac1b7836d084e042c3cb830b064e01cc2df882509b60b1c2f783990f9211bc1e380eb054a135c0e7850a80e71f143d583d104861e142f6407189be1eba037c12104fe0e9a036c10b0f820cfc19e833700e601c403684db09be1f2403781210289033e06787970f8a1eac0bb87c109ba0cfc036807300e20cdc19e84df00de0484270871f09b61f243d5827f058e05541d482c4819f1f043d5833f067a0cdc039807100da0b7426d84dd09be138416387c900de1c7c0aa875900021a6414480d3019e065416942dd8f561f1412185ed104a0f4419f833d066e01cc038806d102e158a0bbc3d1129a05dc2f642db8f8a11ec2c282d78f8a0dcc1b6847b087612ea163c33f067a0cdc039807100da136c26f82c70f910b56129821485a702dc2d242c784a601ba162c75900021a6215dc5950c250ad604181b7023e136206bc43901ad0ac609485e2855b0fd428b42ab87ea0eea111c40904450a9e2018222854b101c1114299880a088a14bc40b044505660ac822282bb057411141498292088a0a6c14d0445053e0a78222852b0f64111415b82b6088a144c3b3044509fe1d8822284f30edc1114271872e088a133c3930445098e1c8822284c31004111425787da088a129c3eb044509461c58222849f0f6c11142498a1e088a0a9c1530445091e28a822282ab144c11140d982aa088a00ec01d065603642d240fd824203f2121c3d1129908f643087d4846b0a3c1274227846a089c04140ef83fa062c077881c847308cc17b40678592019a066c0cd10d908c602783c4845f04ac08786ba80bb04ac02e4225824a0ce2111c96f11721a843f884db09ba13843fa8727024a1f3c00083390ec102ee00880190175062613b808e82c7152409e81b702c50156013818900aa0c7210cc0eb0a0d052e10c814b036d087e0d88286843305f417b82bb03f908460cc804f03a90836178826103e9082e17c81fb024e0274041408d8032070400689088113022404640a581120292009c0890025080e044873a832702240c941ff81121efa0fec08910890626044818883eb02242d041f1811216420f6c0890b1d07ae044858a83cf) (q (ReplayFast.packedGroup 6 0x7fc37941b190221f6c000876d048e1b4c0be88ba814b06c40ae80a483831aac00087d8837f041c37641b9885610ec0c9800c835f1c5c39180010d19044618581110af903f607e87628357000435b4019840200620cec2510031064e15a80188313070c00c412982520062002c1d100090236046801880df01bc00c4187847200620b4c169003100e60e88038805b07440164183920e00620c0c1d1049905be0e881ca8247048c00c4087810e00620b1c1d112b905860ed801882b3213400c405f80be00620a7c1c1003104c61198018825f07a400c412589160062090c237003104260068808819f048413d82c50211010e139808e801b10cc006880a803f010c4b4400d820e1bb413b890f09de1b343ea80010ece138439684dd024a00643108825019e007c156800d0735007e112801e824b041c37681890ff100363ea80010ece037c08386ed078e1b3400f80d9001a00a2083c6cd1012260405a86a70faa00043b38809020e0afc0eb4107901213840d7872c820b078400c40ff837e0062074c1df0031012e02586b6818704bc00c4075820a041a038c2170ad10106131810b03c9009608a810d0845003e35584db0d5a003c35380250d220afc12d8511004f01c412e40258d3a137426f869f001e1a9c26d86ad01d601043448027004a20a431586210b5e20c403a80570492004448f882705360734347881f0b920e3c00c407589fe19da008c24904a6142a007c4df0d3e136c35680110d2e003c12986ab0d3a0384351400f8d56003c34e84db0d5a0b2434782bf0d220a3c008869700ea1a8a007c4db0d5a143406184db0d5a137424b81990d12009c34e850902aa1aac34888290442189c2a880f3001e1a1a061c6ab0d3a035435140118186004443140c381861a8a06ac3d108f605c2061c4df0d3e04c413f869d09ba136c35680c3004e03a431280d50d560f4423d84f30c6e20f4277816f005503a626f869f09ba136c35680c30d1204840138225024a1a4401580ff044213bc24b86270aa203a425e413189ba136c35684df0d3e030c3448121004e04c43128225024a03fc348802b092e088435180e9057612f2074c47b0d55030e08a810d0846030a013c02701d21a9a013c4df0d3e137401381210d2e1104351402789b61ab426e80270d46110c3444149898607bc25d40ef84c603ba093c51102c503f600086a281f31a7c00087cc81e7120c25e40ef829a088a076c3d31291039e0e4850c81a7099c15340d186161e12066c23b0031030e0e6825a81771b3c27081830d6502561e4839880cf05240334091843a0582040c0070e5d01e614b8503054d015e12482d48033006407986f480a7091c17c805705ed006600c8053057e1c4c26d870e80a7224c029407184160bda030c1270105015e0a781b680a71c3c12d86b10172172c027c4dd024900f6092810b01f900de08681b88033006406f80950e050066491868a800f1bbc3d98921000e1bbc0308037009e00440d5880f035a014c4a980570e9a025c04880190e1e0a443d2880f017615943fd80e7048e00f43eb4019803203442b281e90992030a030c6ef000e07d43d9892c800f013c0034037809e00dc003c6a9000e1da201bc6ef00c200dc3d24061822a043412d82bd03aa07d446e40378ff6013c3eb86ef00c200dc38780710e9a01e4148880e80f302042fc807881030c2c21e847f082101e631b88cb101d00de08a803703aa096a01bc4b5022a01e443f825f04b60afc04088bd0c3a1f1c4828097013612cc07f83a50746033401b848f055a0da415340cd81f21b3a040c1150f2101de08a81ac80c31bbc404810f022a24b40ee81ac809f034c377804f0ed200cc4088089074203b445a8081019a045403b857b063a018430e40cd89d20222040c04f0ed200cc40880cd0102071a030c18100c103b6008886681a71bbc433804f0ed200cc4088231030e1f1c1e24089816221cc069885b1239013e0278089033a03ba027c04f030e219c26e8158809f08340d5804f03aa03b412c4159822a064c10881aa829b05640a68082837304ac07e419f91961b2203dc07b0d6d067611681fc81a302ec0c3885b01da03441da418389b6137436982bf0331035e135817311c222dc06b4071822a254a01dc0b50d5900862c086ad004200043ed40218f3216043b686d30fb620440f3803b10261ffc3a880210166233c02988a9030e01c43d482f105e606ac18584410122158419d81d3048e18dc061813d0e2504be123819c8223214420840bf817e1c0a033c1530105004e00987030fa2019c3eb822b0fb204443ae819f025e1f6c44c869d000a0624371412f89b61f5a088c7d7055e04443ec822b0fae019c3e880130e0604bc12082350dc504be07587d10e0608d4371810f025e0d9424984e103061c8a088c7d701ea0444033419f84e609d413486e30d3a0a8c39187db00ab21540cf80d300a906360ea82f682670aac099413d852213d2033c0670fad0306148843f08bd019e03380f4813b1884428889c80cf03043a0801300ce0acc41f82f9056202740fa824b03f6096a033c7d50fa2004c381875d00ce1b8c02c86370279019e3ae80c10e82019c0f8413d90be1f62033c2c900ce0662060c7d10faa030409e818d09b61f6c15f80f4831b004c381818d0dc605cc3ec8099005e18da0c6c2f705f2) (ReplayFast.packedGroup 6 0x1f2061c0fb050d02e607e80b781b2031c0a0402781d2009a03ec0ff050901e600a84db02b5005606180b5004201e405b8263016a0da423783c7026a1f9c37087df024a055c3af829309f618dc2fc807d02261b944cb801480fb02d403e812d017203e209ac4df02b502de06180b702b602d401084df0fbd02de05a815b016e10d4220844d01b204d436f40b782b602dc05a80c30042137c3cd40b7816a11bc1e3807f80260c2c2a540218166008200ac3690a9a119c0ad80b508de0f1c010814101660a6c03f85a9002a02dc3af415b82ae047e3eb8019023d055e018801505b212d402984e10345014e275872e802b091c02980150996053a029c2470186098c08584d902ae055200ac15b048e004c16c80c3078e12d400a816309b2033412280310346014c07e80f709b61bbc3fd87a50136022c4754163848e13340a740c386d2119c2a680c281cf137406c40c38032131407380c30026047c26e84db01b1047e35480010ed1039e103811f01ce1374029805682b7091c120814e81fb047407e80828047008c4d18690826b043c010814104c204d410a40c38486030a0abc03105b212d427381a282ab036406381b7023a05020a7c04105fd026e04d880e80c7042c03140858ec60c2c04285fd0a6222ca080c05f001102360a7808d02020a2a0a9c055108501ee03d82a502aa1d5203dc15300f5044e0ee84788013044c004415382a600220aac24f0011017e02f800882a3054400441018202002207dc0fb0011053627e82ac8043141401041478a1200820a0c507004104e62858020825b095c010412982aa008208dc11b0041049e165802082470b34010411d8586008207ec2c1004103d6167802081e30b4401040ef823a0082075c2b9004103a615f802081cf12ac01040dd894a008206cc0eb004103462808020819f0b2401040c78a220082062c449018902fe13a895e8177111c46a4071887e01c205cc27901dd02de13988ec811f073c0944089820e0ada011c0230111022e226808a800b00143ae40898e2e09bc3b44027804e096a002c7d7016e1f4400286e304e6023c3ec400581ea02dc151802109be022434e8275000902de13e87d70fb209d43e880b7001a18143a0828f111d02de00480bf00260a8c0108249028209d414780b905d213842d58723107a02da05cc28f0fa209d400982a3004209240a087730cca0a8414e829f0e4602dc31586210b5e14cc418899108ea179c48a892702ed02de26e84ef032625fa05ac249004102ce129802081630b6400487d1016a03f2057c13101d102ae1e882910f4a022c47540a5851e19da005c00b12a502760a380088063091c018409b85221d32045c7a5088a1fea03dc2a500f30a54004407782b204c445180e880eb07043b5406184b60974096806080cf019c00440698426058c3b340658ed201ec36d405780661da201cc0390db5015605c800880a302cc004404d85b200ae00c802a8077138436b403980021b8a010c0390ffe008437988110076110c4098487013a07fa01dc76d102600ec00c87db1022008437981ff0c421ab40d8880d08f6065c032881100421bcc014804181b2002201dc3c71026002440880210de607fc3108831008206c401d40419276203201cc7db000220e2018c17d0011006605a8008802f11fc0b9862b0c42160c428804d02ca031c4ad80af0309002600486c2802b091c05280528013002436780170d0e06ac13b8014802f00c435980090d9e005c35b82730d5e137c044401780621acc36784db09be1b4c03486c4802b02ec35740098d9e136c36788850c421b4400486c908f6065c3698039002e1adc000868700321ad403a86cf110a070c05b86c9002a1abc0b4890a802b000434386cf00121884368847b00821af413c843b0d66070c3138551044212f4261849706fa015400a850d01ce0534166805100f203c405580cf01b9015605883528033005c35b86cf110a188441886d100120a3c0cf40178da21b3c44286211062005c02b84f3078e00e402a807702aa02ec3578019005101de0aa815b0245015e36887bb0011015636886cf0012221402a8620802f00e436788850c421b44004878101fe005c02ac3d1038d005e15c81550486142400b883a80731b3c44286211062002436881c90da60ddc35b86d1001220c404c86b509060ae401c819702a9010621d8204802f095c0b0400980821adc000868703861b3400486af0d9e0a8c3698055002d01060e186cd00121abc087824103921b4c075851109b208640e2809b03650046087807680131b340e186cf001209cc13b826d0d6e1a1c3598139048a055c17e805680131b243678009110a18ac29986cd03860044045813702b6010434a868681171b4436788850c42022c12382fe81171b3c221808b01990046367888500121884366801100af136c36940118da20f440e1812701a21af2004c6b70d921b4436788850c42110c0458011001200040c1868680231b4436788850c421b3436484430116070c15186d301d60004343862b0b5e15ac124818909be1b14413805700220d8c18340118492004414482530536222c14c4183802e0a8c03a86d28163094c27386d280eb0b2414380b1030602dc42a80748393136c36741c790621eec27941c389ba1b3a0d8c8110362070c31088250fb6236c40941c38042)))) (q (q (ReplayFast.packedGroup 6 0x4fc1fb8149002f052c0de8410802b11ec21d801a8023031c0668010801b000c002804f001a170c3ec80f70e6203a412e80bd101e09dc22184ef0c561884412853301be066c15480e5011a04dc4118552802704c40c382ff01d603f40478093012e02bc2348076801b1bc400c86ab000600144078001009e007c15480c71016004c00a873104de003200ac0e91151003640786f10fb213bc31385510c5215bc31088250c5614cc098878f014213740958159035a00fc08680c9003a1e9a001c0170052013c001800d005600541368277000a01cc00c800e80570034014804f002e10fc00c86ab04ee13bc2fb834680530034012c001101e013c06a87d6801b00940068025000a009e06384e105b2009c0d140259012203c0028003009e000400b87d7018e0364058874d0156055403140178002013c00b86f1090e11b4371402389be138437286d701d222aa00bc0050006008400b84e100e500860748198802f005c00280030002013c37781bf0fae203c07087a5021a008437781bf0fae203c07087a500460434077811b004a0a140b7842301f500963eb880f013607da011c10d003e0344010c1a11241005e00286ef0006031c06c810f0482136405c809f05fd0056221848700b2184c00b80c48007137400c80050002013c00a8021033605cc217878b0cf61aa4407897d1012238410b85ff0bf216242c186370c26026405180710122130c3a6849906fe03ac142816b028a06d40bc853d03b2016c001816d04b61cba010c4eb0101007e008823f03ea03f404e82f8802b0014063802700a5004617b82ff02a203f2002c11f000a00640924005802a007c083811f00220004027876b090e00141e8802109f618dc2ec800509c21c5c1e884df102e1d7c3ab80f10405008601684e10e2e033c4548152803f013c08f80110002006400f81c10876086c14980bf0225007e08f80150ed60014042875709be13743af803702a5007621d830b0702025405d8327008a0c6401a85b9003a0522008c04b00d2170c02580150002013c0128869020e001400f846f00220084011401184d2048426e801104c9008e083812109de188441880a500321a3c097805f00f9007e434801f004306e4010401f90d200141e881070242007c13484dd09be152c008872506120c2c011817b0e39007e00f8868804b00040278869003200940078022804b10ec00283d10055007e4cc8004802b0054034801e803713bc2098620802b006c00f8015009a001c00a801f009a00e200ac01b003e0014000804f002a1bc43448007004a1b6414784dd09be03e4372844102ce1b7a012c0cf06a1005600f80050002013c4348015088613bc31088310086029400c89368043006408b401f80ca000200dc00100ca050c027800100ca046400a800510d2110c02184ef0036188441880a50685006e046805100aa036a00ac01900e9004e027843b01110026056810080030024000812900d500260048001025204740fa814e8013000409480270026245c009800102520054027800900260004094801f004204e4073801b001900860098009009e000400f801b0166032c26e80b6803f006c094811d01fa057400f84dd001a09c406c81b700f1007e07480b311e9006e0b98129005e184c03884970282121c0b9802f0c6e04f407580e9068500260098009000204a400ac02700750026009801b000204a40048147025204b40b0801e80130004075811d01fa0004094805f001a039c138819d002a002200dc04f08f6004c00d802104ee013c22180010252007c1048161025a13bc09c87790c4d0086009801b04ee013c22180df0bea013c23d800101fa057407581230051006e00d800102520064013868c803f010417d401b89c2004e00081290026009c0394013803e0004020812900261bbc00c86a9004a008400d402584d6013c407848702e6000409487a50116011c18580d70222105c0d485fd0412085c2b78809065a03641be807909da02cc3f2401f800204a400f80270e5d0086059812904fe01b407e8146803f0004094801b0166051c0008129023a05840a74001803e001400080190042003c00280210002045a010c0c30009007e3b4800504aa007c3b58021016a041c042875700ba03c403f808309ba0092010c00504aa007c06e876700ba02cc010807f00ce03c4041827100f503c6078890281bb1dac3b482550096007c25a80850eae13740868115033203d40c0407f831603fa010c0dd004100ae23d8554803f007c01586db009a1bba015c01f005600e63b48019130d007e00c801f00721a2200fc01f0032013c093811f00861aac034c0010009007e3b58019009e047c093869100d202d425a800509ba036400f87570216137c0af875e803f121c26e844302e6011c185841709be01fc2ff85fd06520f542c1856f0632007c19685b90ba60e22034c0690ece110c0b9802f0c2603cc26e801789de138400b41278032047c0258125800a0004089412390621772089c4e1001e06ba025c04b0009030e00086a880fb01f4061808280c7031c03180b8816303ac0a04079854a01e426b404f8ff6136c4c4872901621d8c074825b0ff6013c49440fb843e03ec041406f80de02740a88161031901ae02082f88013010402882a500d6002207fc0f504b503e61e888588187048c061407d824e) (ReplayFast.packedGroup 4 0x1da4018880903361aa43d2845b008e00442df81a5062e138c007401190a20122005c013101d001e043815d00c1000e00986ef101e013c3eb80d500020a8c3b481bf0006006404084ed0fca001c005832101c604ca005c1bf0fae203c1e8800700020a8c3b4800502621e9422b86bb020604142378170800b000426d800100661da44078011009e001411480c10e9a00340058072802b138c00040118212000426d8011002a0004018879e802b000426d805680230044009c4db000100463eb880f009e121c236400f82fe2482006c4e70001001600084e70101000e11789208003003c00080110026013c00680050006005c270844304ee13bc310847b032e21440d3862b0a66014402a89190e46181c074825d011a02f43a08635113e04ec00a4017802e004601280031012004400240138002001400680130006013c00881bf08f611b427084dd00e600843714013800a000c00680010dde004c3eb80c712fa11b2007c001001a0014027800f0036006400f892f0039007e4c28868803b11ec43484430aa9006e4348017800a009c084400f90d2001426e84e100e6003c0108022802b10ec13b84ef0c4220c423d84f301da189c2a880a9014621444ad81970c5614cc30f8593002a05d400d8017041e06ec25e819503e607e405382808037)) (q (ReplayFast.packedGroup 2 0x63c12d400b8fca00043d284e3007900263cf80008007000c003c0130fae00640098007000a250a003c013001a1cbc0058007002600041518769006225f446984f2800f004c006872f0102002c00280010546004c3b483c7002a003c00381911241001e020800704fe075400480d2801f013c00980010546) (q (ReplayFast.packedGroup 1 0xc0cd80010546001c0328013000a002c0378008801700140038001009e0534066800909ca1f94490800d00be04bc237833b0616002a006c1d503d6) (ReplayFast.packedGroup 0 0x4c3eb8013101e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2281241 : (runProg 6 (evenMask 217) (s2281241,get4 s2281241 0) p2281241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  intro h14 h44 h58 h59 h64 h74 h90 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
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
  have good : Claims4 f s2281241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4158,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1169 71),Z2463,Z3795⟩,⟨(R u71 Z332 71),(R (R Z1473 u25 25) u61 61),Z2767,(R Z3936 u126 126)⟩,⟨Z635,Z1659,Z3246,Z4007⟩,⟨Z926,Z2028,Z3512,(R Z4092 u114 114)⟩⟩,⟨⟨(R u1 Z36 1),Z1200,(R (R Z2644 u113 113) u123 123),Z3859⟩,⟨(R u71 Z370 71),Z1556,Z2813,Z3953⟩,⟨(R u7 Z722 7),Z1818,Z3318,Z4040⟩,⟨Z989,Z2170,Z3611,Z4109⟩⟩,⟨⟨Z155,Z1226,Z2661,Z3895⟩,⟨Z496,Z1588,(R Z2884 u64 64),(R Z3970 u14 14)⟩,⟨Z777,(R u37 Z1883 37),Z3384,(R Z4056 u106 106)⟩,⟨Z1054,(R u101 Z2304 101),Z3658,(R Z4126 u124 124)⟩⟩,⟨⟨Z288,(R (R Z1392 u92 92) u123 123),(R u37 Z2710 37),Z3919⟩,⟨Z551,Z1612,(R u59 (R u57 Z3003 57) 59),Z3989⟩,⟨Z810,(R u37 Z1913 37),Z3439,Z4072⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z2381 u106 106) u126 126),Z3739,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4162 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1182,Z2486,Z3823⟩,⟨(R u7 Z339 7),(R (R Z1497 u94 94) u125 125),Z2773,Z3940⟩,⟨(R Z651 u69 69),Z1712,(R (R Z3260 u123 123) u125 125),(R Z4011 u114 114)⟩,⟨Z947,Z2035,Z3534,Z4096⟩⟩,⟨⟨(R u1 Z45 1),Z1210,Z2648,Z3863⟩,⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z1560,Z2839,(R Z3957 u124 124)⟩,⟨(R u71 Z739 71),(R Z1842 u44 44),Z3324,(R Z4044 u114 114)⟩,⟨Z996,(R Z2218 u105 105),Z3615,Z4113⟩⟩,⟨⟨Z163,Z1230,Z2665,Z3900⟩,⟨Z503,Z1592,Z2896,(R (R Z3974 u14 14) u114 114)⟩,⟨Z788,(R u101 Z1891 101),Z3390,Z4060⟩,⟨Z1067,Z2330,Z3666,Z4130⟩⟩,⟨⟨(R u7 Z304 7),Z1401,(R u101 Z2736 101),Z3923⟩,⟨(R Z571 u44 44),(R Z1629 u64 64),(R u59 (R u57 Z3013 57) 59),(R Z3993 u114 114)⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z3470,(R Z4076 u124 124)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2411,Z3754,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1191,(R (R Z2562 u49 49) u58 58),Z3827⟩,⟨(R u71 Z361 71),Z1509,(R (R Z2801 u114 114) u126 126),Z3945⟩,⟨(R u74 Z696 74),Z1732,Z3299,(R Z4015 u126 126)⟩,⟨Z958,Z2054,Z3579,(R Z4100 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1217,Z2652,Z3873⟩,⟨(R u90 (R u74 Z469 74) 90),Z1579,Z2855,(R Z3961 u14 14)⟩,⟨(R u71 Z748 71),Z1859,Z3337,(R Z4048 u126 126)⟩,⟨(R Z1021 u92 92),Z2254,Z3620,Z4118⟩⟩,⟨⟨Z185,Z1234,Z2679,Z3906⟩,⟨Z525,Z1598,Z2906,(R (R Z3978 u14 14) u126 126)⟩,⟨Z798,(R u101 Z1898 101),Z3408,Z4064⟩,⟨Z1076,Z2341,Z3690,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨(R u7 Z315 7),Z1411,Z2754,(R Z3927 u114 114)⟩,⟨(R Z597 u92 92),Z1641,Z3178,(R Z3997 u126 126)⟩,⟨Z876,(R u37 (R u7 Z1973 7) 37),Z3488,Z4084⟩,⟨(R u7 Z1143 7),Z2424,Z3762,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,Z2594,Z3831⟩,⟨(R u71 Z366 71),(R (R Z1526 u14 14) u26 26),Z2807,Z3949⟩,⟨(R u7 Z710 7),Z1791,(R (R Z3312 u124 124) u126 126),Z4036⟩,⟨Z969,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3604,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1222,Z2657,Z3877⟩,⟨(R u90 (R u74 Z483 74) 90),Z1583,Z2875,(R Z3966 u14 14)⟩,⟨Z764,(R u37 Z1875 37),Z3372,Z4052⟩,⟨Z1041,(R (R Z2273 u106 106) u124 124),Z3645,Z4122⟩⟩,⟨⟨Z191,(R (R Z1388 u89 89) u92 92),(R (R Z2694 u114 114) u124 124),Z3910⟩,⟨Z540,Z1606,Z2910,Z3983⟩,⟨Z802,(R u37 Z1907 37),Z3433,Z4068⟩,⟨Z1099,Z2359,Z3710,(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨(R u71 Z321 71),Z1447,Z2762,Z3932⟩,⟨(R (R Z623 u5 5) u14 14),(R (R Z1655 u92 92) u94 94),(R (R Z3183 u58 58) u61 61),Z4002⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3506,Z4088⟩,⟨(R u7 Z1149 7),(R (R Z2456 u44 44) u64 64),Z3778,(R Z4154 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1171 71),Z2483,Z3799⟩,⟨(R u71 (R Z333 u69 69) 71),Z1487,Z2768,Z3937⟩,⟨Z641,(R u37 (R u1 Z1666 1) 37),Z3247,(R Z4008 u106 106)⟩,⟨Z942,Z2031,Z3515,Z4093⟩⟩,⟨⟨(R u1 Z38 1),Z1201,(R Z2645 u123 123),Z3860⟩,⟨Z386,Z1557,Z2832,(R Z3954 u114 114)⟩,⟨(R u7 Z723 7),Z1830,Z3319,(R Z4041 u106 106)⟩,⟨Z992,Z2205,Z3612,Z4110⟩⟩,⟨⟨Z158,Z1227,Z2662,Z3896⟩,⟨Z497,Z1589,(R Z2885 u64 64),(R (R Z3971 u14 14) u106 106)⟩,⟨(R Z780 u14 14),(R u37 Z1885 37),Z3385,Z4057⟩,⟨Z1056,(R u101 Z2317 101),Z3661,(R Z4127 u124 124)⟩⟩,⟨⟨Z290,(R (R Z1393 u89 89) u123 123),(R u37 Z2716 37),Z3920⟩,⟨(R Z567 u10 10),Z1614,(R u59 (R u57 Z3010 57) 59),(R Z3990 u106 106)⟩,⟨Z811,(R u101 Z1933 101),Z3443,(R Z4073 u114 114)⟩,⟨(R Z1125 u82 82),Z2382,Z3746,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4163 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1184,Z2487,Z3824⟩,⟨(R u7 Z340 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2783,Z3941⟩,⟨(R u74 Z679 74),Z1726,(R Z3262 u123 123),Z4012⟩,⟨Z948,Z2051,Z3572,(R Z4097 u124 124)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1212,Z2649,Z3864⟩,⟨(R u74 (R u65 Z415 65) 74),Z1562,Z2841,(R Z3958 u126 126)⟩,⟨(R u71 Z742 71),(R Z1843 u44 44),Z3327,Z4045⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z2219 u105 105) u123 123),Z3616,(R Z4114 u106 106)⟩⟩,⟨⟨Z164,Z1231,Z2666,Z3901⟩,⟨Z519,Z1594,Z2898,(R Z3975 u14 14)⟩,⟨Z790,(R u101 Z1892 101),Z3401,Z4061⟩,⟨(R Z1072 u69 69),Z2332,Z3668,Z4131⟩⟩,⟨⟨(R u7 Z305 7),Z1402,(R u101 Z2742 101),Z3924⟩,⟨(R (R Z572 u10 10) u44 44),(R Z1630 u64 64),(R u59 (R u57 Z3014 57) 59),Z3994⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1957,Z3471,(R Z4077 u126 126)⟩,⟨Z1129,Z2414,Z3756,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4167 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1193,(R (R Z2563 u49 49) u58 58),Z3828⟩,⟨(R u71 Z362 71),Z1515,(R (R Z2804 u114 114) u126 126),Z3946⟩,⟨(R Z702 u94 94),Z1734,Z3300,Z4016⟩,⟨Z961,Z2055,Z3589,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1219,Z2654,Z3874⟩,⟨(R u90 (R u74 Z472 74) 90),Z1580,Z2856,(R Z3963 u14 14)⟩,⟨(R u71 Z749 71),Z1866,Z3339,Z4049⟩,⟨(R (R Z1022 u82 82) u92 92),Z2256,Z3632,Z4119⟩⟩,⟨⟨Z186,Z1341,Z2680,Z3907⟩,⟨Z529,Z1600,Z2907,(R Z3979 u14 14)⟩,⟨Z799,(R u101 (R Z1904 u69 69) 101),Z3424,Z4065⟩,⟨Z1083,Z2343,Z3691,(R Z4135 u106 106)⟩⟩,⟨⟨(R u7 Z316 7),Z1412,Z2755,(R Z3928 u114 114)⟩,⟨Z599,Z1642,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3998⟩,⟨Z877,(R u37 (R u7 Z1974 7) 37),Z3495,(R Z4085 u106 106)⟩,⟨(R u7 Z1145 7),Z2427,Z3763,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1197,(R (R Z2641 u113 113) u123 123),Z3832⟩,⟨(R u71 Z367 71),Z1553,Z2808,Z3950⟩,⟨(R u7 Z713 7),Z1799,(R (R Z3313 u124 124) u126 126),Z4037⟩,⟨Z970,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3608,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1223,Z2658,Z3878⟩,⟨(R (R u74 Z488 74) u106 106),Z1584,(R Z2880 u64 64),(R Z3967 u14 14)⟩,⟨Z765,(R u37 Z1876 37),Z3373,Z4053⟩,⟨(R Z1044 u5 5),(R (R Z2275 u106 106) u124 124),Z3651,Z4123⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2699 u114 114) u124 124),Z3911⟩,⟨Z541,Z1607,(R u59 (R u57 Z3000 57) 59),Z3984⟩,⟨Z803,(R u37 Z1908 37),Z3434,Z4069⟩,⟨Z1100,Z2370,Z3712,(R Z4139 u106 106)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1469 u25 25) u61 61),Z2764,(R Z3933 u124 124)⟩,⟨Z628,(R Z1656 u94 94),(R (R Z3184 u58 58) u64 64),Z4003⟩,⟨Z918,(R u101 (R u71 Z2000 71) 101),Z3508,Z4089⟩,⟨(R u71 Z1161 71),(R (R Z2458 u44 44) u64 64),Z3780,(R (R Z4155 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4160 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1172 71),Z2484,Z3803⟩,⟨Z334,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2770,Z3938⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),(R (R Z3258 u123 123) u125 125),Z4009⟩,⟨Z943,Z2033,Z3522,Z4094⟩⟩,⟨⟨(R u1 Z39 1),Z1202,(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨Z387,Z1558,Z2834,Z3955⟩,⟨(R u7 Z725 7),Z1834,Z3321,Z4042⟩,⟨Z994,Z2214,Z3613,(R Z4111 u124 124)⟩⟩,⟨⟨Z159,Z1228,Z2663,(R Z3897 u14 14)⟩,⟨Z499,Z1590,Z2887,(R Z3972 u14 14)⟩,⟨(R Z782 u14 14),(R u37 (R Z1888 u5 5) 37),Z3386,Z4058⟩,⟨Z1058,(R (R Z2325 u105 105) u125 125),Z3663,(R Z4128 u126 126)⟩⟩,⟨⟨Z292,Z1399,(R (R Z2722 u49 49) u61 61),(R Z3921 u106 106)⟩,⟨(R (R Z569 u10 10) u44 44),Z1620,(R u59 (R u57 Z3011 57) 59),Z3991⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),Z3449,Z4074⟩,⟨(R Z1126 u94 94),Z2407,Z3750,(R Z4144 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4164,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1187,Z2553,Z3825⟩,⟨(R u7 Z343 7),Z1502,Z2795,Z3943⟩,⟨(R u74 Z683 74),Z1727,(R (R Z3263 u123 123) u125 125),Z4013⟩,⟨Z952,Z2052,Z3574,(R Z4098 u124 124)⟩⟩,⟨⟨Z88,Z1213,Z2650,Z3866⟩,⟨(R u74 (R u65 Z418 65) 74),Z1563,Z2843,Z3959⟩,⟨(R u71 Z745 71),(R Z1844 u44 44),Z3328,Z4046⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z2220 u105 105) u123 123),Z3618,(R Z4115 u106 106)⟩⟩,⟨⟨Z179,Z1232,Z2667,Z3902⟩,⟨Z522,Z1595,Z2901,(R Z3976 u14 14)⟩,⟨Z791,(R u101 Z1895 101),Z3403,(R Z4062 u124 124)⟩,⟨(R Z1073 u69 69),Z2335,Z3670,(R Z4132 u106 106)⟩⟩,⟨⟨(R u7 Z306 7),Z1403,(R (R Z2748 u113 113) u125 125),Z3925⟩,⟨(R u74 Z574 74),(R Z1631 u64 64),(R u59 (R u57 Z3015 57) 59),Z3995⟩,⟨Z865,(R u37 (R u7 Z1962 7) 37),Z3475,Z4078⟩,⟨(R u7 Z1137 7),Z2418,Z3759,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R (R Z2565 u49 49) u58 58),Z3829⟩,⟨(R u71 Z363 71),(R (R Z1521 u14 14) u26 26),(R (R Z2805 u114 114) u126 126),Z3947⟩,⟨Z705,Z1735,Z3310,Z4034⟩,⟨Z966,Z2056,Z3598,Z4102⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1220,Z2655,Z3875⟩,⟨(R u90 (R u74 Z478 74) 90),Z1581,Z2859,(R Z3964 u14 14)⟩,⟨(R u71 Z751 71),Z1868,Z3351,Z4050⟩,⟨Z1023,Z2258,Z3633,(R Z4120 u114 114)⟩⟩,⟨⟨Z187,(R Z1362 u25 25),Z2683,Z3908⟩,⟨Z535,Z1603,Z2908,Z3980⟩,⟨Z800,Z1905,Z3427,Z4066⟩,⟨Z1089,Z2346,Z3696,(R Z4136 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1413,Z2758,Z3929⟩,⟨Z618,(R (R Z1653 u92 92) u94 94),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4000⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),Z3501,(R Z4086 u106 106)⟩,⟨(R u7 Z1146 7),Z2435,Z3775,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1198,(R (R Z2642 u113 113) u123 123),Z3854⟩,⟨(R u71 Z368 71),Z1554,Z2810,(R Z3951 u106 106)⟩,⟨(R u7 Z716 7),Z1813,(R (R Z3316 u124 124) u126 126),Z4038⟩,⟨Z976,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3609,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1224,Z2659,Z3879⟩,⟨Z493,Z1585,(R Z2881 u64 64),(R Z3968 u14 14)⟩,⟨Z775,(R u37 Z1879 37),Z3380,Z4054⟩,⟨Z1050,Z2276,Z3652,Z4124⟩⟩,⟨⟨Z285,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2700,Z3912⟩,⟨Z545,Z1608,(R u59 (R u57 Z3001 57) 59),Z3986⟩,⟨Z804,(R u37 Z1909 37),Z3436,(R Z4070 u106 106)⟩,⟨Z1101,(R (R Z2378 u106 106) u126 126),Z3713,Z4140⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1470 u25 25) u61 61),Z2765,(R Z3934 u124 124)⟩,⟨Z629,(R Z1657 u92 92),Z3211,Z4004⟩,⟨Z919,Z2011,Z3509,Z4090⟩,⟨(R u71 Z1163 71),(R (R Z2460 u44 44) u64 64),Z3782,(R (R Z4156 u114 114) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u71 Z1175 71),Z2485,Z3806⟩,⟨(R u7 Z335 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2771,(R Z3939 u14 14)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z3259 u123 123) u125 125),Z4010⟩,⟨Z945,Z2034,Z3528,Z4095⟩⟩,⟨⟨(R u1 Z41 1),Z1209,Z2647,Z3862⟩,⟨(R u1 Z398 1),Z1559,Z2837,Z3956⟩,⟨(R u71 Z736 71),(R Z1839 u44 44),Z3322,Z4043⟩,⟨Z995,(R (R Z2217 u105 105) u123 123),Z3614,(R Z4112 u126 126)⟩⟩,⟨⟨Z161,Z1229,Z2664,(R Z3898 u14 14)⟩,⟨Z500,Z1591,Z2894,(R Z3973 u14 14)⟩,⟨Z787,(R u101 Z1889 101),Z3388,(R Z4059 u114 114)⟩,⟨Z1060,Z2329,Z3665,(R Z4129 u126 126)⟩⟩,⟨⟨Z293,Z1400,(R u101 Z2729 101),(R Z3922 u106 106)⟩,⟨(R (R Z570 u10 10) u44 44),(R Z1628 u64 64),(R u59 (R u57 Z3012 57) 59),Z3992⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1936 101),Z3469,Z4075⟩,⟨(R (R Z1127 u82 82) u94 94),Z2408,Z3752,(R Z4145 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4165 u124 124) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1189,Z2560,Z3826⟩,⟨(R u7 Z344 7),Z1504,(R (R Z2800 u114 114) u126 126),Z3944⟩,⟨(R u74 Z689 74),Z1729,Z3298,(R Z4014 u124 124)⟩,⟨Z954,Z2053,Z3578,(R Z4099 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1215,Z2651,Z3868⟩,⟨(R u65 Z424 65),Z1578,Z2850,(R Z3960 u14 14)⟩,⟨(R u71 Z746 71),Z1852,Z3331,(R Z4047 u124 124)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z2222 u105 105) u123 123),Z3619,Z4116⟩⟩,⟨⟨Z184,Z1233,Z2670,Z3905⟩,⟨Z523,Z1597,Z2903,(R (R Z3977 u14 14) u124 124)⟩,⟨Z794,(R u101 Z1896 101),Z3405,(R Z4063 u126 126)⟩,⟨(R Z1075 u69 69),Z2340,Z3689,(R Z4133 u106 106)⟩⟩,⟨⟨(R u7 Z311 7),Z1404,Z2753,Z3926⟩,⟨Z577,(R Z1632 u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z3996 u124 124)⟩,⟨Z868,(R u37 (R u7 Z1971 7) 37),Z3477,Z4083⟩,⟨(R u7 Z1139 7),Z2420,Z3760,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,(R Z2567 u58 58),Z3830⟩,⟨(R u71 Z365 71),(R (R Z1525 u14 14) u26 26),Z2806,Z3948⟩,⟨(R u7 Z707 7),Z1765,(R (R Z3311 u124 124) u126 126),Z4035⟩,⟨Z968,Z2057,Z3602,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1221,Z2656,Z3876⟩,⟨(R u90 (R u74 Z480 74) 90),Z1582,Z2872,(R Z3965 u14 14)⟩,⟨Z758,(R u37 Z1873 37),Z3353,Z4051⟩,⟨Z1032,Z2267,Z3635,(R Z4121 u114 114)⟩⟩,⟨⟨Z189,Z1384,Z2692,Z3909⟩,⟨Z538,Z1604,Z2909,Z3982⟩,⟨Z801,(R u37 Z1906 37),Z3432,Z4067⟩,⟨Z1098,(R Z2353 u14 14),Z3708,(R (R Z4137 u106 106) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),Z1414,Z2760,Z3930⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1654 u92 92) u94 94),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4001⟩,⟨(R Z889 u26 26),(R u101 (R u71 Z1997 71) 101),Z3505,Z4087⟩,⟨(R u7 Z1148 7),Z2450,Z3776,(R Z4153 u114 114)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1199,(R Z2643 u113 113),Z3858⟩,⟨(R u71 Z369 71),Z1555,Z2811,Z3952⟩,⟨(R u7 Z719 7),Z1814,Z3317,Z4039⟩,⟨Z982,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3610,(R Z4108 u114 114)⟩⟩,⟨⟨Z141,Z1225,Z2660,Z3881⟩,⟨Z494,Z1586,(R Z2883 u64 64),(R Z3969 u14 14)⟩,⟨Z776,(R u37 Z1880 37),Z3382,Z4055⟩,⟨Z1051,(R (R Z2299 u41 41) u61 61),Z3653,Z4125⟩⟩,⟨⟨Z287,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2703 37),Z3913⟩,⟨Z546,Z1609,(R u59 (R u57 Z3002 57) 59),Z3987⟩,⟨Z807,(R u37 Z1910 37),Z3437,Z4071⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z2380 u106 106) u126 126),Z3715,(R Z4141 u114 114)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1472 u25 25) u61 61),Z2766,(R Z3935 u126 126)⟩,⟨Z631,(R (R Z1658 u92 92) u94 94),Z3231,Z4006⟩,⟨Z922,Z2025,Z3510,(R Z4091 u114 114)⟩,⟨(R u71 Z1167 71),(R (R Z2461 u44 44) u64 64),Z3783,(R Z4157 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2281241 ok2281241)
