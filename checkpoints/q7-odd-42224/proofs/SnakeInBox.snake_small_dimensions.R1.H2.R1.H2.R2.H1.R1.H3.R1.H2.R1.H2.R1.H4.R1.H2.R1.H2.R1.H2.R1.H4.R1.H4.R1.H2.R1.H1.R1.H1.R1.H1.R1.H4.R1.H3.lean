import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2267088 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94569275629730) (lf 98531217821735768159698950) (lf 132507124760752)) (node (node (lf 9887797121271134814221) (lf 14362001460) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 130304812884139) (lf 132506252353737) (lf 3482023)) (node (node (lf 47832447049751) (lf 13422461000) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 51132995575837) (lf 3309887)) (node (lf 6375596055) (lf 35738356244511) (lf 57731273498665) (lf 3309935))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 936859236700815496) (lf 7986798679)) (node (node (lf 1433759) (lf 123157516910646) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 12544200349672429731908) (lf 3293455)) (node (node (lf 10330573011789929414664) (lf 1015887) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12282290327) (lf 140202833862815) (lf 3424585)) (node (lf 53328528793625) (lf 140200686117039) (lf 1941613) (lf 3473789))) (node (node (node (lf 188423) (lf 109962437656616) (lf 188423) (lf 188423)) (lf 11342766245) (lf 7315497029) (lf 8389369917)) (node (node (lf 14027202705) (lf 12483264570) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 122060220711062) (lf 3309861)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 123709958095008) (lf 3490133)) (node (lf 106113677893785) (lf 4362592289) (lf 132507057873069) (lf 12483354682))) (node (node (node (lf 79791760533807327459983364) (lf 117659287601196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 778319) (lf 8523620417)) (node (node (lf 46732801155093) (lf 688195) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 14967087323) (lf 3375413)) (node (lf 121508719730843) (lf 35738221977629) (lf 13134568224772871192612) (lf 3391845)) (node (lf 11476983971) (lf 1613893) (lf 140203773485287) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 8486466157489704943750) (lf 974931)) (node (node (lf 112711552868493) (lf 16107044916) (lf 112711552868493) (lf 112711552868493)) (lf 130303739076749) (lf 8265082710607389065360) (lf 3178761)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 1387137825643986964) (lf 123709890863261) (lf 3440961)) (node (lf 10805829783) (lf 34638576148527) (lf 62129454227497) (lf 3539313))) (node (node (node (lf 10000343173) (lf 10469802012) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 876635) (lf 8389615723)) (node (node (lf 1140957193) (lf 12214829110) (lf 1140957193) (lf 1140957193)) (lf 12819243183) (lf 12544200349672429617172) (lf 3408153)) (node (node (lf 10805780631) (lf 14362001492) (lf 10805780631) (lf 10805780631)) (lf 1499305) (lf 140202699579551) (lf 3195211)) (node (lf 35736342732817) (lf 140200551866551) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 1237127) (lf 117659019165736) (lf 1237127) (lf 1237127)) (lf 11879653513) (lf 14832771277) (lf 69827243663455)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 53332287348809) (lf 3424553)) (node (node (lf 120409073885339) (lf 15033401440) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 6913040483) (lf 3473751)) (node (lf 123708011454621) (lf 12953575601) (lf 130307833036972) (lf 13422362631))) (node (node (node (lf 110510650499205) (lf 131952938975276) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064422562) (lf 1827023) (lf 7584096321)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 132503030833297) (lf 1810525) (lf 3506485)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 55528894275619) (lf 55531042086981) (lf 8855513644349823500462) (lf 1106044)))) (node (node (node (node (lf 1597587) (lf 10201563160) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 99135754527527676485877828) (lf 1007667)) (node (node (lf 253969) (lf 105565330604086) (lf 253969) (lf 253969)) (lf 8707709974640019669132) (lf 5704933395) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 688207) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 69825498701911) (lf 3195205)) (node (lf 12819095707) (lf 69823216672799) (lf 7449976939) (lf 3252619))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 57727649128487) (lf 1925325) (lf 8523833435)) (node (node (lf 3288604689) (lf 109963645616186) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 103367511405016791359471638) (lf 3195163)) (node (node (lf 10805780617) (lf 16107044948) (lf 10805780617) (lf 10805780617)) (lf 1384601) (lf 1843297) (lf 3342667)) (node (lf 87046201075363972919820304) (lf 140200551833759) (lf 68727060930605) (lf 11274616839))) (node (node (node (lf 22541129293829) (lf 131952670539816) (lf 22541129293829) (lf 22541129293829)) (lf 32438613270563) (lf 15906480325) (lf 17114710206)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 53332287332377) (lf 3195179)) (node (node (lf 1286173) (lf 1015908) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 6913024035) (lf 3277149)) (node (lf 7084274890716363292816) (lf 12953460897) (lf 110621361578709332567638062) (lf 1106004))) (node (node (node (lf 110512261177481) (lf 12482723892) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238057828838834188) (lf 101553310987325458780586000) (lf 3227907)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 51133398294557) (lf 3473719)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 131407143297191) (lf 3506535)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 1974385) (lf 92369177608216)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (lf 127004935774371) (lf 99135754527527676485861384) (lf 13651140118577370775602)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 51132995625029) (lf 3162383)) (node (node (lf 48930482233367) (lf 819279) (lf 48930482233367) (lf 48930482233367)) (lf 11437512780695877238806) (lf 140202833862875) (lf 3227975)) (node (lf 14966841503) (lf 106115691405487) (lf 16040960235) (lf 3375485))) (node (node (node (lf 13221798021) (lf 102265856147496) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 8389615725)) (node (node (lf 11879456905) (lf 123157785346106) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 14899929286) (lf 3440925)) (node (node (lf 32437539397651) (lf 14362116182) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 53332555735073) (lf 3375445)) (node (lf 106113677910169) (lf 35738356260913) (lf 59930162339885) (lf 425991))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 102816082665643) (lf 15906480269) (lf 8523849825)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 6376104027) (lf 3457325)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 33539064438813) (lf 59930430971973) (lf 3490145)) (node (lf 3422855203) (lf 680003) (lf 132507192090799) (lf 15033491552))) (node (node (node (lf 24740957921293) (lf 13422362676) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292621) (lf 114912724066449) (lf 3326211)) (node (node (lf 47830836387863) (lf 1597564) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 53332555767837) (lf 3391803)) (node (lf 6375612447) (lf 105565801250972) (lf 130857387475110) (lf 3309933)) (node (lf 55528894275589) (lf 1630279) (lf 132507191877809) (lf 102264782405656))))) (node (node (node (node (node (lf 1106053) (lf 10201194520) (lf 1106053) (lf 1106053)) (lf 92370051022980) (lf 127008023060679) (lf 132506990543024)) (node (node (lf 95117487743109) (lf 15033172020) (lf 95117487743109) (lf 95117487743109)) (lf 130303739125901) (lf 123709085524113) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 68725718556701) (lf 3350935)) (node (lf 6375858207) (lf 35738356211759) (lf 62129454243881) (lf 3441009))) (node (node (node (lf 2483200005) (lf 10469670940) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 110514207752328) (lf 7986798647)) (node (node (lf 1695903) (lf 12214632502) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 12544200349672429731860) (lf 3326223)) (node (node (lf 10330573015638421454856) (lf 1695868) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 104465886920854) (lf 140202699612375) (lf 3457353)) (node (lf 18143888220177) (lf 140200686117023) (lf 62129722712165) (lf 3539325))) (node (node (node (lf 319495) (lf 11274936360) (lf 319495) (lf 319495)) (lf 11879653543) (lf 5167947789) (lf 14020088513050138345532)) (node (node (lf 7674638256168252833928) (lf 139650460008506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 53332287348821) (lf 3309863)) (node (node (lf 10404369013426501148690) (lf 15033204832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466222637210) (lf 1013431976714698912) (lf 3539285)) (node (lf 123705863938201) (lf 4362477601) (lf 132507057627309) (lf 12885426183))) (node (node (node (lf 79791760605864921497911300) (lf 123156845821996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167055019) (lf 909391) (lf 8389533793)) (node (node (lf 46732801187861) (lf 1597524) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 14832853147) (lf 3391797)) (node (lf 121506840682645) (lf 68723839311925) (lf 13134568226422339960868) (lf 3424613)) (node (lf 93469629776035) (lf 46734412161093) (lf 140203773485231) (lf 16107044871)))) (node (node (node (node (lf 1204359) (lf 10201366552) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 1646665) (lf 974899)) (node (node (lf 95118293049477) (lf 1015860) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 8855378520966094717072) (lf 3211529)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 11363464594523139899412) (lf 123160135155916) (lf 3522881)) (node (lf 12819112095) (lf 34638576148511) (lf 57731139051561) (lf 3359091))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 12175328519692063703106) (lf 8389615707)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 1761367) (lf 3473689)) (node (node (lf 10268893321) (lf 15033172052) (lf 10268893321) (lf 10268893321)) (lf 1499289) (lf 8265145767599913156766) (lf 3244363)) (node (lf 35736342700049) (lf 140200551866543) (lf 68727060930661) (lf 3539327))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 792726454291169416) (lf 15906513101) (lf 115457101795695841518534718)) (node (node (lf 10403094675) (lf 12885549120) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 53332287348761) (lf 3457321)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 7181475939) (lf 3490135)) (node (lf 106113677861009) (lf 12953575585) (lf 131957301805228) (lf 13422878792))) (node (node (node (lf 110511187370117) (lf 11543740460) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 1958095) (lf 3162371)) (node (node (lf 85772108734610) (lf 15033983072) (lf 85772108734610) (lf 85772108734610)) (lf 132504104607913) (lf 53332555817045) (lf 3522869)) (node (lf 8117414157133615939732) (lf 68723570810925) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 29140078370853) (lf 55530505150469) (lf 9372026984762365821102) (lf 17046683655)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 99135164195684672269221896) (lf 811091)) (node (node (lf 385041) (lf 12214362166) (lf 385041) (lf 385041)) (lf 8707709976289488437388) (lf 5839151123) (lf 3195149)) (node (node (lf 1253401) (lf 1695828) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 52232909938719) (lf 3227973)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 7315742763) (lf 3449251))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (lf 57727112241161) (lf 1794255) (lf 8523833403)) (node (node (lf 10805715085) (lf 13893058618) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 103367511432038939215052822) (lf 3244315)) (node (node (lf 720660063086346376) (lf 1015892) (lf 720660063086346376) (lf 720660063086346376)) (lf 105565331456152) (lf 53332690051153) (lf 3178833)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 62129722466349) (lf 11275395112))) (node (node (node (lf 22541666164741) (lf 11275305000) (lf 22541666164741) (lf 22541666164741)) (lf 10994520702001000833058) (lf 13758931085) (lf 17114579134)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 48933972287513) (lf 3244331)) (node (node (lf 51129505521677) (lf 17046683748) (lf 51129505521677) (lf 51129505521677)) (lf 33539064504365) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 110621361574202983892762670) (lf 14362001415))) (node (node (node (lf 6198790635083801870468) (lf 12885426228) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421238059478307602444) (lf 101553901350691461298487312) (lf 3252619)) (node (node (lf 30238247673875) (lf 16107044931) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497287824) (lf 68725718605853) (lf 3506487)) (node (lf 1302559) (lf 106115557187741) (lf 15973802182) (lf 3539303)) (node (lf 55528894308389) (lf 112713432342661) (lf 7584194609) (lf 94568200896536)))) (node (node (node (node (lf 1409359877) (lf 102265050841116) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 114912455614601) (lf 8523800679)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 46734814781461) (lf 3211535)) (node (node (lf 48930482233365) (lf 15435874383) (lf 48930482233365) (lf 48930482233365)) (lf 11437512784544503480342) (lf 123710025195679) (lf 3342663)) (node (lf 1318945) (lf 106115691405471) (lf 15906726059) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 105564391079976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940888539839889416) (lf 1679437) (lf 8389615709)) (node (node (lf 14026940553) (lf 12483067962) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 14899929238) (lf 3490077)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 94905178115550791936065562) (lf 106389051217826615441096736) (lf 3391829)) (node (lf 123705863954585) (lf 35738356260897) (lf 68726792233005) (lf 1105972))) (node (node (node (lf 40134926016521) (lf 105564659515436) (lf 40134926016521) (lf 40134926016521)) (lf 129204361732267) (lf 8707854109071898083468) (lf 8523849793)) (node (node (lf 46731190542357) (lf 12885917760) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 6376087579) (lf 3178801)) (node (node (lf 103914654638235) (lf 16107143280) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860077) (lf 13134568226422340206660) (lf 3514795)) (node (lf 6644129827) (lf 811075) (lf 140203907735783) (lf 819207))) (node (node (node (lf 24740957888517) (lf 647220) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577771) (lf 132506252353741) (lf 3350935)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 68725987057741) (lf 3440955)) (node (lf 2080595991) (lf 1564735) (lf 130857387475110) (lf 3162479)) (node (lf 88253503491431971867082756) (lf 56630687899719) (lf 132507124990160) (lf 105563317338136))))) (node (node (node (node (node (lf 1204357) (lf 10201235480) (lf 1204357) (lf 1204357)) (lf 94569275629700) (lf 7896134315035445444742) (lf 1007735)) (node (node (lf 95118293082253) (lf 819252) (lf 95118293082253) (lf 95118293082253)) (lf 130304007577765) (lf 132505178546321) (lf 3547567)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125476) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 86441664369572614550798358) (lf 35738356211743) (lf 57731273269289) (lf 3457393))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 114362699792520) (lf 7986667575)) (node (node (lf 927837191354318982) (lf 126456051843126) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 12544182333624451366932) (lf 3277079)) (node (node (lf 10330573015638421438472) (lf 17046683727) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12953510041) (lf 122610245099679) (lf 3490121)) (node (lf 35736342732825) (lf 105015911309487) (lf 68726792478821) (lf 3359103))) (node (node (node (lf 581639) (lf 13892911144) (lf 581639) (lf 581639)) (lf 11342766217) (lf 7315628109) (lf 2089087)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 48934106603593) (lf 3375401)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 123709957996704) (lf 3359063)) (node (lf 106113677893777) (lf 11806208975238779502624) (lf 131957302051020) (lf 12886007872))) (node (node (node (lf 84122371432581) (lf 11543543852) (lf 84122371432581) (lf 84122371432581)) (lf 129205167022243) (lf 1712335) (lf 8389533761)) (node (node (lf 46732801122309) (lf 14362001475) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 14967070875) (lf 3424565)) (node (lf 121506572181645) (lf 68723839311917) (lf 1892455) (lf 3457381)) (node (lf 1351717) (lf 55531042054213) (lf 140203773452463) (lf 16107233392)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 40136939708425) (lf 1007715)) (node (node (lf 112711552966797) (lf 17046683700) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 5839167571) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 13422788680) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136010772) (lf 121510666272924) (lf 3547567)) (node (lf 14966595743) (lf 69823216705591) (lf 62129453998121) (lf 3391859))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 1695949) (lf 8389615675)) (node (node (lf 3288473609) (lf 105565599039546) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 103367511432038939215151174) (lf 3490073)) (node (node (lf 10805780629) (lf 819284) (lf 10805780629) (lf 10805780629)) (lf 1581225) (lf 9371954918371161129118) (lf 3260747)) (node (lf 53328528744465) (lf 140200551866527) (lf 62129722662989) (lf 10200743943))) (node (node (node (lf 1630343) (lf 11275108392) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 14027432077) (lf 140203773386943)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 48934106505241) (lf 3506473)) (node (node (lf 981871590655615122) (lf 15435874404) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 6778806307) (lf 3539287)) (node (lf 123705863905425) (lf 12953559217) (lf 1957999) (lf 1105999))) (node (node (node (lf 110512261111941) (lf 139649520484396) (lf 110512261111941) (lf 110512261111941)) (lf 59927477755949) (lf 1712209) (lf 3187075)) (node (node (lf 83572884127876) (lf 819267) (lf 83572884127876) (lf 83572884127876)) (lf 132503030800529) (lf 68725987057755) (lf 3359031)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 24741763391493) (lf 55531042021381) (lf 9372026984762097385646) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 99135754527523827993837576) (lf 811059)) (node (node (lf 9961593105864873607174) (lf 13087719478) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 51133264076883) (lf 3244301)) (node (node (lf 18143619768341) (lf 14362001487) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503578662) (lf 105785658228184424664121374) (lf 3162439)) (node (lf 12819095703) (lf 96114251522628260181950494) (lf 7181459499) (lf 3187075))) (node (node (node (lf 11074183301) (lf 11274715176) (lf 11074183301) (lf 11074183301)) (lf 57727112224777) (lf 1925327) (lf 8255266875)) (node (node (lf 14026940557) (lf 12482936890) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 103367511432038389123694614) (lf 3277083)) (node (node (lf 1269787) (lf 17046683732) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 6510338141) (lf 3244369)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 68726792429645) (lf 11543085063))) (node (node (node (lf 40133852209157) (lf 139649252048936) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 15906611405) (lf 140203706269886)) (node (node (lf 46730922074131) (lf 12885721152) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 53332287234073) (lf 3309867)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 59930430972003) (lf 3318163)) (node (lf 2617548835) (lf 565315) (lf 132507192090855) (lf 14362402902))) (node (node (node (lf 7379454317793297612932) (lf 548916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390292645) (lf 123709085556937) (lf 3285391)) (node (node (lf 47830433718291) (lf 16107724912) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 53332555767885) (lf 3522871)) (node (lf 2214846487) (lf 103916399599773) (lf 15973802150) (lf 3506539)) (node (lf 55528088969221) (lf 109964384813188) (lf 111225344864161882050265136) (lf 10200973336)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 127005338427555) (lf 114362699792580) (lf 8523800663)) (node (node (lf 1302663) (lf 12214501430) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 51133264076869) (lf 3244303)) (node (node (lf 10330320810210796666888) (lf 16107044943) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819292327) (lf 140202833862871) (lf 3375433)) (node (lf 18144022470681) (lf 140200686117051) (lf 16040943787) (lf 3416479))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 5436448837) (lf 68727732019261)) (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 14430027926) (lf 3440927)) (node (node (lf 32437673615379) (lf 131955757547606) (lf 32437673615379) (lf 32437673615379)) (lf 105015911211163) (lf 123710025212113) (lf 3424597)) (node (lf 123708011454623) (lf 4362592317) (lf 110016382146554406048989228) (lf 12214255623))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 663631) (lf 8523751521)) (node (node (lf 29138736029701) (lf 139650862661696) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 6107586587) (lf 3211569)) (node (node (lf 121506840682651) (lf 139654083887216) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860061) (lf 13134568226422340206628) (lf 3228003)) (node (lf 11208532131) (lf 1614019) (lf 132507192058031) (lf 1106020))) (node (node (node (lf 42334217805837) (lf 1695796) (lf 42334217805837) (lf 42334217805837)) (lf 103915460059301) (lf 123709085556881) (lf 3449251)) (node (node (lf 30238650327059) (lf 17047249022) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 68725987057693) (lf 3244349)) (node (lf 6375596059) (lf 35738356244535) (lf 62129454243941) (lf 3211631)) (node (lf 95119098552483) (lf 98530627489893313900199942) (lf 132507124990128) (lf 10201096216))))) (node (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 8486430125394151096454) (lf 974947)) (node (node (lf 112710479126669) (lf 15435874356) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577741) (lf 132506252353681) (lf 3383707)) (node (node (lf 118208171548823) (lf 13422592072) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136125460) (lf 123709890977949) (lf 3408193)) (node (lf 10805829787) (lf 69823350956087) (lf 62129454227529) (lf 3482023))) (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322024707362447494) (lf 114362699776136) (lf 8523849851)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 12544200348022960848916) (lf 3375385)) (node (node (lf 10268893333) (lf 17047347326) (lf 10268893333) (lf 10268893333)) (lf 1581239) (lf 140202699612319) (lf 3162443)) (node (lf 53328528777241) (lf 105015911309471) (lf 59930565189677) (lf 3383707))) (node (node (node (lf 1122439) (lf 11274977320) (lf 1122439) (lf 1122439)) (lf 11342749833) (lf 14027432133) (lf 8523604031)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 48934106603545) (lf 3408169)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 123709823778976) (lf 3408215)) (node (lf 123705863938193) (lf 12953575613) (lf 131957302050988) (lf 1105987))) (node (node (node (lf 92918464454789) (lf 126455380754476) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 1695943) (lf 8389402689)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 122060556427418) (lf 3473717)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 108203214782563847118798918) (lf 3506533)) (node (lf 55528088969251) (lf 46734143692805) (lf 9372026984762366017742) (lf 1015815)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 57729259986953) (lf 1007699)) (node (node (lf 918828891648401540) (lf 102266795671606) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486540) (lf 6107603027) (lf 3326217)) (node (node (lf 7895918115861830975622) (lf 139651399532616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 1826911) (lf 3178821)) (node (lf 10671579287) (lf 69823216672815) (lf 1925227) (lf 3539315))) (node (node (node (lf 10000375941) (lf 10469998620) (lf 10000375941) (lf 10000375941)) (lf 57727112241189) (lf 1794253) (lf 8523833451)) (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 103367511432038939215151126) (lf 3522841)) (node (node (lf 10268876937) (lf 15435874388) (lf 10268876937) (lf 10268876937)) (lf 1581209) (lf 9371950412022486253726) (lf 3293515)) (node (lf 53330676293657) (lf 140200551833775) (lf 62129722662957) (lf 10201653272))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 14832738501) (lf 17114710238)) (node (node (lf 84672462880915) (lf 12885590080) (lf 84672462880915) (lf 84672462880915)) (lf 62125695639569) (lf 53332287332425) (lf 3522857)) (node (node (lf 981886983952621714) (lf 16107044964) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026797) (lf 7181492323) (lf 3490139)) (node (lf 123708011454609) (lf 12953559201) (lf 62129856897071) (lf 688135))) (node (node (node (lf 110511187435657) (lf 12214255668) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651620) (lf 62127843385361) (lf 3195139)) (node (node (lf 85772108734596) (lf 1597540) (lf 85772108734596) (lf 85772108734596)) (lf 132504104607889) (lf 68725718605909) (lf 3408183)) (node (lf 8117414155484147122316) (lf 95507501207548606221221916) (lf 108203214782563297027211302) (lf 3457383)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 9372022478413690945710) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 10469408796) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 99135754527527676485877768) (lf 679987)) (node (node (lf 1187975) (lf 109963377180726) (lf 1187975) (lf 1187975)) (lf 3288719403) (lf 48933972369477) (lf 3326221)) (node (node (lf 18143619768329) (lf 15033172047) (lf 18143619768329) (lf 18143619768329)) (lf 11437512784544503578646) (lf 123710025195735) (lf 3211591)) (node (lf 14966579351) (lf 106115691405495) (lf 109412288176133265261609002) (lf 3219847))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 1925339) (lf 8255135803)) (node (node (lf 10805715081) (lf 117660227125306) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 122609976533143) (lf 3326235)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665770) (lf 53332690051105) (lf 3342673)) (node (lf 123705863954589) (lf 1581121) (lf 68726792429613) (lf 11543830572))) (node (node (node (lf 22541666230281) (lf 11543150636) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318601250) (lf 14832738445) (lf 8523849841)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 1794139) (lf 3440941)) (node (node (lf 88521223397525) (lf 15436054630) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860085) (lf 59930162520133) (lf 3342687)) (node (lf 2885984291) (lf 581699) (lf 140203907735787) (lf 15033171975))) (node (node (node (lf 1155085) (lf 1597492) (lf 1155085) (lf 1155085)) (lf 103915728511147) (lf 132505178579145) (lf 3293443)) (node (node (lf 30238650343447) (lf 1015875) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 68725987057749) (lf 3359035)) (node (lf 4228128799) (lf 106115557073053) (lf 15503769766) (lf 3195245)) (node (lf 55528894341157) (lf 112163408068740) (lf 132507192107217) (lf 100065759117336)))) (node (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 936859236700815496) (lf 8523800631)) (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 51132995510293) (lf 3260687)) (node (node (lf 10330573015638421454868) (lf 16107823216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12819292311) (lf 123710025162911) (lf 3408201)) (node (lf 35736342749209) (lf 140200686117047) (lf 130857723322538) (lf 3441021))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (lf 10920940892388331913224) (lf 6241755205) (lf 8389501021)) (node (node (lf 14027071633) (lf 131953878499386) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 122060220711062) (lf 3178785)) (node (node (lf 50029859659795) (lf 14362312790) (lf 50029859659795) (lf 50029859659795)) (lf 855787295844155546) (lf 123709958095056) (lf 3473749)) (node (lf 88521223381137) (lf 4362592305) (lf 110016824881924623630434348) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 11543412780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 647239) (lf 8523751489)) (node (node (lf 46730922074117) (lf 13423370312) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 104576584825608357357961242) (lf 3309873)) (node (node (lf 86322065875085) (lf 17046683772) (lf 86322065875085) (lf 86322065875085)) (lf 35738221977645) (lf 13134550210374361710628) (lf 3375461)) (node (lf 11476967587) (lf 1630403) (lf 140203907735727) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 688180) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130303739125925) (lf 132505178579089) (lf 3457285)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 68725718556749) (lf 3277119)) (node (lf 4228112407) (lf 35738356244527) (lf 57731273498697) (lf 3285391)) (node (lf 95119098552453) (lf 98531217785703672605851654) (lf 1085498367919390896) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p2267088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe15f82cf07270e4c37f80948d3f1dfc34f4af585ce07144d34af383e62192578c4550a152bbe17a8a4495db138c1a149a7890a269a569c5c30bfd2b065608ad287ef0f741fb4aeb86e22ba61ce83d295cf176c3004ae58bae17042ff4ae393f2029416b83d295c3100c25c4adf86122b76365823895b71b2c184449b8c26126c2af4105820a12ea56cc48d09452b5e2e6860095ab1e7c4ce4ad38c02180c22a85990871292e1b98a4a95a3138425c4acf889e112420e4acd87c21072565c37310312b2653d867d06092b1e0fb81eb109915e6025804d0af12b1617a89a89587147425c4ac187ba0f7c20e4abf875e0ec4052496b886225aa55ec46b08ca180255dc37306852ae61fc8ab7891a12c22d8c5b70b62253a10dc21b0bca15d255ac60b0c122a3a559c5db0c9d2ac61f08426955f16741334aad83fa09741454aab84ba078a554c21b154f17742ba4aa585ee0d5c1854aa38bb615d2550c085037e05c2335c7950cd60002389c7910e252a7e1fc84b0953b234c33188d8953703cc090468d8f221a3254cc5db0ae52a5e17a80d915152a564ac862311552a4e4a0862511552a463b586c4951f0c1c4d884a2951b0d8c46e47318e6210aa545c3070dc60472544c4d101c22a0a543c1f30b1208fa542c5490b02290452f855c95070494540c6e3060d29fe17b834d060d29f617a831894f7184430a86430d5e157253cc48d098a0f942528a7793ba156a53ac54f0aa225ba539c4f70945260e1be82fd078a260c5324a718c1e128a537c2f5147929b607b80f312f929ae0f98a6985ea0c224c7c357131d1cee39d84150f3a1c7a4cbc3e5132d299e18489d98c2e128a365c9d90d951cf6321873d0945299607d8625062d292e1cd833f828a0cfa3d0c3fb0ad51d9617282d701491b6e36d80948d5f1e843b244d589aa292a342c6850d5d1a6e34d809494c71b8c09246818d021b2a4bfc0db14951b264bf86c894c3081c1fc85768e571cac21549b393661cea52fc7610d8d265e2a4855a8f1715242468621094a265c39c87a70f1514de29b811e94bb0f942c3856294b7013c11f4a5989a206bc08f4a5781c6295627c8a4e94a7157c30984a4949f133c5274a5187ca2752527c3e50951292e0d38a4a949b134c525c05d02491cb607084a483db07b411f4675885619d43964a49811a0a4a372c20d07120c52356c75b0d5919f637286e70cfa1a043cf87650c8618342ae4a4786a60bdc4d449af837626ba522c62304220c52521c04100860c62520c581042208e251fc2110b0a08ea3a2c0e1061908163d38744840308040038204947b0dac1824a3b812a0e5437fc69f0efe1bfa51cc18d017a029251bc571049528d628b84b88f4b1e943d386e094670b6c0524a3182521512517c2ef05ba0292516c485014928ae24385448e4f02f415580a48cdb19b4393842a94530bdc1a68304944f15242ae4a258b3217ac15b82b10681288e0c984e50a59288624684ae943f10540578410943b038426983070c2e129250dc633066d28663068611142f157c50ac9790609284e2ef82db0c0107060e081c311a51cf63cf87930e79284630f838d062d283e1d280a5141b05141d38342874b09641d24a0b8cce212a394c48f09de129a35dc72908550e961d283408d071a0c35d434f869e2302504c88f06a62162503c3ab075a0292502c51d0ca51a1e34386f70671280e12e834694030ed41a149df8732277a4ffc18713df0d0c1a3818b13dd27f616a80a493f711d42a349f987420e8c05249f7936212924fac363102127ce1af836310d527c61bd834293df0abc05249ed8a7e151c0c681d093d7176c32849e9880612f24f3c9850ad51e863c387a093cb0e7c32849e387ba0f7c21149e192f2157a4efc39b014927763b287870e7d276e154818b0149276634086e68db31e1c36c47618f3a1d824ebc39d0685111e2128423088e0fda4eac48d0949274e240860293a30db42818642939f100c2bb46b18f2e1ac24e6c6e50f261b5a16fc9cd05be0b8c46c49cd90b60bac434470792ca1c1a368c7970da1238e47180149397120421249c98fa2244c05249c78902151a3b1c7930ec522be45787c10029271618c89c393021b124e0c193029926fe08f86ed8dda1e9c35349bd812a10ac34d87970e511d663ad87588deb1a1437a49bb8f4e1e924dcc18f019a04324dbc19109cd1bae34286ea936b0484371c6e313671e7435449b18e821ba24d7c1cd01491a263c5861880c7025403186990f2a1a224d6c145068526ae04282928d471c6c33dc0950cf61a8a4d4c1eb0609269e04280c2934b0dac4d1c1f7060926860f08228933f06f40e780a4933b1684321499b865a21024ccc1f30609265e2468618932b0bdc3218307132725a43cf47418d061d024c8c1cd0a89263e17b8306931b013c061498b85260a3c0ef82688f371e743cd4989890e150a4c3c6230a9207bc108855d0ad226163af876b8f4e1daa4c1c70513031e9c376497f8f261c224bec001012a19bc3cb869a8ce70004338c6730ce125ee2ae89798dce25de3c3876492eb0bd4183470b8d0a1c2a4b9c79d0e7525c604c809b076525be000842b12db19c43c8872a92d710dc28649698cfa1b924b3c48705da18024b2c79d0dc51b6e34c87950db5258e1ba833d051d25860e381b70149173e10a85cf0ad1) (q (ReplayFast.packedGroup 6 0x1d442824a7f87b20f5425244d9891e136425146bf81c229fa0d8c6bf03612e2e1ec83db0d112e2625283ed0cdd2e162d1856307d21aea422c84517092e1e2e68574970b002400980110bd12e0e07081f316e12e0606580ec8b47168c2a5855c96ff123c27584a296fb08e4103857496f7028404c82f28f2b00243ca4b7986f617343284b778abe1da43b386eb0e820c2430b872c96eb1d044bb8b4e96e7081c0788322967b233459e4b7189a62d3a5b7c7450dc62932579c1eb15e52db623d860296d7010401f812096d31b2c11f40218e5a0084221807e96cf1a843734b618a9216042ae497f81b613e45b0897e96cb1d8438f4b638e7e25dc2af4b618d5225cc5274b4192ee157243ec87d16812d7e0f7855c8eeb226c009800900221dd25aec2050d4d2d6e06b80e512dd2d661f2855e96af03ec31282fd0dc21ba44c082050d5a299418c84b102420e2c1c4821100ba015c33b871907fd2d5631182110b022d5229bc0fb091a134437086e9040a1ab43a0853696ab15242b54b538806108c0278577040e08ea5a8c4030aee12f410380f1062514de3c3853709452d3e2c583e514a52d364778308835b015c0d68124969701742c6823e9693014c11d4b47898e123407d84a302a6047a5a2c2c300f209ca5a1c49109452d06009801100121d7259fc3e50b16158a59ec013002200243b74b3b81c20c1a143c085011a122430082870bf52c9e2c58b269673100c20f479580261e52599c20d16652cde532878706f6143c3294b35849e25f2599c20914492ca609086ed0ba52b061f384a88d47117c3518400957b187c18a4111831e03340884abb86ea02141454a7591d2245c3eb897c9473121c2a34a11890e180a507c375135523f633d875691f317842cf48f585ca120c06148f185ea1f4418388ef92ca1bba475c3a90691239e03784850185238e0a48a10874f05141d3834491bf0ea41a048c780ce030a16bc37105ae0b9419f48958a961a2243bc54d0d1120fe42685ab10a10cfe4ef833f01491ffe40a81f310511f4617a83168f3b0bd418a47979226097413080090f2b00443ad4793851e0a2c2e080130012080a3c8c8cd04c20024466825d04c200443b7478f86ea2bb23c6c375141d028e04e80a28f0f189451c40158fca00523c2c7d90f0d1dee3f487848eef1ebc3bd47758f7e1dda3b7c7c50ee91d763dd876e8eb71f4447147558faa1d723a7c7e10eb51d2e3ee87548e071fb43a745e98f661d2a233c7cb0e050f7e02683de8873012c2f4440988ce1022202c4670809101e23384068803117c20043ff88be0ffa1fec45f07f910061eb840087ff0f5c1ff43fd87ae0ff2009c0130871002600484388023004421c401591ea00523c3c8eb00291e1647c80148ef71ffc00a4777912a00523bac8c700291dbe43b80148ebb239c00a475b91e200523aac8ef00291d3e47e80148e9720fc00a470391be00521efc3df002919e638186788d6f1c0c35b46978e061a5a347c7030d1d10ae3aa842a812b1d5404a40018eaa00022a9c7910aa51c663c887188d771e5c35d466f8f2e19ba397c7970eed1c463cb87108d271e5c349467f8f2a19fa38ac7950ef51c363ca87148d9f1c3436747218f261c8234cc79d0d311be63ce86f889bf1d6c26f47258eb61d2a391c75b0e49009e3c380268d7b1e1c3c246a18f0e1dba34ec7870e4518663c786188d331e3430c45978eea165a2a9c75d0aa5137e3a784de88571cbc21541858d7a061204ac6a1012919fe34c80948cef1a7404a40278cfe009a000c677000119e633c80008dff0b3437f4a6d957a2b02512c04114d927fe1ed8a7492ff133c4bf49e388d62892051c0a313fd111e4f18446930f16044c34063807e018a51cc4c71651173e31185ce94230e5c55d45d385fa284210bc043042d154e1ed85528ba3118c2e843f187aa0fc228ac4630ba511c6230851487df0f541f74061807e018202fc03f00bd1006022840087ff01141ff43fd808a0ff222ec45d08e111ce22e847282070104081472788d61c9a4d0c469147101ce023807289171194245448988ca1222087c049021d04460248110821b012408645e9855a2682113c04b044d089602582248a5b11ac2f442238096088a114c04b04510fd6234852c87bb0f741fa45e788d6179a2f5c46b0bd517b623585ec8a5f11a4297452b88d214aa204c3df081110161ef84048bdf11ac2f7440787be101a03ac04700e92abe1588aae944711a451149b9809226e2598c48301492cbe2a48568965b14742a04b2b880615ca594c48d01f612ba4b6c00112da2ca2352c6a50d3f1a7c04a4b2989de2ca2337c66f00012ca627f842a964f0f9420a4b25842208ea591c0f109792c8609780c28f4f0ce437086f78f4e1bda4edc0bd13b52c7e3cf8642963b18542ae4b1b8a3a120429f46898f4e1a2258cc2e905b202924d3c25d06811ace03789a684bf097c0f146718282000433886b2962f0adc0524b15867a0a2a589c4e10ca527664ec83069623115422b828e961f01240258322961b0dd4585c26106812c262eb8650960f1fc40f9880a960b112422a85fe95ff07cc4a74ae986e62bfc5744b0386da0d5c40d4b018936128257fc39d06e626b45174afd8bb617f235fc0950d321e5435f4afb81c2204a57cc46908ca151257bc403097d1dfe078804f0265) (ReplayFast.packedGroup 6 0x81418c8a61156d22c645f88bd0ff23164447822b022622dc45a88711176038453586e90dce1d044bb8b83116231e620189e90ae612e40078c4d832e0432613c0fb05ea31446138318917f22fc2c088ba917f21c445a8c4d117e316444787f91182038445d8a6b12f2289a626cc59111e0bd462682110c4615943fc822b022623043e08c79116e102407d8c6f063222e437784cb12e6314445a4c7998b2223c17a82110c461fe445d88b50a92038453586e113021dac18c856b01e231de1fc84bc989b22c42c28c4c987f316461f888e98eb188c07d84cd07f631d425886170c260c645fb856a98eb188c3a687490dea1a8418c86150ad531ce0ca865298e32fb434d4c6f89021074212802d00e602dc05c8c65938e151462ec4e114d9079e2d281e712dd315631180fb07f62ada626c7f9116a21c445d84d318b530760908b5b81aa037c337481b8a3a12fa3fcc8c118e222b46268c59111e31c44568c65116223043fc86250c4622dc45e8403153231523fcc8bb103631bc41c8c59111e31c445687f9118216ac45f887117ca26645ad86e1117a1dac10885810a9230745bc8568903731bc41c8c59111e31c44568c651162230462e88bf116a21c45f288bb10362d6c0f98999117a160433e4c5d98ba31c619787f898df0cc43fc4c658ff23194198883896cb156c5b2841098cb1fe419788ad11822f94632887098db1db4635c973094131a61df823898cf188c1088a3f081a15aa632c8ad18b2223c46088b51176162c1f281f313321b9c4bb85630abe16ac2a488bf117a2d6c6264c638cb622b2630c6a10e7d316662c88709827143c6094c5f8b5607cc54386c712ca1d8458ecb1d0609289e2d581f3144d317645686651181316662c88b498b70f945bb4c5991820ca4193832b107222b43fc8be501c222ec0f987450dd21b9c3a08977170622c433288bf10362f3c45b86670cb622e44618c578a3a281418f84ba9037230427b881b1171315633288be98a716240f9823898a312340708a728b370a2c2cd826897a32f4420c4c4f843e0c8a40dc4e90902271c627881b0a0622d2627c8b30f8207244b088ad189e18044ed865b0ca2230a627c5df189b196c46149bf937e1f42625c4bd0972065c064810c9893113c1fb4c478cfe1a46348807e988318bc6204c45891a12b2621c4110ace1dac38e4c418c6226f261fc2f510e130f607d84cb14ca185c2574c3b8c2615825b7c0e116dd30e630185fb055617ba5b0c1f316c12d6e2ed86510c9e15d40cc8c0b076513ae27584f516b503be2bf854901dd2a06540811e986f0bd40708537167530d61fd85669867143c327499985ea26624d9c9b314b103be3a387490ec21a74350855f082a08b42b540eb81d6001407746ed86321bb40904c31891a128c617c4ad185b25cc3a34c2b81c214dc5354c298e4a1ba25a5c2c51695309e3a086f2984b03844784c238d962d2a5bbc0e116ed3086307872c983f069425189b3023d3076198883910e207cc10882f5062a23bc1824c1b8d121b8260cc4a70c26157a60bc4af16ba047a60ac1a7023d2fa61fd8be898272f8c32746c98d9208f2608c88f0c5a22a2607c4d1181d2f961a88be4981f0bd40708a73181b26c41834a89835e2a225dccbb91159302e15982b50ca1007e06e801f024a1aa44b28973061200943964bfd83f20c2200fc01d003e2ff2604cc07134e1dea603c14706852f5e5328bd70f0d301630f80e3180928ce1768a32980b0d841c388f098070bd41c38316943b25944b98a1c98030d844454bff96ce15a25bbc1f316ee18543098bfd93ee0c225bbc1f316ed2fee240842697f30844522856d17ef1a843784bf588f6151a598c5410a8e14845984bc78b4e2f1a5f9c26503c5144e39585130ced2fc607c80f512f92fbe0f782c50b5e2a125f6c2ff060219ba5f5c5df0a3a267c2a24be98c4616145f486150c2629145eb84ac97d3188c108856b0ee61dc437a8725148a185c2564ad385d211fc5694be78bc619425f2c36310e12f8e2e6856697c30b9c5efc37707a52f762db8b5e8ae715dc2b982b504452f6e2528bd993660482063c339018e0cdc19c859302821adc3984bd78e4a1bca5eac86306ee209a5e9c81706ee215a4eac4c713a92f4634e873e979f131c56c4bcd89a229ca5d8c91717612f2e4828403126d26ae17289aa979312442524bc78a962d7a47ac08511e92f1627e8822978705d409046e585fa1b921c5c2fd01ee0e2a5e0c5d70c9d2efe395854d0ce52ef6368869a9777087c2ba4a538ec225cc1f681f514a52ee61a8835710e52ede17e8a448ef31b7c16945bd8b7a10ac3bc4bb5891e12825d9c7eb11f626f25d8c7d711d226f20d0c1a101ee048a5d7c05d08292eb60bd83389487290c3de4b918a9a2e425d5cb6b14fe26f20f6c05303d92ea618a8b33062d2e9e02981f5047d18de30786350c6e19d43984ba5811a116a5d1cb7304790e2e1c58316970b168c5c285ad0d752e8606a84a49227248c009800900221dea3cac9130f292e7e161823e973b11ec2a14b9b80ae068c0924b99923e004c004801100292e5e17b8b3a972b0dec3284b9387220e3c34d4b9183ce1572282c4d9094619d42824b8f8aa215aa43bc041007e048a33cc7310cda19e4387830310ee0fc25c6c44109511d4635d8675894610fc25245058cea))) (q (q (ReplayFast.packedGroup 6 0xd7c243886b14aa180a143c93307ca222c3f48923050e214c198832d06522aa440888db1152029426980e1143a187c1c3896718ce1ea42e686e90c961d04610428787ca07cc2c58c5b14322044197832b11b622a417a89990c3e0e1c370898113760c543258207170d0156499888b12a224344a48cff050e01542ed895f0912214c62d8811065e3402244c32d1a0101564a8886b03ee24344a484d5105e1fa4491857509121684292885306620cb419482431022236c45480e100aa1d12292c3e50b16316c63d88110ed20cac3758999115112262fd85fd0182090c15380a509120bc44d08193089a11241e6816c850f24344a484cf07ca0a1c292898b01c22044198832b14aa214c45485fb0b16266423686e90e46104252ac5c30b82244a4c5c4cf14aa319c4298331065a0ca4171881111b6015445445259292135441784cf0bb617542ee895f14460fd44898d030332063404685c30686059c4c580d105c629544294287921a252426a882f099e1fa449184e109ca148c292895f16320a1c2ee80a5010a340c0b7816d01a207140968a5518ce236c408885300aa0ca44544287921a252426a882f050e33640b68d0386ee340633088da99ff24344a8888b1266252426a882f0fd2248c1a58cff01a20384408832f0656236c1a6835f0f8221ac5ba8d03050e34042e1891309c234160a4816e9a07176c2ee8a2314020d0c0cc83f49a0315d42fe8287054e268458c819302cd33fe1a5888b1266135441784cf14aa214c198832d06522aa440888db11520d341af82f50f8221ac17180550612079461f8a0112262dd613085c10baa167a500c1490a461494500405585ea06bc26783e5124223dc37086e90dce2604356874112ee296402a8125094a013c02c860916ea07940f4824b144a081c1c1831496eb133c1f284a50c2615842d085fd0cc2176c4af4a5583e6316c408832b115229ac3748b750dcd13560718a550e861bac3428c67191a0cbc196881109aa214a633c975061a22a40f9832910a5317e0a484e684fb026c13e450594fe141260fc0db183d2fae2c48c5e8b9711ac5f545c78b8e10c42e5467987aa19e213ec04d04f914162308504987b16146334c278996309a5a3c0db168d014e01f805292fb010c4be4bf98c4a30f25f8c04117e12cc63118bf88a2711842894af995f22cc262ac4cd18a9289e2c18a268cd70f543354c0986ea30225d9c92517650cfe1b9833e987f170c61f4c5189a2314247ac1cf11e9265e2bf899697732f945dc49ab86ee26aa351c0450d45028e04c80a2881301342044407809a101a67ec37502e205ac04581470e05338e493800919c533ee0f0822498e3160c166823880a7015c0298c70969b0bd40708b4d063133e65328cf78dea186267ac113088e013c0398bdb01762b3260fc503183d33ce15783b499e309641a04cef8d960c12630c549091a0fec26283e50ad631842524ced8d9e08e2675cc6b0e3d33a6130834699cf0d341be88f0982b03ec2658c148d5f1abc3214ce58422161463a4a81899a2a02671c927002600443814ce186c6257a4b5c66712bd09f629684070906151429f81c712d5020e0418005007200ac13e827504fe0d0c061845b02ba0532288c51117ad1016026840497a32f442504cdf83ee16bc6584cdd840e15da66ac57f0a922d623d0c57f0a921e8262ac5490afe0f9462a8cd50abd336e40987fb0cb6204266cc5fd0c02112c05f8488994b180c6528600930b26142b34cd78cc619944694cd58e4a1d9a619c5cd1865334e332887299a30dec3294ccf86d607dc1854ccd8cce2022665c665102133261708a0e998f1964454410f821e222c1a9886a821f0d5c1ad8856819b03340874cc587ee330e2288602998311441fb4cbf8cb224d265ec5a1197712143014cb98f8218b43214cb7874232d62ef8650996716ac658c5490afa1572657c5a10c0532b632c8810995719644464ca98cb222aa234c46b08d2193a653c18d0ca532962cc85ee9947131c46846b58d6a328449584cb1251328626884c7126d1ad640288090986201a34fc69f0d6a26f40a086350671043e0c7810e80ab037402a8124993f14643294c9d805a0fda64dc503179d32665e588091256212c4a18c5b89a6162c62d4c979292195c4a34c95953a236a649c6670cd2256a648c005001e080a647c0e301b22012646c36d06c2236a645c9650f360c143088642991313a454747a785ee18b43d38a3c990f0abc15981e2990b0d6419c43df8022004c1ef8ac30ea9320e42c81eb106d22fe45f8318990307cc17d80d3061131fe25286130ab52efe2a58bbe8cd719ac38783ee853b17941d0865085330a7414c856898fb07a43394c7b83e6158a5c1c1c51705318e2ea8b2a98b317542ba4c3f85c629225c1c1b501492c5e240860092e32b9c4588a2c9167147432748b18bb6193c0cc86509073183432147c1916220e446087c1065a318a3fcc2e30bf91f06458883911821f045f2832d11591f0646187c1115a22c419688388f83230433388b9116a0edc3fc8c59111e22cc3e0887105ea2cec3708981040a2cdc45b851d0ca6193c25d8971032a2c5a4dac4c701f60bd407089b5167529863a9847092fb0834104897c917f08b409048b198b2223c3fc88b101f6189461f88bf117a22d443888bb098e038453586e11302) (ReplayFast.packedGroup 6 0x7f4555410b98b624ca083c1f30a920bd4311821106321bbc37887610d021a8461e855e80ab0154078888b12a224cc085810706520cac193831f0642214c4088c5b121a273c62d890d01c207cc46d895702521aac3738a59061a1afc4d08949069632343e0853f0a8a20bc0ae8342825316042a481f30d0225dc5b0855f0b420f8430184270576296a083c10b1266254444580551152041c197832d1022214c0708c5b14d6243437389770252065c0c784b88253214c3f48923021a28bc00786030b422d844ab84030ae5041e454810b12662544445805501e2236c0b48853066607cc0838129024e0a0c4cc86e10dce260434089770eb2257c14382bb1482255c54c85db096e193a143c6030c0216842ed8b6112ad0a0e46d87e912460d2c646834d06be20bc3e0886b1632180c52a814902ce0a0c1a3416991b622a407887e912460cc440889b902d20d2c646834d06be20bc3e0886b06860d1c1718195055e180c30082c7021a029413f82830bb603240b38439016e092a0b4c0e118ce1b8437489810d5a1d6452c895f12922814459837b0bb630943118956821724cc4a8888b00aa03c43f48923021621ac0b48331065a0ca440888db115203841af8c670dc21ba44c086ad0eb229644af89490a3a13545614169821621ac499895111160154078885302d20cac193881111b6038462d835f121a319c24086e912921ab452c416990a62544445810b10d607dc02a80f10fd2248c4548169050e0cbc46d835f0582266437086e713021a0452089570eb2257c54c84b709a90a1e454885312662544408810d01c2316c002890d090a01cc223818f87f2100c292895682d324cc4a8888b00aa06540cb81070ca612e4408895f01c2316c244890c821701543f4892302d20b8c1738b190216041c199416992662544445805501e21fa44918169097213544af8287031e065408581071152204430f80e10912243462d8853065a236c6028ce7105e1f044c5c375068512261fc8481080625244ab85250912214a292c5810a490a1e1fc898b12be03c43f48923058e02944298a190902100c4a48957050e160440880e10a4a22a41938d009433243420383e50b16316c2ee88110bfa0cbc19585a111b622a463d861f070e1f44500c6f50ed1262e4af846d01e202642428487058e24344a4885307ca162c62d84cf10221044197832b0e3a236c45489810eb3187c60144d58ca6193c0ca85db0bbe28b420341699116015425b81690a461d6452a847f0bfa175c4894169832e24cc4a887e912460b1c429898b014a02d42428487017e24344a48a2307ea316c26a84e1102220bc0938168931725444998197058e214c0f9895f01e2026c4c58811065e0cac46d88a905ea187c1c387d10dde25941828a2906961f0412c83470682139415b8a550bf9262e429893312a2044c62d890d0902252433088db064e04340028073088d0b1e4af80f106620cb419488111372236c45480e1070e187c6738c250f820d2c1a18cf3068d015602a89511266222c25d84bd13d20fe44ab82871022262c2c08853065a236c50c846d0902121423b8949058e21ac1718a010eb31fa449185290a46029452a853b8bbe17f2163c32d11b606bc268832911520bd4070850f0fd224843f3892311ee07dc1af830909122a2437486e712be1ab43a087590db214a42918a5916fe14ec51980a5122603dc27a82950bbe163c2fe89bd0b420b1c0548272943301544f4895712a2262c2c0885309761fa44918a191466147c29489490912257a50cc0551266254444584bd07f227a44ab8287102203844c5858110a60ca445482f50976286443581f7061225a438486e712ee1ba435686e10ed60cb446d835f0c46152449088f70c0618042d085990b9217342b0845508a215bc1f68427042608540278a89129214744e3895f03360e1c08e83c5058e289250cc32d11b60b8c3018a550a2e148c4a48a018cc2257a4c5c055111624cc4a884bd07f227a44ab8287102203842a484bb131607940fb81f310d6214c171832d0652236c454862314321dcc37586f512ea1afc1a58c8d0f8220bc5b686030c0229542728a01056e0d0a5b6c41b0496081c1de879c94330fe42b58567040e1734125841b0c01262e02a888b1266254425e83f913d2255c143881101c215244c5832d0652236c454862305ea0c2437086e90dce25a43b586ad12ee1c242b585670aba17342d085fb0bfa120415d82e3129221ac52c81af06be0c441e2498b80aa222c4998951097a0fe44f48957050e2044070854909761fa449188530a4a22a419388db13421ba4373898b0d5a25dc30d855f12be0f84294851d129213440d78125009e109c24280a5157e302c19149a191b603843f48923061a1afc1a58c8d06be1f04417886b0f1a0e9417484850c02180c2e08a550a4617ba4c5c5490dc21b9c3b589770ad6159c5b082070b9a168419185fb0bfa0aa40cc848516320bc2292c5490c4608445358b670ad50a1e2a4832f06620cac46d8853115207cc2c0862305ea08442b587730dd61bd436782870609015602a84bc850f29141dc8a4080ab24343f4892307f2101c4a8888b097624cc28780550a3a147c28b895f050e14944298c5b10220cbc46d834d06be1f044358b75163229545b689128a4b222c3f48923065a2aa451988db014a)) (q (ReplayFast.packedGroup 6 0x3b41638c6713c60cac687cd0d10a5319e42988df07562cb46338af90a821014326857a9a1b15d46334d0386ea097410c82ab0b420a14681885313fa05141a34d0b88aa05b2681c2bb12a2256c1ba8d031115342624680fb0961341e30a86070629340e2c4825d03e6340c6838239040e078a683c1f30d8a1b1c4c0876116c215744ab860703c6081c10f879d1151340e1bd89a685570dd4006825d04320a4414781e503fa0aec16b895112b6222c42988db055617ae4ab828311be0d04454837b1a010aae1ba821904ba0a440fe8853111600344a88933051e0b5c0ee8d030aea15dc155840305e624fc05e80b9018212341a083470bd6237c32688a902220ccc4c88133084e252406883e1098612944d88a6a8bd7001c2f5843107ee109a681c3750432097414881fd001a0a3c16b8d0301820bcc15489a69a070dd410c825d001a001c4d083dd051e0b5c46d895b1a06116c00988f90505340e1ba8d03134d17ae15585ea9a070dd410c825d052207f4429888b001a26844a88933121a316c408828f05ae236c15482f301320cac55e88f9002614241434d019482270c5774c1186c6224210cc3751822269a0b4c21902d127f60068aad05c227f257fc85115fe222267fccd911ad33ce4ae865b11b1336643988d5112228045134c6791b6256c1668c66995325344438a6b1149321e32b8854990715d42044c6790a622a44a88a8512ad300e12e837506820d1c0c88c11001a268458c8c03170d318e2f8858d0b0e213261ec89118430bd45324c1184ba00344d08375011a021400989df140e0d1c0c8878d076a321c15b82890b3d300e12e800d06ea07f455d8347190e06440524b87851e170c3c94abd85522af25a1cb4316da25342c1894e96db16042c4895496872134428857d109d280617a8a0114892af616b83b48b1b2af42c4858d120d2af64a7858b1215294e332880e941316ac2b1421d83ba078410e8abb067d280e1c68abc93430dd40a48a029137038425147a781be294a244c0d5168505961ce834082c70e641a2408f8c02112c2fe407782ca01dc5f0808f00ee0b9c0b187bf1136277c042816d12c605242e185c10ee9023e0b1807711520b9c4478c1110de0bdc1ab808f02d604d41e9837b06721bec4b48305065a20dc0f988a2811f226c03b81631152223c608886f05ee0d5c068898f011e02143df82e707a627e424488aa811f1b8437b816d026a0ce41bd8be080ef058c3df889b10b201dc177808f02d604d44d088ab15d20f4c447837b141222a21adc35b03ee1e9a504c35b065a20dc43781eb0f4d2686454807702c6023c0b880b50a8e2682047c8a910de023c455816310de1226451865911420cb419789c7106e1fdc44b8c5b1139023e454885906d6034403b82ef02c61efc44d8ae907a6223c608837b05ee263c37086f7067204d40b68087016a180c2e485990c0101de454886f0912223c42c835b11361efc50489f9115618cc1e4837b00ee03440b182f7131e1b8437b8339026a05b4017808f08b211343014a0994120f4a511c32f01d92826175883710b201dc244888f01a2058c197886f0fee320c504830d11461ba4373874112ee22745b88897138e2284454875989ee2862343c5b71151122603b88591152228c44d87bf01a221bc2db89df06d607dc18686e70db20f4c15d82dd04de093419f407782c605ac09a88590f7e226c03b8a2f07a60dec4ef888f091222a4196886f19061e9a03bc16302e205ac03b814503221224447885907a60aec1758837115221bc64182f713521b9c36c82730b6e228a0b1c16310dd138e0458292887302543c042638732098c1a0416382ca22a427487bf1136227421c832f0fee03845b688a102c6216432c88ab15d2288a0b1c43916da22844548165113a058c1738be109c6223c1ab86871951138e3df889b13be02140b3896309c611543ba468786f605944548163065e1fdc07087bf11362ba44fc888f1822021417b898f02ce1b8409a8686887305944548439086210dc285889d065a20dc274832f0fee03845c38481114629b40f982e70e8a1d6442c4b87865e1fdc196883714b7227444b8c5b114528b61978c6e88731efc44d835706d6223c42c82e717c21704130843913bd059645487bf11362e0c0e488a10cb232dc45541639152058c0b28a5b11361efc5748a2d111d288e511888e8eb31ba4373874112ee2f3c3ac889e96db141c284877494b722ac437816510b2034452d88a8955725cc5334a5b89d20dac31388a30b6e07dc32187a314b31bac1864a2d90de216406884e91447228c50cc36b0b6e07dc0ef4759914616dc62d8b61112e318c45241df8c5a288a0b2c16501a213a41738a19111e077c2d088a918221d6414581e510de0d5c511caa51326190a3acc8a90b42058c126886f09d20bdc1ab86430f322f8437b837b066d077e3ac82e702ca0a3c14981df144528663ac82e702c605943df889b15d22864147829304ba288e1968202943322ac22a85c111521dd428389a18cb222823acc2e702c605943df889b000e03a401a802910de1fdc44e8293051617044518be1055e0cb4134883713be316c57a88968d57096414544d582920d0a244c8a9111e0d5c43741058a3a041221cc085051d0b1e46d8287992625220c7c18f12190a0e32f895e831f222c62d895082d3) (ReplayFast.packedGroup 6 0x8fa4f1c95710d62dd44ad492387ca1cb2210c3e108411b0607d8c2483f7000436081fa923f090c145446b87f612b2232c97d063110b60f0822285e70bcc2168657124510b648f846b08ca10b42fd402d805a01ca4d0c1eb0619249e030868d0ced17b61608a4089c70844189443583fe138a219c2fd140510b621a842d0b92247c21985ed14a923e60f9823a919b15241fd89e7132d17b6179846508d6196c46682e70c01179e32283b488d3273413743a7858207ac13742f388d2249a148c30101e60c62142c4e90a7d0a0e0f98b6112f228a210fc1f3142a2d8210eccdf03ee28520fec2f5060905a60fe816903c620d40fe81e3043a087c14182f30b862224686887285070a140fe421982fe047a0fec28306ea09740fe88df001a086410f83a7055610c42f38291093f292c679433f925a038440542b98cce251a155cb190b860a3a148c397052107f610f843106ea0034003825d0432003c0fe82d702ca0a3c58885c30896179c14889df038a05c459080ec852309741ba8219001a0b5c14581dd043e0a3c2258b11000e003c15c833f1706030c0b8812f01d907f610f828306ea003412e82190556127c2f689db11f207f44fe8291028a342a47cc00d093e0dd410c8283043e0aac2f6883b17760ba450389e28bdb0974556828f1076170c59c449f86ea269a155c375055617b44d342ab855608ac10f828306ea003412e8219051e0a2c2d085c303ca2d0c4a788d9093e22222f6c2ab0456087c1ba825d04320aec2f682910b42170c4a78955114e2bfc54245ed85760dec15581e5180623e2155c3750506269c1bd8afa843f0a0c1ba800d1342097410c8013134e0d1c1bd814505560a44147859f03ca0aec16b8b190552280410f85ed11be23e457dc66519fd23e64aa88a7129e3404444421f855609741ba8347028a087c47c4a0184ba0dd40068347028a0864155828f16320b5c4fe8bbb05050aae1ba821904ba0d1c0a289fd05060aac5008afb107605946434afb8432097400682ab15f60dd40f2828b05ae23540f9887295f728041558375134e0dec141825d15f621cc0f188d71496237c66c4afb940216841ba825d134e0dec1418165043a0e5c57d865712a52bee57d8cb118cf195c4ac4afb98ce1da4375875f1a222bec6544d1193022bbc32b88aa94030aac00689a1002617042d08375043209741a3814513fa269c1bd894f11b2214416b821d072e0a2c5a18955114e07942a4888914021572155c00d1342004c2e08d0d06ea086412e8347028a27f44288d110506253c2d0888903c62d0c24f88df055534464d080130b820dd410c825d068e05144fe8d0d15fd343e4a681f3110d0c6e2c481f507da2822189c31b0c160c4a686c66505052dee4b9876118fd0a1644281e3843a05a414182851806078c0f98aff0cca23520f1cc030506078c5bd8d038cca253a5bdc37504ba00340038283043a087c0b482851806078c17985a11982127c2c685891926196c4a3895d06660d045038483157b01bc213449f86c6324c332865b128e24743f188f31262229c4ae89990dc21b9c33e8341130225dc27484ff09de0dec1d58a070aba158c6838961014e181c2a5849f041a2cb44de88f1020224f2179c21904ba0dd455e829083c7300c142821d06ea097410c88d511b2078c15d8b7b0515078e1ba800704ba086410e88d5050a300c46c82830b56233c0b48b7b05160a440f18cc1040e0a9c62982f30d8e02e4060876114ba109c4644b7b83ba08745bd4285843a05a4141883b18060a124f1c65b10a90a160b48b38843f0dd412e83a7001a278c58c821f03c60a1446f821d02d20a0c5dd8abd1496253a669c66512612eee41d8b398cca21424f1c375134209740b48219170e0a3c46f89e31775087612e821906ea00344d0816905ae2e1c147821d02ca2ce264acc5b112d319e32b888c95f70cbc32b8afb12692c861e98b2113bd1b8e371811e96f70dd44d08abd050a15d42cc80130896269c12e8375001a26840098b1105060adc66b89610a8d2af61ba800d04ba0864141828f05ae300c55e88df1496097446f8cf2957b07f412e821906ea0a3c00682d718062dec14188f918ce2364679834113b6281c0608c93128e14242a348f984ba08641ba828f001a268400989a711f22af2633cc6718060dd412e828303ca003410c828f05ae16240fe834113b60aa433282f3112203046698a0907c2116c2848c9499a71da43758a6b01a205c42848cd698cf0a0c12e800d04320dd414782d719a5292e332865711b90aae32d895c8507300c1ba825d0432003c155893312a2340c556828b10a60774445828302ca292c4af83271152187c2d0832f1152204408680e118b629ac48686e10dce08144bb8b6112ae27a42bb893f07f217ae2638d08850709741ba82191a060a2c44581e5155a214c4ad895111b60b342f582ab04ba0dd410c8d030516077414188df1673278c2ba428386ea09741418341001a001c4d082ab0432340c145888b03ba079455688531982254449985a11152343c2cc89e30bca004c5038961089606fc05b89491022063c6158b39127d0a0e1ba825d13420aac10c8d03155a214c14581dd03ca16846338b110026166414188df1a190a0e46d828312b5319e1ba825d06820864681828b03ba0794556800d000e0aac2d0800f02e2)))) (q (q (q (ReplayFast.packedGroup 6 0x313c4e783210c12182c6868c6313fa16346ba805d1a162d040708c5b09a6303c5418ab51ab2250a685c4ab02260d2c1ab87c1073a0d0c50289b9097a198c64c4c4f90a6042c48643219ada243a121c18f139e044c19982431b02315c2ed89e71926313a121cd6d0642243a0c7c18f139e18243058329065a346467f8d151a722a4c10d8d7916761ba43a089231a76199469485db154615e4121897093cf342c41d46cb992635944a4418f9af6063c1db8327053a34fc6a18d8519fe35dc694862519520384494418f9af6044c1998d810bb6361c6bd8d73031e313c08983330d96354c42846cb8c16279c20289fd0b1a15dc1668d751682081c02e8b3b0d9608f24f3c9e70cca24c449e80e1098e2ad42748503105a362418e83af0aea15dc326804d12c215026c4c651161e17946bfc96115f1279e30587e912b6254449f8933021624342c482cd03e6131c0708b7713ce2b7c1f0804f040e109c2ba84750906178455f8c9f1225313e089833311a625243328d83128d063e08983331af60d2c23c8cf51afe237c1d48343193e19445878145019a176c2f285e1014a313c133818f1b0f34fc685cd0b11b1063e1b1818f18120fcc4894d739af635cc193829d19fe198c6948d85953222c40268405145e25c26b9c1130a621ad46bd83331afe35cc6498d838bb636062ba831d0ca135fe1a5847919ea0ea41a18d7d8ca605240a2852a9af7273c304860b12be250442a8953126a35b431284c703e6038448788ab061232a419386e912ba237454687410cce2ad4396894b09d20f844e38bfb0336013c5414d799252189444e410b821625426bbcd0d19fd342e46d88cf1a1623526bac907121a342c4804d7391b6233c07084f7156935c646c8d6f8cc6236a4eec99713ba248a6b6c85512a6316c49a4d679362248a5ddc6090c1624ac5dd8d669ad719946994c6398c621426b4c665121535466ae8d511a61359e49589231285359633289469ac7188c4844d618cce24ca6afc9450c4622820eec1dd0445357649786211251356e1038aa29ab3066c2748b2c968324b45a089009aaf255c31188a89aab2274311892e9aa71994429492389a6248a6a8cd3d18b634b26a7c04d0a3a28146a6c64f04fa2afa6a5c623106d35262d5821e9a8f253431188a29a5735141938d259a4a34aa6a2c8d10c42235a5a0c05d0c0e182c0f9830513ce1b9c2f98b409a8723541938d389a83234c19388a09a7f20ec42483270c4a20da697c6671a5d34f64848621120534ee44b8625120534e64518625127134de69a88410afe213a69ac58b0b022422699c9550c4224f2698c84f0c422122697c9450c4224da696c9390c422532692c6231a4934ae4528625127534a645386251279349e453862312a9348e691893e9a4b188444f4d238c42255a579cac715e620ca626cc4d0971348633388dc85e7257c333894a82d30bcc0b442ab85e60aaa0f1c2f303c52e1e1798b8687bf0bcc1ef497185e625c25c1c2f3170528ce1798a3280130bcc004401185e600423b2c2f30ec90b5e17982d68f270bcc3c9401385e6004a4edc2f313b52afe1798abe95c70bcc5714a0785e6281a4fcc2f313f12ba61798ae896330bcc58c4a2f85e628ba4d7c2f3135d267e179899e93df0bcc4f7478d85e61e324efc2f313bd029617980a492c30bcc4b04d1d82fe28ea4bdc97b0609247e179832d0652348400280030116247c68e8b3c9a430bcc0b4876f0016301c0a38347140e09843c882e1141e148c55985c49a3f30fc6494d1d8a46194c32783ad140e04341708067146e130268dc95706c6235a48fc5e104c2247c2ba4c11982222a268cccff06c6345268bc8910c46235a68ac8910c4a2342689c25907693446436836b12bd343641b88a711462274685c0e119512c46046828b1622340601a817099ff22a4312893e977327cc46d836b10b511e63e08bb9069a236a0c7c36310a6063c49943f380d20fcc23c842699eb3234417836310392a36546895e99e7134c59d89b11245321e32c8956939f273c30f8c87106e0cb44488cb18cb622a2643c9cf0c36321c194884e94ef134c53b4c87865232c430e89cf190e18243058851108e0c84420805509a62134193892310761d0c1b186eb167533be26884d3120932c630e89cf190e0c841948c638be2182430388471082214c42684d318c620fc53bc92307ca29da643c3291091300e10386e70d0208ea4e7c61b139e300c497894d01c232a44ab4c03939e300c32b8932980703844e7861d0c3e300c6438ca912720c844514ca98c0e182c0f985890b5625ec1844c87927e0c844544c0381c2273c2f886070c16163460181f318b60c2437389770aba16ac4864c03939e296e32b895094ab141c62f49cf939e187430d8a5b11ae234452a88ce977726c459d4a5591b2236c46a80e10456044c304860b03e6316c18488c90dd229543a08bcd11a5296e30f861b14b60c9c4524a5b8c3e1874304832714b52c860f986090c16038462d8309121a2414374874117992bee481892918b624e252dc22b0226227c453889d01c2296c2018a5513d215cc45080f1000e134467a4aad98b624224fec94f13fa242a501c5890ab9273e32d8a028643273c19089e894ab100c6374a038c3a280c49f4a4b94be157a501c65f140301544ad49fd98b624c24f3c60b19de) (ReplayFast.packedGroup 6 0x78e0a78331020b1fdc31288068183063c4fa80c1085a04140f18d471a6e07cc30383e51aa9078e6b18896820b063c54980c193ea0d3441d88c9018223542c581f3142e233a060c34d0c36063c06088d90bb615d467a8bb908f2302c0f1822281830ccc0608cf5177211e40f18d6f11a6070428e81050a8a2cb4327876f0892141c2f08008869b27d430d818f01820d346088c9910a621442ed88b3141532660608c991962176c459892b128624141f2858b03e6181a658c90b0b1a2bfc4a7860707ca24c264cc0c118af199c5004c119aa60d344fa8665182128c6004801100261d2a3c7c78f18bd0f7e00483de869b186c0c780c106c628041b1833301820d343e087e919ea28c44a4851d140a070c2a2864f140e2cb423e85e10a0e244a518c5f1192527d630d818f066603044fa8d171aae199469386671abe14742408a3109752a4e68b83631aad27d630d818f066603042018573097a001c0958446818303046928d1519fe19945518d288183349468a80c1080a2a64694866519fd030668a804b1a4a33fc3328d29181622c41118971014a001c05c80c1084e330412146b385d206fc359460b8bf603042fe418f8652186c0a78c571932182c0c787fa8c171474084c1090975063e658814f0c161fc440689f510162c1c54983050dce2b0c0c78406996314740a78ab306562a4c3fd4c99829e32c41958c989963053c654861b065632c2664c4e90a8d32c66c18a9298af053c62b8ca89933201c310880c98af0cac0a78811029e333250bc3e50c0f181c3058a1696b3199c4084a9580de0292549c14f19310fc61f883ff0e1a1c3a30dcc57029e32bc198861a8c3b1994453461b829e32bc30e861b19922a4c54a885511562a344af8953126a07cc4cc86650dce25744bb8b59121e100c24089e90256109254accc90c3e32c230dca950c36187c4524cc991ba187c4484a9385e6187c33088a08c3b2a4c30f861d113d32be409861f0fed32a619587fa9933294c4084b598c0e162c5ac4c6381ce1dba62bc14f0656336a608c6070c1624cc4a8890d03e60f942c58a1693eb27d43fd4bc58b6e19f25ddc5230ca52d0650980a4916f24fc1ab88b6956b24cc1ab88b4953b233c1b18932915f0d3445749cf92f215823c9c1490c111c9e1d4832286ab0d5441746cb8012004400987548c13004400480130f09172e008801300121d3a2bcc40315310b1e177848514d909f62ed88b28487176c2fd414f84860cb4163814f04fa101c55a8ac30af110b66a5884e84fb090c163814f0af210b453b8a050a3a27e425c864f0906172c13e442d885a090c0a784091aba34b46988a2d01c232a469945798486053c2bc8a770c120c9c6af4609885a090c163814f0c12182c36580e109a213dc5e68a8f0e860d2c1b683570dd61f04184839d02ca1ffc57986510b3a09645c18ae90a591b2e1938d548af3090c1db814f1a5510b6121814f064e355a163c243029e273c4ac8623064e22aa121c14f058e101c304860b0af21b2c1218ac31a8a34f46ae8d2d06c633ca121c6cb058e090c0a787930652345a163c243029e181430582c714ee15e4365842d0652355468b866706c62cec4b4879f1abe12044598a050a3a14fc2a284e903161c9c6578642885b0b1c2bc8a77029e2a745618a050a3a10b254ec6cb153a2c8633282b88d97090c0a783291aad15e6121814f139e2564311832911550b1e121814f06523492121c14f04861b2c2038ab515861b2c16385790f2620ec4678b2111a91e4e1b186670f252ad60a78d508d971b2c16382430af2053c089860906660c3c62b8a7713ce121455a883b119e235446b8d410252038439f8bcc956b15e40a7860b06c6199c49589431096251459d81290dcd29de024804d0979279e55f86530ca214a448fc5df01491b2e1638579029e044c2048d4518de34ba2bcc14f00aa348a163c9e70486053c36582c7140a2b0c28e804d085b12ec3278195056e09f405242c7858e053c6b542c7829e348c6ab8c931292353c5614243829e273c305895f12b221544a9893511ba2a3419082430cce2cec4a586e7031f1204094414f829e0cb40c74243939e09064af88dd043719944ae418f829e063c08986090652090c10d83cb058e176c02a88b10aea22cc2bc865114660ecc120808f085a1e4c3338a76885b0d2c67a836306d6247c42d42c78226063c0a783290796182430582c7085a233c46a8cf3119110b621686090c16334c59d86e90e8219944a78923121529de4678c0f11211e4e5dd8904885b18243058951126633cc48642c78226063c0a783290796182430382c706c6233c46a88d9119216ac2c38a76858f053c1948c1119ea044c0c783cb0486182430387e912a2236c499895b121a0d344f980e10b0e248c1f287c10e861cfc375897714d2156c0f285a1058e28146648a068797100c4f485770972065c0868245000a111a121c14f031e273c304860b12be254c49a88dd151a199c59d894b0dd21d044918665121e257420184810aee0914212414f831e12ac4e781130c0a182c121832718f20c8414e8c4f156a2a642ed88b1009a15d4459864f0ca228bc052842d0446326429183c707960e7430085fd011e003c00387c1029e02d42d08af101da0d5c0b5879315e60c144b4879f0c8613dc5e24ab58226063c121832718f2)) (q (ReplayFast.packedGroup 6 0x35de00580030eed35d618a8317042a084c51245ed83de17b26b9c6150ac135be14083489adb07cc1864d6b90ce05a4516874e9acf195c44442c9859221426b2c8831ac7199c4454d5f891a359c35f4d5d928624ac62d888296d307cc2c58b691ab307cc5144a6394c60c322ddc4c11372139a2d4c5bb0b521cc25d1c6850d9e2e8c0904d57811a35126a5c0851a962aea399c67f0e6611ca6aac6671141350e333888290ef170c30144b390ee2d742594d3f84162fc25d2c47b0b862e92549c2c105962a4a324c99911de2bba1c3c64901820e1c32d893299ef152467b8a449a670114021856a9a5f16d42ad4d2b91de29aa68bc4e9179d33f6241842489bf123c26f4083885e020a553c0c1154d311e01f8c46919b18844664b2f8c462cba27cc4c309f132663128c988107026404144cf8b16133a67cc62519f11c1e1af870699cf0dd46a14c478152311a5dfc3db177d23362bf88cc99bb05a467e49bf818226fa613c625184d23c606088f0999b0dd469f4bc985f62f22597c581165d32be3128cae8d8318943604a8583e62a1263cc0c119cd041e2c2810698c318846304b4d81822d320efc35703bd30960608c2498cb0dd46994c058c4234ba528c07118f11e8631087a0945b0dd466649f5865a28b23e8c0c10fa11e76060879c8cbf184c2534607876e27d2256c4c512ea26c45284387870e196c4a843878c0e12b432f83310a62196c4088631091a131c44580e1065222a41c382f518ca03ec5328bd719f23014377854b19b93316124806d1989319617a838718ca2f5a66ec9730a09319617a80e1098e03ec5328c050dde25cc68b4c4f833e34aa4f9c2f51675278e068862f898a2942256c607076e197c32d88530fd218bc4088631095619244f1848118de0ccc1fc840912a208840f984ad0d7e1d143e0834b13e633d4506896116323192256c4c7091a1b8437482050e8212b444d82858a1e0a124f1c6490cb618bc62788108c93196c445463180aa24fa317c65b10a6181c32f888b0c92120402a85f1076e25446aa84090aca18bc1af8cf513ea278c0e189c70a8a138428489128c5f0cac45483870902015449f87e9124223dc3f389990dc225a44c089bb0e121e743e88207041a040462c85750b9a17744d789c70a8a1384287891314da192c21d8509057618bc31889bd105e06a41e246498cb6254432d865f10a6222c486832b11520e1c02a8405127e0edc2c583e519ba27cc67a89f502d219242b989568c930e1c262864917d133760f989991a1a1b842a4898112ae33743ce4d55890210742128131193a2b3c4e34d518a0e29b26a7cce51145352e19e81669a8f0f541ed855a9a8b25840b64d4382d205c40b5808b028e1d7269fc1471a6605aa69ec05d047934ee26a89129a67141c2848ccc8cbf196c32f895a9a6310244e54d2f891a13142354c618afe3182696c0cb06912d7e2a4858116bd34ae0d5869a9a4f2adc5ae8120988f0064623473787b60f542b088ec8d1f0ac42f740bb888e0fdc03980bb0839198634787368c0f19843034d238f1a0ba45074707858207ac1e2870706193486247849102811b6e36d82d09a330fa42544aab92ca2aaa68bc60f0c5e14121ecc3d907aa238439687fc887f10fc22285629a2b16cc4af8d211295303616582bd17652f2606b8c0d179134364f081fc9a172adc38b83fe82b7056c1a44cff82d21dba10bc4bf125107560ea821693ef03941f689f719e533ee07283ed19e626c42544cf381ca2ff25e4c0d7179133ae16a86aa99b70d7c4d44cd384c200220a6c341029a0d1a275c58707ca33ac20841918e7212820a6c1910299050e0a18154899f133c275464983e60bd41088aef0b02152437786f112ca1d843508a6b0c92126c34c4ccd828e33a40084b2f84222cba658c21108652cb60fa8b2c995f08443d04cad81c625d2631c0e918c5326618a831701fe25f2596c3ed0abd2a9e3168b2c8443088455345b38b66181c4694b2d85ee2cb24bdc6110c1a25ea2d9c6610b6531e62428424836705140d94c118a9216045ee4bbd91020d844124bad81d2039c3c246498c1a19242b44b2d983628a2580c87f110a03be1f280ee92d719844b549d992ca25cc4ec4ad9855a33ea0d9c1b302cd07860f08ad88967010402284b2874f0d7c1d34a95808e2a520f0c32303c20d0256cc32306820ab411244f989f2038c56c4a93977a0952529c041008a2adc3e944eb87ca1d844b981f309d5285e4f9888b06ca215a505c83506c6214a457c8af0eb913ae2af8a0b169e152c2a684ea94170f943b089731602293a4facbe508f2222a303c65b129116ce32c88da885b039c074877a869b0d8418640c7975a031a0c6c193031a059a067c147019d017e20a8a1f00bd053e0a7865283c70024009834c8397121457341b98a5219520a7c529014901f62d9807d04e504160e581b901490306060832f029e0414193842c820b0cbc0a78811065a2c1c3f88327020a202c0f18c79053a29dc402880107ca162c303834b06ae0dac1b687c10fe61fbc1ce89d71706194c0c9876507a504160a783270209186e656881283c7053c1978327195d063e291864e8183063c0a780c103c60cc4216c7f70c4620320f1c0c1029e078c19887fa83c703040c7861b0662078c0a788110cce202428e864f0bb6294a1a6c0110eed) (ReplayFast.packedGroup 6 0x252c1db8a8d0542127c15cc0e1070e044c4a9832910aa0c846b6848118de100c373812912b10a861c38025111a199c4a580e1076e2a3408988ab07060e1417a89f30dd21b9c356874112ee19944ae83c11506047c07882a104560cca150c04f12a603843f6892510aa12ec28b851f14660584671858f05420ae42548cfb07ca018a15cc4ef09fe2eca150c7ed014e0164052890f0bb22c5a0b0c47b0c0616842e1845110da2fec0fb890f07ca30ec4914025804a0dec15c848d098e0584060866701c20d8c48b87d707760a84316837f0d7e0bdc60d86e10dd22a3c102874109de13fc4ea8665128e194c328850f0bb62884622894501ea0fec2a78679176206ac00f42a18cca00940b0866711720a8407080c10572131c24684ab06f6251c32986510a1e176c19483c1182e03c43938ad911d6064c272852a8573199401282a102c2199c49b87d906c60dec15c86510bb6175c32989e7128a148c304832910960a546c681eb0e8a1b9c4bb8c1112850a5623f82e910ed08966ae890482c3350c012c2a106f6327c1e086650aa20d8c07080c10ca6194428785210e0212342638c1701e2009414a837f0f821c9c5878329014a0e5456c822505f223ac00784310bae27040b0885112c22be44fe43958bb615c4428839515fe298a1cac04f00ba33f448542f98a4202941948ad9044a23ac0078013138214244b08394804b0dec150855106c6199438086530a1e030407083c1098e123460b80f502260be41dd8a75140a0c3c1c383f11b2a1d343a386eb12e61d1459d86bf004a12921f8c37b054215441b186650e02194c28780c101c20f04263848d182e03d407883bb14ea14841c38a3b0c5a1afc17b8c1b0dc21ba45418a8f003e08143a084ef09fe2efc62284a513fe10341f84a3b861e0dec3e08a3b0e4e029c587874998160292380ca05127a0ca43a443d788c236521cac47d0a8d0be606083d7185e0f62012c2f9072a0094000870094eb131c2558a5316ba2daa1ddc183077508660bb8218931b18bc6168c048e93281432885db0812044c302cc6f1b4d15461bd840e874b1eec1a5836717ca285c46f8817074a1e345858169010a301c26a896110fa1d74284847d19ce00dc014845b04f6030a207c6651112021e64f87bb022628143298651123e220428785db0bae131c443840910fa1884043881701b6140c61883fb10f20d465288c6e810f281444084c70f76247c0a88509038e271c43c8c050e8e1d243b0869d010e16844cb8884810f19442ed8887140a22041fd87bb123e327c2eb887d102e021c28484871b36116c41a83e10b0a2eba150c37b05420d441be886f1aaa0bdc33288a71b1e123456642a1877a19941508d55070a0e0c1db811306f60ae433383c10ca6194444187d90b9a175c2ef85db05ea27cc4a286e11302081459b89370a4614a430480a508fe029c20784d3120a0fcc19984b300e23304213440f8fae245c33d871b13e61ba435686e10ed60bd407080c11506047c18880f3081e184c2a8801f14e9103e2b78569081e0ff2150c66505410eee0bb817f182d0a863e083bb05421844302860f0c5218ac6d2837b0ca6194464f850f0bae2b344c6843b10fa0f7c1e080e1098e3672566ca050ca2176c20485d70ca6143c64f886f1b1e1dd44528b3b098e11ec37086e9040a1d04602872d159a225a4c6c37b0ca6143c5028383070a368c6cc898d0f0e1d3437586f513e6290c43d8d88931b24546c942a18f820eec1508da48f3303844f984c708b303ec37142a186f61f0450283bb0226194c328850f0bb61024150845909a6131c6c789031b4611a66d48c6e85430dec50286510bb610242eb86530a42327c1df811305460a841c1886f0f7e363c3ba88a501c211ec23484b318de225c63088a2896728cc30144698b42170c42c88a303ee11a43a2445986f61f0450286510bb63494329850f07820eec1c3845910de22643de87bf1b1e038448f848d182e029c68e445986f6281432885db1a4a10242eb85cd0ca614842878c9f02260e146cf891f08b231bc6d3848d01f61e1c60b874901c21a844438835165e221222cc487014e1e646928d9f146628442d0864309de13fc2818459091a03ec3c384b3182e1d1c07080d501be21ec43a888713fe2fb434d445991020f7c41280e105ea11640e3898d15050eee1bd83bb06ce0d941b188890f76205c4378a05123e071c66888810ca2327c287848d098e03ec31285d710fa305c2848d869b53294448f4da791022bee57d88489b4b0dec44488a7140a0384668893d12ea143c37082050f0d368e0058003001a1eec3aa8da181c21e1c61489749b3f002c001800d0f761d54070848d1b3b03ec60b4d9b8ca6148448f8a3314213666053891e8f331e8c3758799040a1e1c4f9888099db160460881ef19da1da26cbc9610a1226226cac45f188a245248fc6530ca2148448f49c189ca27026c9c8e50fa626f26c8caaf0ca1363e502889e9b1b218c502886089bf18ac27784de9b17143c3c34d8990ea26f26c3c0d101c2205c673885686072efc2af42518606094450d4d85890e231a0f3cbb5177e157c0f3855a82df05bc0b5808513dd30061b38c00869f0d941a74c1b85ee306c4c7426582d21d3a0b0c507002609941a0816106912fb65f68698976b13bc5da434d81c60d326bdc4550a19))) (q (q (ReplayFast.packedGroup 6 0x1b843738849014e26044bb84b31aea16840fc83ed0ac105f649c86c1114501d6445889b1aca16ec1db81130f7601d42ed8a99116210142408ae71b0228cc19940758b762204043801f070e044c20488870602036c40b817d10de0ca4637807482fb14c4089817d0f820c4c637883519ca21e2189c7bb140e071c24383ab075a12cc4b385990c9a365c1894301910e16ec20488851102131c089830110de0fc41948c6f106a21e41fd862f07ca017439d43f18b020ca441a4301910a16ec44084c7010e21d443d87bb0f7214c400f8387082a05f418088170f82143c50383ab1782365c0e3831387e221f2180c62501f6131c246801f0f0e2f5c60b874d0e8e0c0417f86f512e6128c1898215189d16ee36685bb050e16ec44586cd003e1474382870715c22434194810b10a51c1e28e84bb0092147429884ab00f2353456147058a3a222c4548c2501e212ea380c0a5140e32d2366c5f1140216ee2dd8b210b76007c28e8a05097603c418f889b01c223c430e45bb803e16ec36686530cce220c07084bb01e223c418f88a08d9b1b3436485290cce220c3ec89450e0222844f387050b4216dc4318b19065232ec207470581c20ca44258b6112f235b2380c6c90d9a199c4a28549110603043ec87d7122e23a429485f1003e27cc17a86490dc225a442589810f3e28cc0d58cef0c761b6c05280a7090a32ec0388d75084e005c66046db8bbe19442fe83ab0b4232e231dc63b092a1a220d5c9f30dce25dc370898105ea1524060801f0db606ac6ba81f907da33ec31f85608db7007c4f986e113021e7410a820712d21c2437389770c92309407b82f50a9203840608a83078a013c056824b1aea1b6c0f283ed0b6e1582366c01f0bb615d43288207063a35946aa89f311de1e72364c667128516ee089851d04fa22cc50285df0976065402480a51586121c203854513b602dc18f842714220434228800507ed0f8e1f188a08b2f1d4449d43e387c6220a27ac6a912e612c606d8c9a88e3029455f85e50ca1105e55f891e882b123407d8c1e881f250c4828c5b10950f8e3608936877f07dc52e42fb89ea3462146c7750d821b2a134c2f505ee223a129c50f17ad07c629185ba8317062c1d941d98c5a306a08ac3bf1782172a07cc05d01c2030400f83c516de29343838a83057a07640f886a70d521ab4308861505ee0bec339820512e627643e086d307ae19d4277863f0752094c39586510b9a165a03ac5f10a62007c40b87bb10f61ee443c88351102221c20784d300ba12342c283fb0c420ebc1d48abf12c2029c2438075022a0f1436487050e12083c1028721096203e41f1411587f6161402e84d30a620e1c0cf826912e60454107823d0d8a1b3410287230e01045631083fb091a134c1f1867b0e3a1d5c1028c05096211c408a84d884d31614363871f047a083c1f14075814e188443c83fb091a134c41a887510f6044c15d82bd0582215c0428ae5018601d40158007002e09a414685a1110a2c044668d3f09610f8e20a841707c61cca4f6c61d003e226c36088fd8cca24f244dc665111121de31486888ea713a444d4751910e1b04452421b8a3a12ac52a821b11651b2636483c48e03066c246862107f6301425884170a1e04542368bcf09d2150a0bec62502f9153e5228bf716a905f631684c7091a12ac07d82fd062e2f5c67c86ef0de611841ed86f912e61c9419b833914a605f2251cb5b17110fc6283898882fb136c0be859503b611c43a98b5b0ea10f7e632816c877f14245ce421b8bae0f7a00fc387003e086c4af43bd85ee2a3a10dc3bd06f6007c2a7821b01c203041f888a9094612341e083bf0ca61544287895b182e03c4194832310a6081c38086e70d02314c4a847818906151a380cd6d12a1154606086530ca2143c2e685db182e255c07883230652081c42989511ada15242c08bfe8947007c1bd84a28a9f1344263807887e3086c1bd801f07e2128e03c893f00aa324a1f8c9f30dc208144c082f5166d0eee45c837d11410e562ce82b10a590dfe24784a285f32dfc5d542a18b1207bc11c421b803e222a0adc82f0a12252203cc93f140a2522012c6691105007e1c383b7004a1fac492888d01822a3433380e1129601e4316837d0d7e0bdc45586e90d5a1d04332895d0572250424684c7179e306c33a84ef0782007c08f80f5177e254a03cc025076e01e424f8387004a056c45584c7091a22341db866712960384546832910aa0f044a983211ada07cc24086e914c61d040278ab10e59056e1c38025111a03041db80e1091a131c1dd8667151a24943f5838305ea27cc07d8a8f0dc21ba427782050d5a1e1c08f8471035623f203cc025070e22341db88c30cce252c54689410542134c03c82b9043501e60128387121e2234333894b06f60edc4a080e1151a24943f5811311560e0c1c289f30dc21b9c3b586d912ee19944ae848112a60ccc1e5822b12b215241e083bf02b60be42c7837f00f221b417185c10c0501e62db81f704e61584137807907c209344188bfb0692091c0368245028e2fcc381437f85ea030433b80950e321e041fe85d10ade0c44545804f00c62fec00b83f685f330e467185c90a2e12ec29f89b91ade2bb20adc481086230e42d084550b8611444e3886d17f607dc13780b7049a27b40ad834085430e1c012888d0cce) (ReplayFast.packedGroup 6 0x25d203ac1f918f9007e1c3801f00ea338444640f98a322952043c51d097501e6052896105c2352a012c9ad0149007e03a834b0c0e285c600802511161fa4417801f1416042c486807907521e345868c0907e634ea03cc087003f009444580e100ea300441789510fd2181c00f832911520bd403c893f091a131c07d8a6517ae26fc377850f035e25cc4a48923179e194c48684e9075635fa03cc4ab004a01d41a58607142e300441787e900f2281c1708055050e05a43f4851d14aa06ac0be877a80f3009403a834b0c0e285c600882f18120d0403c84d503fe098468f8912804b01d4600860706960d8c40b81db004a021c1d48a0d074a13542958652810f0edc0898332804b01d46008363102e285c303834b042a0ea403a8a170c0e0d8c3dd834b1802205c10a8a0705c20eac0ed886f004a226c4b8840914a1009603a8a170c0e0d8c3dd834b1802205c10a8a0705c202141d58087111200940b487bb12c206ac3ae814707bd021e0ed840500ea0d8c43c888101f608ac4428c01102e21d43dc8a1704d6181c0438a991106221c27b80f90afe31d462a80d501be084c0fd421582d21eec603834109aa0d0c3ae825904c221f40a2808b014a0b8421a844b08a2231c0ab806683b701d41b18c01102e285c303807506c6076c44d807506c61eec6a18a07075614746cb821a83b705a43dd80750696301c502834109aa0d0c3ae888304b2098443e8145011619a405288891632170c23f80830525021e1898086835707fc0458ceb12c20a2c14982610b8a112c28488c70a861484052417d828e31946038a2d0756355a0b0c5230975019e03381ff007503e64d98bce80eb0e1c03a83b7048201d41c382f301f201d41c38113111a030407082b91282131c4a9832910aa0c846b6848118de1b8437483f9022f08143a08c45050a2f3a07cc38700ea0bcc1db8113066601d41c3801f115622343608941184a03c425d851f0a2e257c25e895313e61b844c0879d040e25a43cf86e712ee1ba43a080f305ea038406088fb0fda24943f58a33022e256420380f90a92084c240863b0c0618042d085990c86338c30786290c5610ec25383ed12dd045e3f68a33155231640528ce3090e058430180b708aa151a07cc38700ea1fb400f88ab111a1b044a08c2501e212ec28f8a3312be254c2f888fb124a1fac0d5895880eb03e40ed828701f216ec49f84c7091a076c4ad801f00ea05f44a880e1018214c41948853059a16240f98d6d0dc21ba43738969040a1d0434089770e1208fc2d183c5022e06942828a2083b7007c2dd807501f205f44a880e1018224fc3f4848d098e076c4a481af0aa20ea455f87c10d7e0bdc6af83bd0dc21ba4544890d0a6a08143a0804f090a31144ea83f90841076e3f4893f0226105c6c1840912ae076c1d487c11abe0d4448641db898e12340708551193e194c328819b034a143c2eb882f131a244c28489c71219046632986510a1e173408c417d91521b0449f40f981f22c8407c807501c203042dd817d11fa12342638a751a0608542b2832903b608141eb835b075e0ea43e0862d05ee07641de8b8b13ee152c27784ff177e1cac07a871907fe2ada1d7c4c701822c3c32986510a1e14842f28c4508e20fe46b48483083a109464e80b7159e2be21adcc5b1671085668180c101c216ec47e84c7091a0ca45a181db042a0ebc1d487c11abe07641de8d690a9213a428187e11afe20aa10ac4c7091a030432986510a1e173410a828d8cca255210ac5490231076e07086e11ada2ce20bec0f90b7627b207cc0750cce038406085bb003e03e465083e3126e245c3eb848d0d9205f41d487c10d7e0bdc0ec83bd0dc227dc2a484ef09fe08145df894501ea2ae454c417d80ea03e436486670b7624dc246801f07c6328407080c10ca6194428785cd0bb625142a48329109616046b686e1023308143b584af16e615a207cc07501c203042dd8113023203e46c1840902fa12340ed83a90f82357c0ec85490fc224241a8841683b716ec6c1840901f2044c1948c6f03b6242462d884e83b716ec6c18409022603e41948c6f0ca6143c070898d108235b437486e70e8225dc5e7863f16c105f66c1811308120ca430240f981c203042dd801f127223b448c87dd091a131c20b80f907521f0431686bf05ee07641de86e109d213bc28184ff0dee08144148337038e076c2ca878113121cac483850f180a154a07cc5bb1272131c24688ed0fb6038408986530ca2143c2ed8409129a0ca44268c6f120e01742c28c050e9a1c2c5d183c301f1046603a85bb003e0edc089817d051a046424686c10f7e08542ed88b10aea0ccc4b38748842b1efc07080c1022610242cb854903b21f041d68a07042a20dc6378c94842b121c3df84b30b4227745288896823316ec00f889f13e61b844c0879d040e2a8c2dd889f13e625a4384801f184a05f414684090b2e0854269811912060f14240841d13960aec180ccc3193908562dd801f0c9221242f8891511ca1f4c4f989690e121b844c0879d042a084c3748741184a03dc07987d503560aec51982e3078a0eb443081a5189e1f041ad86b11a42128a146c0e10226194c328850f0bb610242cb828d0d8226343df8469112d0a3632885db0b2e152464f85d7051a11ec32985210182227c48a87d511ca27cc17a8649123e)) (q (ReplayFast.packedGroup 6 0xf8e44888d910760e5453588d70dc226041eb85db0aea0f7e103865106f61e721eecaa30bb6081c2fe82bb15bd09f606888d504fa0cc4439883b03e6162c16f889114d61ba4373874112ee236c46783e518f6157c309863f094d0e5653586e712ee1a042c581f30a92149451f840d0abd0b7e43983c3119d09f6205802f07ba233c3fd88d511b221cc07680eb18b6032c41d827d069611e45dc8c65174a28b407c84d518be0d1c0cc825906520ed213ec8cf0ff623544398c5b107600bc07680c901d6134c068803711a212b4069c329112100de46c83e508161f1425d83c3097a147c448840712ea2aa43748961014a1d042438cc9095100be46a887311b200a401b80d311a62fec464802f006a1f1416f834b177211e467a80e90ff6233c62d883b072a30fc67585c10012052413e42df91b200a401b80d311a62fec46488cf05be22441e1c3291076316c65442df87ca030446d80d311a600dc0148035002e034446c87c31196231417a82df03ee07a40f9885b10760b8c198824b0ff603ac4ba84ad143a081c26986e911a21bbc18c8bc90e8203c43398729095212ec27484ff0a2e2e94395858f00110b7e06882f5061e0f9446d830b0dd21d0431788d105be184c49184a70ff6140c074881c85bf236c068830b0dce25dc014803511b206ac2b0858b0afe16842db883b11ae216c19882df0ff228dc62541ab93c20c2a069c8db119e03440d5885b10e62ee406988d50b6e07dc18683af89ee1ba44b487410f3e190c3078331179a1fea1d2c9690c1e2c7a069c8d5107614c443983d701a206ac42d80370052001c3ac88ad074a0e6419583a901d635f406943a5907600dc01480d111220ccc53580e90dd220743a083a4835700bc014803501a221cc0d58891075e14c41eb88d90ff6224446a826b09ee001c19982df0496081c1e18c27149e234446483cb04521f1404d80a11816177c16c8701049617f4456883b0b4207cc0ef43d78b6623721e1c2071122001c46c87390e862604375879d13e60dec1a5847919d608a432c89eb11b90ebe01b88d500520344074881d19ea0e943a186eb19590e9652b84f911922344198842310760fe4201852511ad06ae46c8035006e2354439853100520344194883b03e60e64468848d098629cc3a186eb154a22b4195887301a203ac18681ab0b662a320d5c7c5075206ac691439991b20cac3fd87c511aa316c4648427090a16cc4f388dc843713d410d439584d60b7c21a4365972a138a15fc2cf057e26f21adc7130e690c4e1a083950ca10b462428600859307ac17a821115ba28f215cc39919e10a8617b81f706a60c1214bc26105ae0a3a0b1c375170609640b1428191d62b6439341ab8ca2176c46b85d70ca620ec150834b03560d24140885b03d616843fd829711a906ae1a585a10ff620ec3e284e503262cf4380829511aa06ac14b42a18ca216842ed88d70bae194c3fd883b0f8a0d0c2728193167a1c0414a88d503562ee414bcb610ed21bac3a288ce850b1944327818f06f60ea428788d117f2224213ec5071a89086e06d8c1484030e1c49a801f102507ee0658ce883b70c2c3b186151405075e21784370b9106be16282a08357235442d81ef107506961be8bb6833f0b04164418d87520e5c4af838711b506060c087d08063080401a803106ee059a08ec1f3047d046e23184390ba1034e6c888ea812304340b040798cca0052033c1a5023a034400f8933108e23843e781fb04d60edc089889d035624a46bc80fb06a22a7464780dd01a60bd441180670f8218b41be8c210dde1bcc4b286f90e4a07f419b833903ae01e40cf811b062619c203cc37d18421bbc4b281fd05ea18b437c833703ae19cc369866f0dba0ce44c18665052e09541688429012219c2033c01f12660d441db8a9d06ea007c494818d18421bbc3338965125607f40f2806707560eb403c80971391019e0338652831b0dd40b4837b19a2301c3ad808b00ce06bc0c6852a835f2c4c682406782d20dd4603875b03fe022c6758c9f0a42019c4e441ab803e0474499884703f6044c1a88c8f104612ac3338665125624c4171827d04362c6c2408d5080cf022c0ff82e1141e019c55d84510f2d047608e81a5803e0ae208ec01f076e24cc1a88a9d113a0a14494811d035e132c0ed411d83f6007c423893306a222741db8a9d050a24a407d8c790f8225d4370898118420dec37486ad125633443288521034a076c08e84cd009e199448089310bb634c20d2c01f03360694411837502d2301c3ad800303fe022c67589c905c236140d54285803e0d44333889d050a24aa1a8c01f10fd0c8637189748627137426d84ae85e7283c38041fb803e07ec15cc329108d07ee0fd801f050f199449941fb803e24cc0fd8667003e217c499801f104622741b2887f126203644ba86e113020bd400f82b9050e29941bd86510bb624ba13ec27d12510ae606c82f5034a007c2b28287095603ec2048a971502013c48089cb12550a1e4958929050b147425d8cd101e223c210dc40712562b0c49441fb83f6007c42341fb865207ea10ac1f703f907ee0fd8213803e35820fdc01f10be2274495801f126621fc33280c105ea24c40fd892d134a1b844c0831714ca03c4043892883f7007c1bd8cd10ca2327c29085df0bae27243ca81c70a122fd20edc92908b2) (ReplayFast.packedGroup 6 0x344c1a3405985ea03041f284d301c21f0c465848d0c5e03ec5ed87390e8601644c0868518420c6408f8219054606c201cc8d900e621cc06084810ff6233c0708039065220ec63788d507f207cc067811908062344263812d061a1b8408b86e8825b23643e2834b08f233d45dc8a0d163104660f988d909021f1446b8409025204643738b1917720c32067c329107623540f988db07f2038406088d909021f1430086030b9a168404888d715ce100c11088dd11a2189c263848d019e143c6188c450e9a190452c40cf8a8a14fc4b084e919ea1cf2048c0c10a9216044c28b60807323640398873119e030424087fb0f8a224419982f50072131c46888db11aa0f2c46b8549023228cc25986010b42166404884bb010e145c46e8b3d0c4e170c42d8bb903ee28f437089690c762c7a048c48102320ccc086800519822fec20e8071096e151429f8d5103a100e646c80730666224443988cf0ff6038406084810f8a024446883cb019e331401c8a330233147c25d81890a8900e630086031982001c01c824b056a08a2067c8d901c2235446b85490182024446888db09021f145fd841d009e01b4038824704920fe406786010ee61eac2e6856f023203c418884bb025e143c46e86270c95046607088d902421a9c354898112ca1f444ba837b069611e467a8bb90682135461f87908123120407d809107c22fec20e804f07f2349a048c48d094a2f6c39c804f040a2ae44e5407390e601cc46987fb119e0f5c26888d50232235c0488329107616045bb83e108460e6420440918ff6234c46783d70232236c46c80730f8a2244199812d0bae177c0bb8a33014a12145288cbb084e10246608451000a0244004417791b205dc59e8477084a10242948c73097505de293865306f60eb40ca847902c21b04468412d81c223643e286510c9e066451985fd0c0216842428701115a11e41d78b968233236c46c8a990bb62a8c2018d81040e2344613889080e7236403983d70bb62a8c6c08245066501ce46988730ff6236446b8073090a01c441d88d511b6233c0f9812909ee038426886e70e7e299a039c11900e60ca444888d310e6013c3fd88d90f8a233c1eb88db01c2134427b812d11a204bc07889b902421a9c354898113b21f441a589f108f104be25d84bd0a52106c5a040cf91b600bc3758685131e25d409088ad19ea2ee407880cf19fd04b626880e101f62f64628411991a621cc06087fb11b21f14036806910760ccc46783d711aa13444f38abf11b623443288c51091a176c39c88d70a92160408c402f805e21ca062c0b901361214652402f91b209f446480c50ff60cac4488331107604bc093802f01a2233c22388d507f2236c53585250dd2235c3a089e911a21234096848111a6130c539412d91b209f4464812f025a00bc21383f71982113c12185471a29031646c827d119200bc3e28113018a03b407580c9019627a425d8177069611e45dc81fb180e0d1c0cc82591632029424286010c9a17ba0bbc27d1192031446a88d9005e044c07680c913d2235c2a484bb01d6233c46d80c101a21f140bb84810a2e147c0be80a5050218043018a6d0bb20ac415b82b51982151c59e8d2d06462fec0cd8ba5115a09a4027885b03b22a0c24a8a1885030b6c15382a906460cca0bec481038e271c2848a6d07ee02e45fd417784fa232446c80c5005e044c07680c90976233c46a88db01a21f1446983d709ee14a40bb88ad0eb218b45cb885b12d22c643cf86db0c8632f4052417784fa232446c80c5005e044c07680c913d212ec1eb852901961f14380848502ee0fc4448417791b20314017811301da032425d83d70a52234c46788db01a21f1418789f306660ebc2d084b2818b03141eb811304fa232401788d90f8a12040be80ed01d6032c0bb834b177231942a381c713dd05de46888cf091a131c08980eb04fa232446c80c511ba03443e288cb11aa05dc4488329107631bc0f98409061a088437489610e821d4c4e34177891a131c089830f05ea26d43cc86c1066627dc0558177071e08ac031417d91a2236413e88c901a222b423c88cf05ee1204263848d172e0ef437484e90e82151c396819b07c22a0c0278bfa818b234408980c1005e03443e188cb118a235446d88cf01da131c24680c505be05f4456847905ee076454789f70a9615344b6417d84fa232446c8481005e03b406580c911a2233c24680eb01a21f1407c828111220ccc17a8a131afe32243e2834b02fa2ee2140c3291b060a0216fc02f0226236407680cb0192233c26388db0182034446982df09ee31442878c310e721d0c1fc82050dd62a643c3898f112222b41f8c32905010b7e1eb88cf11a60b7c62888da85bf1ce43a189810dd60b7c329837b075230f21f1cb630c5d09f613e88d485bf236c4c788ac84fb0b7c439889104fa234c205802f01a223643e283e307e2235c20383f3081a234419888cf01da03ac06480cb098214a42918a3305ea236c27b8a4f0e861cfc375897712ea0c244cb834b08f22ee40f285a1068e29243c8440d8afe152417a827d11a6034426488cf11b60f9453c84ad0c7a1e2a1f9c27d07ad0fc613e83d711b209f406883e31122234c20587c50bb60fc4202818f119e0fcc2948a330bfa023c46d85a1167a170442d8bb903ee0ebc53743f3956623621f8ca9911b1))))) (q (q (q (ReplayFast.packedGroup 6 0x28e4ab892f110e028c45e82f7129a0c8c42781f3056a235c060891b06ae18b427b83050dc21ba44b489810d5a1d043cf86430b6a169419388a5065e1b9440684d101c20e2c0d682f881470ad446b832f0646213c05181c592122534443880d18b624ba051c2b511ae028c1b9827d04c60ad446b87e1014607144ef837304fa0b741e982f30c0617f423b82b10b9605241a242f392ae028c15a88d70fc20bcc2e485cb0292058a179c2b511ae0b7404785df0cb2256213ec2b511ae028c3f08b8315d20bca0e2c7e101360bbc0e2848515d23292051c2b511ae20ac051834b06e2255c433894d0b6e13f4443894d0646213c15a88d7064e0cbc452880d1332036437489690e821e7c321892f09a229c2051c2b511ae1f8405182ef190e01644ac40a385e60c8c15a88d70a620e741e987e100b205941a180a3196e194432980b30b3a13944e0852b001e3244133827d05250c8e15a8321865a235a179cc8712b1053e4fc814e85bf021404589df180e1d3a147cb8302c609640ac828e85b70bdc19d42cf92b21f84198884f048a0dd43598058856b199c4ab42a790ce0dd43f0808b010a02346b58a0709a90a8e1bd831683db0b140f642818c4e0a045028958850b138428642818c5a189c45e839d12b109f62e085c31776172a13bc765014a02142cd89aa84970e1c4ac424986ea058c0b64247870e019c4ac424590ce25644a681ef110e285c4ab832b125e16dc45281fd0dce25a44bb879f0cce251409583e10ac2183432184e90a06271c0e1882a825712045fd841d0256021c204422d8b56161c2ad416b88f22ee40b48c6306ea05a40b8816b0116051c3b741978b0e00ba07ac4b9146a148c68a406381ea342a019c03308a60fda00ec0fb01c20bd406087390e86260410286eb0d0a308418c8ab70612048408f8219054622fc00e80ab00c602541fd86c3032d08a60f582c506162734139420f841e304209cc6330672286c09b8139166908861fd854e841f16dc357420b997e24ca081c319062a05fc08141fb933e2be20ecc269060907563e287bb06c61fa20e8c1d116060d520e8c88b06ba205a0dfc5b904e6110c2b1413d858206fc00f82a10dce25dc34086e10ed625a41a981f705ee03042a48581043e337c2af8d33023a2f1c5d3823908820f5402b820f041619ac1f7870f0e221c4c38687150ba2159c22f83fd0cfe313c5f88513070204f40c241bf80ba2da20cbc22d03a90656167823c806f1524108803683131d04254417d8b9a17d2097c54907ca162c5258a3e825b16143d08a910475046617e838b08c9045e06f8ac081f311dc61c40cf8b0a34f201bc6190dea0c62017c8d511b600dc439833110760cac44880cf022e26644b4879f0dce1a0437081f301f2237446c87c50c4e0464456802f0576290446b88cf025e207428186430b6e216c58c81bb025a15140c9819902ef0d0c13b8348825b0aec240812c825f00dc198883b10e60cac44880cf022e2664373868103e600bc15d8a4111ae1b8407c88dd0c4e046445689690f3e23640e1812f09d214242838643167a16dc5ba885a825f236401b8331107621cc1958891019e045c4cc86e70d0207cc15d8a4111ae271c2a3812d919217e42c58b7c805f03e446e8627006e21cc198883b065622440678117133225a43cf86e712ee1b8446c812d103a070c017885b0b6e190c27488cf138e23242c583e518f504b607c88dd0c4e00dc439833110760cac44880cf022e26644b4879f0dd21d0417a88d9119e07cc07185030c86168430184811192162c1f2865f035504664dd898101f22374067803710e60304198883b0656224446c87c5071a174c2198aef01e2081c46b85750b9a17742bb864b135e04b2017c9bb130203e446e80cf006e21cc060833110760cac448802f11b2070c08c88ad071a174c2198aef01e2081c46b85750b9a15dc325812d8a1e12ec2a28481080904660b48375199a1dbc04581710a12141c3c88b86822f21cc01788d90f8a0d2c23c8cf5177205a40e18ccd0ede022c0b881670a12141c0a28b3d0f222c642e0828e81f3033c01b833110760cac448887311b21f1446a81170dc226641a5847919ea2ee402c80f905d2121c14a8ae51679033e01b833110760cac448887311b2345446a80cf13321b8408bc9810ed6045c328837b15de1e746ad88d6822f17342ed8b2f11ad01ce1ba8072819f3454439802f11b21f141a5847919ea2ee4039c059037e2a8414a80850a1605240b34059940e1c04329803983260d0a01bc7fb007200dc46988c911b21f1446788db11aa21cc07084f718b60f5c527883b0e721d0c39f8329130208143758977112225d453482f5069611e467a8bb903ca2cdc1718c3f11a2016446b8407132e12e42d0852905e501662ed8b75050a2cf201bc03911921fec01788d90f8a233c46d88d510e60f0c1998059080a101c5548037069611e467a8bb912c205a41718b75199a1dbc21a808b0b8605c42838b3c806f0f0c44883e509a603843e289f30dd21d0425484e90a06207401b8961096e150202cc3c311220bd406083e50ff6134c07088db0a621f0c4658059095a28744f988d10dde1aa437484bd0e8203c42548c2506420c64090850304320a8c05581b080b30f0c44885310ff60d2c23c8c8d177201644688ac3097a12e44dc81970686) (q (ReplayFast.packedGroup 6 0x133c3b68cae809700340058003012e027c04e89c90bd20134023875d0e96316c0fd404984ca0034005800300920cbc3bb85e90096021c233404b80920cbc001804b009a02ea024c003001a002c2f4804d008e01240fdc44708cd0126006800b00061dbc02480150cca1dea024c00d0016000c3b783870e0601243aa804d075e07ec3a543dd8aca1a3a062c56501890c4e2b2831280570f7401544079b0200aa0f0c56503c1100e2b28d368397072c0154243848600aa1f9c57900550fc657b802a87af15945b6429d853a00aa1e8c97100550f2e595802a8787316401543bd916200aa1d7ca9900550e662b9802a87032f2c015437f95fa00aa1aecb7d00550d565a9802a86772d44015432995ce00aa191caa300550c864f4802a85f315c401542f3880600aa174c5dd00550b762f2802a859f178401542b58baa00aa113c565044d0ac62b2852c850b15ec01542818aea00aa125c577005507562ed802a8367159420440f98aca17ba051c565080d012e00680030016012c07c82650f6606cc051828081f30034001800b0fca0ac414280a3801a0cbc6bb81d504961f2a025c04b0896114402680470146107c3e540a3813e027404b89c901f2099405140f98f5e0034001800b0f0a09943d981d50f960cbc07c41d58096112c228804d008e107a07cc00d0006002c3b783870e0603e40ea86690fc9012e025828584ca1eca025c04b0fca00340058003050a0ac63b7828d8cca1fa2142c28d0fba027c04e80971392012c3f2858904961f2c0238a770faa0a142638475084e1eec1f08b76850b019453b87d5001a000c00582850f090a9e1ce865084971eec04f809d012e1f7462d89c88097012c13287b301f2092a142cc2b0f750996006800300160cb413282818ede0e1c3f640f98b161f72025c09f013a025c4e4804d009603e42bb87e081f30a043f683870f8a159407c87cb0f760a14070828d865e1eba142c32d0f6601941ca87dc81f310c407c428183aa0cbc00680030016075414087cb04ca1ecc6bb8087810e1d6a140c2650f6601940268a990056084423b860305760b9c3db87dd19da1fa20eac1d504971f2c23b824a83ab01341328a9900561ecc3ee800d0016000c2a4875b07ca01943dd81f303aa3432132c00d0006002c115832d04c906ce02487d50fba013454c802b036611ec12587cb03f61ecc006800b000609963b7806706621eba125c04d008e10920fdc065195e1dcc37587bb03aa26620d9c065009a003419789f51aee1f2c672832d0f6501260268049103504c6277837e82571134245411580ba2c9206ec0dd17f9028e3d980878f76316c3ee40658f7e0034001800b0eb601943b7801f06561eba032c3270f7d00ae0158065065e235a032c94d00ca22f44ab802b01462514443865b0cca25644aa8331109e356437086e90dce26043a08977125e0454240832b025622941be87d101e2021c2048425026232742278546822b213c68788870056028c4a2891b0fbe242469b83e50abe31ec309863f0b6a129c25080e501ae038c2628303105624ec26b81c30a3a0452032c24b00560cc432281fb01462514015806503860edc4438d1b12ae1f84427894d1a1e0b3c69b81b3048a13a451c8a07123d09162db867d14f626a20d9c0a3128a00ac0e187e110ce0a9c1ba826502d2059c0d98ccd02e2052458c874f0a12334c5c34065848a0edc032837912ae1f841c38959075a281c14680a3128a00ac0e687e11632121c1428a3915ca193428c8b050b9509161db806506f220ac4438d1b0056028c4a287e103f60914452838706622564427894d1a1e281448f8c9f0ca2266449d81cd05d2175c37486e71472172c3a0897708ae239c497890901c613145a74245865600aa032c3b7110e346c497802b070e25644ab882b0a060194433808907522294656866512aa0cc4427894d1a1e091469a8bc4811319443298089155e0d02044c00f13820d0a032c28100ca00ac05189450fc20e1c4ac8a0703f6073423e85450c9a2b4a032c02b014625143f0838712b2269c0fd83310b8611ec48f82e9039a0224061829300ca080a142c1cd14550a061c389590146251401587e103f601640e6848714720a144c8424787ca30620fdc28d12ad071616c853a82bf0db428189d880572034015884f048e0c82015c957101a028c4a288870fc207141a5836d06ae0dac68d892f105622f443381c902be032c28485070b9635ac13082d707a60a2c4a689df005623d455640cb82e2032c12441c5856a0c9c0e282dd056a0ac4443895701462514452897512d21e7c49781fb12aa27d44e3840903920f44140882b13a6140c4ce41fb925e255c2f88c67014625140e282dd056a255c3f081fb05e60e842818c9f17ce20ac2e581c913f50b764068887125e0be416e890885f324bc406888705f2343c3a242f98146251449784e9056a0ac44ab880d0dd225a43a0879f179e24ec1408643129a0bcc2d085b70902180c173886685e72554115880d110e25345a18d0f0b5619f43a242df92d22b5216ecc5b12990ad640688d7003e24ba158c80d110e0384497427d872e0d020afc1690fc20b7a076c0750e55032e0758157019605140af80ed0eca00d458a83d282af055c0b1426581ce03a413240a392ae028c331895484c70bdc1ab8304804b0ddc4ef82b90049) (ReplayFast.packedGroup 6 0x12345ab4073929211c4015c02b104e046c0108189117205a45d6832f00e634521ddc9990dce1a04370898103e6152418e858107fa343218ec54903e616141f28d0c8313220c19788d3129210f4425833506ae062419588a1077619244a14189865e062468a822583aa0a0432883bd063a0eca0c4c2e9065e0a0468a82b308b1046e0158827125610f44a48809003e234c08d82251172062444183270336107c1ab840f11420ba43cc83cb126d0896010892b1012007c46982e70056209c227818982360084135802b1256202400f88d317aa0b9c21e884b064e220c1e988a101c20dec4a18d2b0449046e010826b005624ac404801f11a62f541738827087a212c441832701c222840c488b9089e0f4c1bd8aef0dde259408d89428313220c17a843d10960844060802105ce25244c786e113022bbc219831906f6252c07d8be1126e119c20f415f8042059c14b87928057220c495843d109600ac404815f19de1ad4223830f128601242c083de80930bcc007c399001e01220afc15f031224ac015880907bf24ac21e884b122e1f5c4a18d5d03e60a64223415f831224ac071894902be1b1c1b6802b101210f44258943081e07cc5bb830d07c21ba41aa8741096224da0c4c92b01c62524281836d087a212c4a181f3061a00543748559031100ae4a4836d0656228465680e30a0600ac1978d1480571b844c0843d1096250c0158581061707541ef8322805710f442586e90e82250c0f986e712ee1a043708981129219f42d08c19087a212c0f982f50226245c3eb83e507da0a9401542e194f60c2a16ac2e105aa029222eccb7029d113e0108377051e058c2e185c10f2510f6234847e804300844414381996e0e04044435b887a0fbc1ad845c8043113c010832b1141113e0108809088f111c6a04381883e0992010c86308ca0e040104449889e11242134381870225241b5849b10962b14373868106f6234c68a84590bda250a1c0c32f0701128e0718503151d126e198838088a7081c125438192860bd44048949134a1b9c4bb837b0b6e114c4258c1112d21e7c3708205061e24ac6ae801f11a611644a5838d0c4e22e44e88647104e1e1c1b989370702301c024445388a611fe19688d280430bd44a48863128e11fc4a189a50dce25dc010892a88ff2524238c947065e335a233c5df031e2f9c2ef808f0c111196233879d040e0bd44a48465070e19944a5894708d2212c522832288d3114c198880888cb234c1968464844b0bd4112880888cb218c233894305ea119437389771292212c6088469065e2022234c84b05ea0896610893706760892232c94906d61192233c2f51292218c1b586ef12ca11964d1894288b30754328445785ae106c13c814504910c2e33e830a88a70e1c4a5844d8456019a223c01f1255110e0ea864e856b0ad42fe44418ca2193c2fe860b033210241548415076510ee3238786887302ec1a143fd87da0a921ebc28d0ca509b61c686c0837f084452289c318e1008640481f706d616ac474891701c2007c13688d30dd21b9c3a086810db20cb46a0884b05ea162450182c5048a08a42b18bc70c262a1c0df84ef0a06127439880570d2e0082136c7451011046e469832d1a82220c535884a820708ac196833111b2203c1c3806712b902b657f8851123a1f8c1eb80ad18b60a62056c85107ae152457f891d0fc602b453483950dc21b9c4c0868112ee2cb415240ad90a20f5c57f891d0fc6035c08180ad13321b8408d86e6820708442a482f50182041c1f2812f0abe016c3af876913021dac3678aef195e29040bf829b0d4a040a056c0e510a208441eb854905ea2bfc060891d0fc60ff434089770d42290447c82a516c2157c24d8b2f04da02b4377859108821a64030863d0d161cbc2df43fd81ca21441eb854905ea2bfc060891d0fc61bc415286c50d8e1d845b0849b0d1218f44ad42a584220bd4060831915de05fc52088f9053602b4493411b90a22604577876b165e0a9410882f501820c640bf83d70a922bfc48e87e311e61a044bb8a4111f22d842af849b015a164422086891882046a14cc2110a920bd406080e1169a29a42928adf01f603dc37086e707fa1dac340871b053223e402b867a886b0fe417985eb127910a6003800f14450536007825d02d20532065c26b0b8d000e00180ca82af000c0ab4025800600920a7c003029d0a3e001828e84ef000c13b42498006092214bc003052d0166001805882c7000c0b14073800601ca210c0030e0105be001816e820b000c08242ab80060aaa1e8c00307a1107e0018b828837000c3b242d780060b5a20bc00313b510560018abe881b000c57144098006281a146c00313f109960018ae883f7000c58c415d800628ba09cc00313dd02ee00189de814b000c052409f9382194a04ec3590271025e1fe8b8e810f0da44d0408380060dd42248455011605140ae876516220a4c4b182590106029203bc891103201dc4534065803e1d6a026c0d900970db44ba4049989a12f2023c50f0c9500f62ef83a10ca9005628180e306da002c18586e912d21d043cf800d94e2190a005c6110c2e1cf2001c265009a011c0068003001607ec04b809f013a27240058003001a012c3bb875d065e012468a876f0bd2013453b8755051a00541d7874b001a000c00580490f0a01943e387cd007a))) (q (q (ReplayFast.packedGroup 6 0x21fc49681f3116a0bd419788050be20edc3e788e1081601742c5840502a61bbc37889650d020c1406e89a5190204741b6800110be208c36f8025014e0b4a0a9c87f065a211c49681f3116a0c9c44e82f5065e201406081d9126a23840a98965060a03744d2836d10be208c173802508ea029c1bd850682a7162c02e820d041207cc31388b501821f3c36387a9023a0aec02387d109da0dec1c8854b08ea208c1b68999152e1b9c0cd81a30db20f4c26483710da2217c12b85b7048a054c138404781e20c4402384ba89db162c02e87d106f611d4411836d13322a5c373819b12ee0f4c5ee837110bd11d61b980ed07a50a7e17a80c1138a23e2105c20b03b321fc298832d108e13b41cf889d03b2173414f81d483b313b414682ef014e0cb4423832f100a14c423a85fd0b4224b449981f303b113b6193889d065a211c29884590ca2173414fc09f1259076606087cf11c20dec1ce839f116a227413481d90c5a1b844b489810dee1e7c1c583170f3a0cdc32180f3053e13f427684fb0a1914c64998ab506da03ac411452199ca041c591892888eb32dc29a847503821484298885e88eb32dc29a86530c9e0a342fb84748a6b14ec329828d05de14d229dc1c702ba029429ac27f0c0514c665b826b0b42075c29881c702ba029413f83270c0222742e681d5065a24b44c388468a63194c5e0864f051a1e542fb81cf08aa111a296c62d132914ae07682d7088d14862e185c10f29147e0c486528907036443f4471925a266444e8327119d119613282f307de11c41fe8425159e32721f7c1cf037a11921c4c0d909050c1e1f78713096506c606082f7060e1b844c0838b0a6e29943cc89b5071200ee05581b0805700ec01543bb80760eea152c03b05490a6601d8298803b00ec00e42bf80760afa08cc03b0231027601d809c83cf00ec0f3451d807616a228dc03b12dd0c0e01d8302857b00ec15e45198076311a28bc03b177d144e01d8c9880a700ec029450d80761a7a285c03b12f9031e01d80c6872700ec1c94509807618da0d8c03b0361141e01d8ba88a0b00ec5c944f5807626f2275c03b0cf1139601d8b8489bb00ec5d5442b807610aa26dc03b0cd9135601d86ba899f00ec39844cb807619ea264c03b0d35025601d8094898300ec5ab44b780762cca259c03b0e5512b601d8676894b00ec37f44a38076289224dc3cf07f9121e40c80e31139120e16281eb1846021a001c00317c2120604280ba88ff1fcc00f885a88fb06f4052447b84f611d60e7802088e30bcc20e40bf887a02fc207446b83122f02234c2650c05119e275861316c900ee01d887a88cb02940ae82e90c010a662c08298806f188c01b44638c4633da122c1eb04890af615e8a92822b161408a4381873a0e02230c62108d50efe2d783be842b0d7c10a41d1866a074222fc5310a150fd629883f4889f14c429540218a8a0082223c543004110f62a08020881f14fc01043fd8a8e00820e6c1cd0041073e0e78020836f06dc01041bb837600820dec1bd00410f7e28b802085af141c010428988fa008213fc487004109ee241802084cb120401041d38a7a00820e4c51f0041071e29080208387146c01041c18a3200820c4c51d0041059623d802082ab1424010413588ea008208dc1c3004104160e3802081db072401040eb84ca32dc20f407385e6092a01dc03b100601cc465801f122101ce07588430076200c193807311fe244462d891880e7226401d880301d6210c039846108be030448880e1009224542638c450e9a1bac535891880770cac19788991196248448c8363070e2494075884300e626643708981061600ea075c22b06620cb440188cb070e019c492407380e603ac198884281d701cc490846306560cbc44c88cb06c6246404fc99916ce2cba039c8031222246400f88cb00e60cb44214073803e232c070845f0a4a0c9c44c403b8cca2472018c95111823564429402b81da16f2010c9490056251c66b8883004201cc45c818912960dc41ce89a700761e144eb814b083604d40b28259129224ac01888270a060edc1b680e315d6066c082815510121ae44b489f31a8100ee0188073117206244a5839d00420dc4002803b013e0d1201dc9490062209c441836d023601cc45c802104b224ac281818912960e740158947087a212c5758105101203ac65381d3016e02cc01d81e50e8a250c2d585890cf900ee08d802100e622e41308371005600ec14984510b89046e03988b90042096417288830312252c0a7892b126e12344a48031104e0db41db8d41065e0bd435a84a2806301cc45c80210062046c4d58024823701cc45c80210312252c1b8839d134e301c3c2808b0062057c08d827b15d5057e1b882d70515046e1b881b5083e106c355403180e622e40c4894b00420dc41ce89a7180e1e141db802b128e24ac21e884b122e1f5c0f2888312861624018827f0236237c0e0841f114220246ae8299053900c6010803504ea022c1b8843d051e05c4018808302bd09d613a82d6831300ac64b411b804201cc45c816904fe0a241a2814702921e145788d0080e700ac4a3892b087a212c4a4888306ae01cc4048b970dce1a044bb811b1286103c2d5858903e6289c63d83e106a9046e4a4802b128e335c19388a1110624ac039880901c20d5c5cb843d1096245c3eb89370d6a) (ReplayFast.packedGroup 6 0x1bd443e852302c2194c07881d2806f03ec24686590436223440b8cb701d621c431682fd006e11641e483d0812f025c44240538422188c18c84e305fe0e3c1c8850500a6307204bc88b10fe22241968835014e0c9c4378bef065e1fd443c88750f72057c32b8119012e22320afc65702be223208cc657111a046426884c708ae220204bc5490b06084431186ef0eda1b1c59785cf032a07d42e6809706c9074e1bd84e282bf0ad427484f70a0609d440b8bd301360284076840c8233160c2d585490ec2156c1f48b910f4e1e6c4b98bef076e21d43dc84890ce61bf411d86630c86115c44080fb091a12c401b82fd06dd029e1968835065e1fd4193886f111221e443a888b02be2234024887f1102221414e84c7091a189407d85890cc609d427481f10a1e071c0e98787014a1d343a380a70dea25cc3d384b10912128440b811907c21f04213839d017211d20f8c47b07ad057e6b3888a825f0cb441a8473102e0cbc3fa832710de222c43f88850cc622242058cb7083e12b41e3828d07460f2409783af03aa0c8c202818f0c02023c111845f016a10a40b8412f81d620d43fa805d10de102c051815f19ca089c09782b51102079414a81f104ee097c43e44ad88b22f840af82b4894b32ac4454473910a21fc197897f0fe9017e239866100bd0cd60db833489270004498448181f6092c103850c88ff07dc2b1447d8a160c6222bc1890a3e11ec1464275834610f41fe81c704e911561248408862f0e1418b444b831210120bfc17f094908ee314862b0965008e30984911a5e079a00dc01b004608ea21cc0fb0a190fd627f8b8c806700cc21341e18752078203ac07509650e6e268801d18a10e5e00e8922856b0e5c42b832d10660ad41fa839b10c90fd61cb832d064e215c42e843910b220cc15a87b510ca2bcc1fa44398182216441982b50226012442f886515e6218424684c701c203ec5358b4d0dc2081c1028a9f04950fd614c885e8737316c42f4397856a044c23f885e81df03bc602850f0c9e173462185670a6631b215ac7f3056a0e5c197885a872f199443542b590d2217c3f983311066215c432832b10b20ad4197885b17720e1c4cc886d05971b844c0830a856b1fcc432832b10b2215c3da832f17720eea04ec2fd01390aae1a981f703550a5e37486e70e8225dc63f42938cea136413ec4d514c104ee2e68280826f04ec09b84f484a3296c4a7409d84a202720ddc1cd0376029213ac27b0149062e3278653082a102415b818a8493073413d8020841701cc1f881dd840e03c42864187892603fc257411f80b60b2c08e403b823e00ec0904157887a0ff41ef81c902ca07ec0ab415f83de304452f811482b30d5c1b68d11118600a44184157856a338a07bc5150be9025e07d80f7095a128c38c8096810719f44cc402980520cbc4094029926a05a40148431086e28b438182610116057c0ff8855111a0dc414b895303ca166413e88ab0fd6316c14c828105720772014c3710106115c0ac81570052338c0a4824902c7021421c402982d202340b68147028a1c0c01a8b1100520a4c12c844b018602920acc08306e233740b180ed030e107c0ac814904b2338c15580c992ba198c4af408386e2020c0b180c908aa338c270820b0f1e12040b3420b8192115467182d70106058c49a84e902d2034423e888d1026134447188ab05ea030447d8953041633ec1968be110aa0dec05d81f3014e2aac37785068193257c1b880c9135602ec29882e712ba09d4671866305ad09d61b889ab017614c4173895d0cc60552064c08302c605a41b881e504ea0dec05d839b072e0214455816701a200d4446870301ce03244098a690dc2260461089410a6a338c0aa83f5097514d627084ba810705240418ce284eb0dc413a828f07a5020e0b4814701061c0a298c1690526022c60387028a4313a45e7894083eb07d45a4450d818229f20cac057032913f617a88f90efe0c6227dc26507f913b61328a6c88fb03a40738702834b06944778a2883e32b440f84471926221fc49a84710a622a72238c87f113a24d404f8b790c91113e0c484b8885f175c5e081c703b10cd608280a485c702ec1a042d388860ef422741b5836a0e6c1e941bd837a0724010403d84ca062423d803d08fa008214fc23915221e82138c2e30c05082e21784370b8907660fd85fe834706f40e780a4818b09fc010400190fe03041978327065a201444e884705ea000410880c50dc226043b5831901e203ec494892d18ee2d52062c00110fe0c9c44e832d108e0cbc402892d018a24040518520818b21fc1978805065a211c193889d125a29ac06c8823133207cc00082f503b224cc51e8ab510be00940628af482a70994016c41d084a0314016400190fe0c9c44e82f5065a211c19788050182076449a83b700020cd40a986e1156a11c20a9c38d0c6626044dd843314ca174c103892901bb0a042e680468003082c45a887f064e227417a832d108e0cbc40281d9126624b40f98039120201742c580dd000223e414f86c50d8e03c44c0896509761e7418281c906f60db40ae8475104500060ec88b50072240449982070502092c2e6800081bb24042c5805d1252101407d824b040e0a7a01cc32d064e0cbc024826507de00841fe84e1058e29b429780bb079a00e2000c32d108e0c9c44e820d0412)) (q (ReplayFast.packedGroup 6 0x48417d83d9034206b40d380f309ba1324285854b0d260fb42b080270b4e0202053c22d02e608bc06280a714d10316089833f01c2162424940a78dd21ab437089bb04560c3c10882b3018205cc0898233040e029c49681dd1272012448380c50502134c31385cd008e04820eec0fb098e0482053c22d0b12124c2c589690f3e1b844dd89810456084415980c102e6029c11982070502173412583f903ba0ae414e858d121a0ba431381a3008e03743e887c106f60aec2fc847507a620841a583710a0605e415a42bb80420ff40de83df02ba11d46bd8602857326ec1028113061e012421a893f04ca00e431383ef00421f04287838d0c950ace1168173014e08bc108893501c229a437082050566254c2c4858b12ba243c132846507de00846c5894085671ba43a087230d5a029c49a88fb02e6044c1198211041a0c3c11584d10a6e06840d681250242250435184b70092243c154c11707ce14e4209429d9206162c49c422d82e6044c053822d04630804017422d814e16240f8c22d12a505ce0b981f1070e08c414ac80f04a70cbc01742318b1208c4197880a846316240f8822d870e23520fec11b08f205ac0b482d702aa28b43b741f182e6029c4ae81a98b12254a0b9c211014e08c411782070be20f0c0f8802f070e23ec409802301820bd44af8a8d03fa1b843748969130208143a087090502254c174858b049624d448783f900e62504246866704ca06ec01083fd0a1e138429784e9096a338c0b9831102aa0f1441881a901c6144c1f684a683e30cbc40880230182029c1038211065e204c11786270502202c2e682e90b16200432c8265034600e401087c10a1e0e3413187a50c95079e62e802082f3189c2db864282c70dc407682d70292058c0b64123838207c2053c1230b1616241088233045e081c18781790646092c1408073004624c44ad83f9059e0b7449e8d29091a0774407832f005e0d8c0fe86e1040a029c2878c45098606ec0e081c717322a5409a844907f9029e2c4895b06c607f44b4879f192606ec21e80a709d21f043168aa70aaa190a0eec0fb01c2131c69341798646242a091c951042208cc103830f0456048c46a892d02f20cbc4058049127234e426380fb0496008c1fc833f1a4d05e6191858c82b7007c40541238422081c1918d02819f0bcc19081dd04950316085888a8163019c3f8405382b6244a016c1bb0041008e01680df111a0e1c439822d10fe03143fa84d3110a222c43a87b9065a0c9c41a886f00ba0a544c0820503ce008c23682530d521b1c38f8b2707f2003c440878702f23394287888907de0082007c05d09a6003c25e821101e2033c02980b10245094e2c584d307ca25cc3b087a704a5008e02e858b09a60f945e884190e3e25cc3b087a70045079e02e858b09a60f9443a87b909d213fc281881701da0ff423684190e3e25cc3b087a700462e840f3429580ba162c26983e510ea1ee438e8295083213a4281846d102e03b41fe40dd8c3e26044dd8cb10ba610cc10380dc852b162c26983e50e721d7c08b825380461282116c0df0949073e31189810ed615b42b585cd172a341a097c62107f608143b58c131809037e06f80c50fe9037e14a802d025e037c440802d052a094c444818910fe134c329828d039e02fc01084e908da222c227888507f2161c1f285ab08cd037e43f802d052a094c444822d10de22141968835111613343dc866301be1bbc0bc422d864e0a5206fc3e5091a25cc3b0862f09422ed411680df01aa13fc28b417987ca161c31280fb091a21d43dc805d17b6037c06a80db102e03b414e87390e861cfc10286850d3a25dc2578123083208b40bc846f0c2a11f214ec3e5091a128427484ff03ce1d7c3b382050e4612bc20c850f08da111a129c0c50fea00b4129887f025e007c439429586a221ca129c7f504a620d4033832d10e5094e016840b04be1fd443f801f04a621ca13bc2e70569097e0ea83af0896193a129c32710de00b420587f501463394227888081df12341f2858b0a920fec31080ee84770aec16283d3044f0dc415a40c58656221443780c5065e21ca112c50f03eb13a421e40c5805a21fc445840b076e0e1c4468d63018a21c431682fd06fa199444481f50146113c440848d08c60cc441a41f588b208941598322818b358c0168387111a21fc1f2888b113621fc016840b018a143c0c481c711021014210848d098a0ebc13f81cd08c20ff43a384e918d5031632983ab081206ec06241d38b8210ba0cac1fb170d00de1d58340805b00b4439888b0cce00da0b0c295056900de0168873111600dc44d40a788aa194a01bc02d10e60e1c446887904ca00dc04bc5df0c020aa4328403790f20994016887310fe007c3fa832b06620e1c44681bb00420ff40c481c703822a542248425084e21f40d98c490786001c111402d90f2025c01b802d111a32dc0f88275038e070416380a4805b0994442888b064e21bc1968835065e1914053802d07f22d543b9876b0dea32c43e0815f0ebe304415a415f84ca0b9c23486010b3203e408cc3710571029e322826510fe0c9c437832f0fea0cb4024803907de2204438802105fa0e34129403790f2025c442887f11160c9c437832d106a0cbc3fa8037110201246558cb7029e0bbc24286030c0216842cc85cd130e2cbc15a8773052a) (ReplayFast.packedGroup 6 0x102432481cd04fe0d7c1b0836307fa074c029405b8be200ac017806700b62104198880080b7097c2f8802b005e019c02d88050662211a02fc25b0149016e2f8802b005e019c051805b00be0cc4227884880bf113c403405b8be200ac01780df00b6056c198884c80b715242bf817300ce07e42bf83e50a9213141fd8191025e0684222871d143e017c208403d8f6221240c787f08057037c000832f024a00ac177828d02ba194c0e3845d05d609dc0ea85cd00b60f341c081290f820d4c01e8849186e1fc201ec7c106a604b41f1402b80b600ac4cd800101be32dc091832f0056016c193832d106e1ec43f8803d1092063e1cd88528057049465b802b065e0c9c0008123031e037a094c0df064e0edc32285f10251063e0ea85cd00b60edc32285f107de04b4094c1291151048e13a812309d904b62c080450f5a006a015c22b00b60c9c44b802b024a075402d8327112e08442e68903025a1bc43508b2f07dd04b619788010872037a092c651051a0e8c0ae82d100b6266c02d89e50ca20a341d1815d05a2225c11581250056072a092c6510746057406f89e500b6225c19788010f9217c41f781ab0925016e02d80de81d724e46a7880a80b7016c1f7832d065e0c9c02d840b0792057413b80eb109a2b1c20640eb875e07540dc840480b7102c0758405031e0ebc2c581f3076e19142f8832f054e0bd41088107008204944038caf04420a7c09681010ee60a6c02d86eb07260a8414e412581d6063c2f88124854f0cbc19380eb031e17c43fb812598b6124a075c32d064e0cbc00080eb106e316c3fb40eb865e00041f2832d081600ac1e4815d04ee0f3429483810caa1f040ea8549080603ac0708124831f0cb40c78299864e20da0c7c849031e0cbc3f8417382e633520c7c5f10f62124c0a7c4cd091a0e5a015c32f07de037c01587ad0fe2063c40083f30b0232dc0a7801b090a2b5a0c7c02b0fe2037c1f780010b160f9407581d506fe104c153818f0b42078c3e08c7b05f625e452340eb881603ac408402b81be0fbc00080e10532316c16585490afe00ac02a42cb83aa0dfc20982a7031e21143e0846b05f61d6442942998002038401e8a6b008a0b2a01ec0e105ea210401e885309a213dc65b814f07ce2a3c24289750c1e0b7c301404581c2149402281ab83e60a62015c0e105ea17c462d84d307ca1ec441e83e7179225d40d586e9052e2b1c3a085a50b6a04c401540eb8fe22c1c400839519aa038c3b487ef0dd603ac13187c087df037c1f78950881b228c19f82f510162b6c08a43ef87de0c9c45143ef865e0cb44268001101603041f78b09081a28c42098211083211dc536808f0c0617342ef85a105ee114413a8ac706d6107427b8c8b181e0fe43b686130add1066196884d07de2c24197880b00021034518841304220bd419f80c1120e028c672805d09a624e459186ec88270754047440d8ca61f6c0e08523073624e21f7c3ef065a21321f7c39d0f820a34197822b07de07540e5837f011e18040c780010b4209fc51882fb12a213dc06f833f158e077a1f7c39f11460e743e082fd06f62914377896501be0cfc4c7895083970ebc0e5840487cf0db41ab881501d61f021f1c939186e202a094c02f064e00bc19688a3115600bc24983e302520cbc3fb4129906e07cc0898c5b0e8a225c37486e70e82314444f80490252121422e43e386960db403b43d78cce198c1eb88a7064e00ba1ebc6631112199c0178493065e040c4a780ad061e1f8c15a880f073627f41e8c04912790ad6081885080cb004c032415b82b624b2032c011001201943bb4191891a15241f2812f032108ce2c2823282b7056c46a42a987ca0f8a135c2a9056907f60fe82b482c7058c15a4195832a0ad20afc15f056900a601482b4821f09ac08741d983b20ad20e9c1d3056909c613882b482af055c15a400380060ad21c0c26b070105360a682b482ef05dc15a42d585aa0ad21e3cb0d0569009601282b4838b071415a428f851e0ad2044c26b01110e464c582b48233046415a41d784d6075a1bccceb056905be0b782b486ef33a415a4375945a0ad21b8c26b177105a60b482b486df2f8415a436593560ad21a8c79105690c8e20d82b483f707ec15a432196160ad218ccaa10569021604282b484b7096c15a427984f20ad216cc2d90569098613082b485ff09ac2e4408b81160ad212ec25d05690bc613582f084cf09ac133408d811a0ad217dc5c105690bde2e182b483ff07fc15a42e585ca0ad2173c37705690b1e1ba82b4857709ac1bc42b980ae2e7a06ac0d515350ace37089810a190ac615b82b085570cbc46c42598ed21d0c0718b4e8307096415a418183060602145c28b056905660ac8a8c8553106c5ef401b84222cbc0f987730dd61bd43678a6b00360a9214ec0950ef101d630984970922123c03a81aa846713141fd8be918662cc20d0c549034108be1df8979054108b6132849a83bb09941f741a1932e05ce097875e824b0bdc15540c587f22f8a053c485157900b6132802c81030b5c0294027804608b40b980c5014e05cc0898233045e0844106830f045629a437486ad0e461d0401388ed125a07742688939024a04840d081ad009203cc351850b0552241a013c22f14d21b9c4bb86e90e821ab41168173022608cc10680430b12124c2688b7f024a)))) (q (q (q (ReplayFast.packedGroup 6 0x304277862b0c861a242d085b70aae11a439481fb05b2038c01688310332064c1c840518cce030417a838702b2266437089811282017c37389770d0208140f988fb0fd6102c26a8c0d04fa1c5c1ff84b501fe01941c18311099208dc028804f0a2e109c34483e10c721582032c99912d21c2437386810dc226043ce83c5004e083408e80ab0991017e080831680b70d5c011401b865e006a00ac5b7002900ae1c6863308c5006e00d802a80b300bc002896a8057002400285f1065e00bc0f883870fd623ec48788550b16008c0f9802b151a257c4cc89350dc21ba437383e513021d0434089771a1a158c309854b0a9a16842db85b500a6081c1e1828104960ba420281bb02ae13a425380d701ca038c28d883109ae0554671405398d2341a015c5f1005e00141c3890f061e2a3418e8470803700142f8896b005d004e66388aa801300142f8832f005e0cac1c388aa800b17c4015802f000a014c02d8331001212ac20283af0026001400d85f1005600bc33384c3121a03bc42940538cce280449f401b8be200ac01780050cce2542009c0050be200ac6b0802e8023225c483890301f608441598998801317c4015802f00a6002424280050be200ac01783310656037c00880130f82181c00d80a50bbe302c0e282810b42017a00dc3bd00360664032864e80370ef403286508027102402c84590ca20d2c032401181be0cac198800908ee121400887c10812108458486530142064c29383490026099a008cac7000a17c4015802f14521b844c0866710a622a40d2830a801300142f8802b005e0044004801b069e016c198832b01be025c05282f1077a1804032c5cd00c9006e02d80110812116421086530a5206cc04b800900560cc4178842506021072004c01100360bec17b80670812108422c86530a4e14a400481b319821072033c01b0b42037c00880050be200ac01787c100b60cc404b80a5077a017e33389510506214a00dc6030bf61734138824301be004400285f1005600bc00d832b00be11e4032c66712a2214c04f88a880bf07ec204805902ee194c163805e8037006c017405f8296270202dc02b0be200bc029c01b000900ce408801f1265006e1098b588023026404d80050be200ac01780df002200cc329801b152a01c405c806502b60ccc30183a90b420a0c3e0401b800a026400885f10056006c0174033806602dc05e805b084e18043018523198211442eb80088067001404c801101be026c2f8802b005e014c30086030b9a168402f83f900662a54032809102b500ce01980c280cb026404d8a9500e202c202fc425083a01a46604053800a026400885f1005600bc05c801b884a315c0d9401183aa0f2c194824305a6075c0fd40058056004413280970036014c00281890382016c1fe8a6d05da02e4199842503660754203405b816e02f421281b306510016015801104ca025c02980990036110c3298021082e02dc2348425084e33040d984bb000a0c7c0864053814a071c0c580208037004413280970036014c05281c70059014e0378249084a06240d9401b80220cac198826500560754140845906520ef46058223082e0ecc2108a95000e0ff4053844907ed0046015801102b617c4015802f01be016c008825f00a608ac199831f07620ea43e0841504fe356437389770dc21dac14185a103e6152405180c10c8a006c66a8805027a07642e6864d042e161461a405380a60044015815a80a7016c06f80c10be200ac017854903e6160428f86510b9a014c02f87c11ab21b84373876b12ee159c66a83fb1251017e2f8802b005e0044584805b0ca60704032851f04560ccc033834b00bd019e1a180cd03c1017e01580df00b6004428f86510ca6071c02985df014a09fc2e6858103e602241fe805f066a019c17b4089805619442ef8653038e02940aa816100cf0aec044405f8a9203041fe83350166116c1f0855f0ebe1da43b586eb0ace0c341fd880701b22092029c02b002217c4017801b9002007c480401180b6037c2f8802b005e0cac12f801b0022017c0f98b090b0a147c32886530b9a177c0e081c70376029413f83fd00a6019c3ba86cb0422027c1dc829e80cf07cc2a4858502aa33d404f8067113d017e008805b04be006c2c2832b01be030445182110a3e194432989390b9a143c1fd856d0ee21c94602892c80230dec02d825f0036028c19580df0be200ac01780f5002211ac02f8123024a0d7c094861104d210240e6827f07fa13a410788a882531a1c10f412580b6037c2f8802b005e0cac12f801b014603d400885d705f61102091c2f50c9208841b1893e80bf2f040e3846b0bae161449c88a307f60bd410881cf0dc2336c0e982fb04fe017c2cf40f586f617c407a81c10c9e177c0dd843d00420b5c13f8cf508121f0413481231272228c119892c8247161432285491ab219243708471025e227a008c37b04be0cac02d80df0be200ac017812304fe059420487751462004c0048011115e1922091c01b04be0cac02d80df0be200ac01781230376105c15b860082470dec1fe80210a1e0624029893911462fa4262892c80a716142a481f300a6227c3ba815500cf227424382a880a70bd43248221177a0554365401b84be0cac089805b01be17c4015802f0f92225c48381f30b02069400d87c10b9a193c32881c106f6) (ReplayFast.packedGroup 6 0x9a45658076801f008c1938001000a004c17a800500020c9c0098001000a002419380230be2124c30d81a709a2323c001832d001e0db410d86591506250402e890f009201144a9400f8be2124c00080050012008c30d84d10fce015449f801d09f1000e1968023064e20dc004800510aa00042f88493007a196402a4001800a17c402880110002008c00782770006099423486010b420bec17b804700ce03e401c81b30136214c422802507be124c0af840f01c200ac3e0404780060994000800f04ee07740f38070807300040078277000611a401182650c02173417b82fb0b420044004800500ce0fe40d9809100aa28c419f815f07be1f04295840f03a200ae274852c804b016c1b687c100ea2052001c001001e09dc19380230022014400480050be2124c015803910aa213441b884107ca134c02a862700de205407682e706de0dec023805b0f82000c012816302aa09fc42282fb0c05011e0608a1d184a1bbc3d480f10f3a011c25e82070b9a028c140406f81c2140c1b684a9136227ca01cc5f1001e124c0288039120e134c02e800100460c9c45182f5000a254c07080c1001201bc07889b9165204843e086a7044e2604151834280df00ac000800f04ee12f425d80a303920f7c03782f90bfa023c17d8a3080df000414083c305d228c40b080a4807300ac0288001004617c4007849301c209dc19380c1000a316c0f9890f112e29a43708039130226ec31380dd0f82089c08c81a307a60dec05d879d0fa209fc56b80468057014401185f1001e124c0708327018200442028afb14ea01bc0158c5b03e6225c02280fb0496081c5a6406f909a20dc0a7884080570144011800f064e17c424980c101c2004457d84c7080a228c48382f519ca03ec02e84530dd9003e00480050be208c2000c009000a17c4118800f002200ac000806700aa06ca000c02b00460c9c028806f0112241c44b804500010226193800f115201bc015801100462b1c02881150d8e259401182f500a20004070830880df004400788528057003c01185f1092600ac01cc01100a225444298c5b121900ae2f8849300460c9c007801100a200240028049007222a43e0895f127e043c136400f8022014400480050be2003c011836b158e08040178327092603843a286e90e8200ac4a9802d121e012429080708057003c011836b00a2004456385f1000a0024100802f09261d144b4879f0dc20814193862700de16dc016817913a213a4038802b1082225c41080dd01da1f0421e83fd039209fc0ae8075817611d2038c5f1000a0024100802f03ba13ea037c00f00460dac0288011158e17c40028009040200bc24987450dd21d04070832700de241c024826503ba24e468b83fc80df17c40028009001e0804017832711460044426862700460dac0288ac709261d144b4879f0dce1a0437487410d5a1b844dd898101c2030402e84d316de26d4090813102ea24e407880dd09761f0428781c902ba01bc3ce864b040e04ea037c8ed0fb6189c1bd838f062211d411b882905862744265851c80570dac0168903112e10ec360400f8022003c0114011801200142f8832d0461003e00480050be2003c1938230801f00241998ac706d6014400285f10022124c07087450dc21ba4373896913021ab434089770f3e003c13281bd02ba11a430085a103ae166453682ff01f20f7427d822d08a2026c171819b01da109c3e08269009e18b42968a6313a212544188829102a00ac40c400f80de028c6088953120e1f6c476800f11450046004833300a206cc0338001158e0dac3a286e712ee0044037c84119aa2132008c36b002230440754067801200140a94051801220142f880050012204c1c3802f00460cb4408805104ee202c033834b00b60db43e087ef036a03b41b78163000602ec0aa808503c609840ca40678be200140048813070e00bc02882771022008c19687f1064e1fdc0f989990dc21b9c4b489810dee25dc3cf806900ce1fbc076836f06f619243ce87d1040e009c1e1806f0cfa31ec27483e509f62002037c37b0be200140048813070e00bc01183270fee0bd440886270ffa1684301827f02ca02ec0f187c109ae031a033c009102217c40028813070e00bc01183270fee0cb43f8899912d21e7c0f986e712ee01a437487410dd6014413b82f50c4e1ff43d6850301c627442d085a508d220041f2858b04b201d42534051801220442f8800510260e1c0178023065a1fc419387f70c4e0dac56289690f3e202c2db805113a203b43f74051801220442f8800510260e1c017802306d60c9c3fb832d0fe22b144b4879f0dce25dc0f585b702f213a427d8b3f100100b62db83e501c207dc01689230c2e184c4e78cce805b07dc2db87430e7e1bac4bb8d73199d006e07081b080130cc400480050be2006c197802f03e20e1c3f5885500460bd40f9895f151a01444cc87c10dc21b9c1be862d034a260437b86810f3a1f4419c8337040e009c104817b06760f0c140893512820ba4333848d037600b41328aa707fa13842a58ce3057a1124027811c80a317c4197802f070e008c0f982f5018200143f5811302b2266437086e90dce25a44c0874112ee1e7c49a83bb019e2504246866704ca019c03480510a9621da034c5b507d213fc41c856080cf17c4197802f070e001449a802302b2)) (q (ReplayFast.packedGroup 6 0x236c2d588730182038c646804b0a060cc437089690ff626043b5879f0016195c4e888d101de18340678167000615f4062408990e60bd401788d511b603040fb8371147a08743708981040a033c46883310ff60594240406d81f201b41a18347055e02241a8808d02aa04e40b4408982c6139c05985e700b101b607c8145028e052416a814d0ede01b40458089014a041413d80c282d7000c158815e82cf03bc25c416585e6328c1fc82f31a12234205fc43d017e05940524139820a04e2007c167001d05a60b6800e82cb06dc0074105820a003a0aac155001d058e16b800e810b0214007408b8116003a074c0e9001d05861b9800e81cf039c007408d811a003a0a4c149001d05160a2800e828f051c00740038c9e000a0afc65300050576328800282b7071c0014159859e000a0abc5e30005054e1d5800282a30eb4001414b8746000a0a0c3a1000504f616e800282770e740014137873e000a097c3a9000502ae1ac80aa825b07cc152409d86b20272095ca7f052500ee5b5803a8253007c0d8401b803e006a092c1fd19e9048e00f83ba82430d5c296411b86d6091200ec4c7003904660b58cf4822f00cc686410185fa040206fc62501bd017e312805e80530da4014410387aa0c1a022cc5b008902b608180ac822b27f415a410f8c4a061a086c4d3022d041e0818afe816b02d409540f58002040a04dc0f5119d0266053808f803e03d2040c001121501c600087e280b307040014037800223ca019c3630002256c1db847906c2003c019835f02d210b41a58071063205bc0a280a5006e0162038c36300020d84038800f19260202038c3b708f20d84007836306be0f1c038818d115101c61db835f06c2003c23c816906c610c421b83750ef6022c130834b06ee051404c8a0b011e01c404d819512b60f1c1bd830f05ea0ed411181bf020d023e0f9808e820f0b3c140407186c2003c1af83b708f200cc1e3840900e100ce1b18032808707dc1b58a6f132605e2020c041008614343de410186fa0c5207cc2c7001d00de0c1803681eb0004143893081df0624001408781b2021a076c171001d03ae4058589101d037e17a802701c203ec2638b4d046a1bb206ec0010b190336040800e81930dac56240c79266214c49f8811115203840f58787185229a205ec001101e1fc4402880b0b1200aa05cc4ff0b6a190a05bc0db090502ce0e189b68163152c2d3855c81570cdc642824f026d029e66580a38002203a005c0e1098e12340058a8e80f3000403c408182a20202050c001192635c204fc89111aa041c464407d80fa22a204cc2d503fe0a2a048c09111b5025e15a885319662132048c663005d023e46a836312a102260ff837880fb2a1442940758cae011a00ac1f7002901c6000805900060e1c15540598006195c02c40678236003a02cc003070e0cbc46d405592a2195c000894e80a3195c01ec0011261000e001803d04020cb446e403d8662000e001800112ba06a442a4003800624d201cc2e7001d000e4af800310260004197849e800700f44af801f11ba0cb401c888d02b227cc37389770dd21d04028800f003e237407680e1022600044ae830f10aa254c2d58a2703e62dc4170890f09d201244a08003087901464a9801f11ba2234000895d12be16ac01581f3065a2152023c001056900e601c88aa807b0004064403980720c9c46e4039876e0004120402b86da140c07182e080530b140f5807c804b03b400740178c6a2252009c38509e9003e007832f0025003e3f7800f064e207400f882280272074000882d0cca20ba007c82300262054000882d1052162400b8819001e19143f7881f004603843ff8c5b14d6208437086e90dce01244c082050d5a1d044bb882518421e1c2d1848d098e30ac10c8292802f003c06f8819001e004c1998017105e206417a8013102a00044168b031a9220a200bc001105a004c40a8583073a0c4c1e78227105e08ec164400f801e20ba009c331065a1fbc40e844d070e20c2008c00107ad003e41880010cae20b2004c55d140600162c388408007143c6d04001800217c402c800300460cb41938001001200142f88493001e004c00887ef1052316c61580451042012441240118012008c2f88493000200ac26880e1000a0c9c001800f0026009401c803d14d21ba43a083d90d5a06b43708981002203041968017008e00a432c85b712a5011e00085f1000a0c9c01180030926004c01580e1004a00e401e8a690a6e18c200bc37304ee05a40da828f04d60dec05d850706ca005c101403d86e607940f5836504ee02ec14783d2807317c424980010056008c00283270006004c2d08029007230ac4a840398b4218c4014c5f10926000401584d10046038400283270006003c009801109ee00a41b58ac5074a2a3a014c001004a001432c80288057000400480050c35009600280090002186c3e085f1000a002400083270046000c249800f0026004406080e109a200944f986e10dd2260437b86ad0e82290c372838b035a2dfc1ec84c909961ac4284802b071a174c19c80f3028100ae00084d101c227cc374874116fe03043708981071625a43cf86f7000a257c27b8c0f001a34841fa82db0b262eca012c7c1000a016c4af80230f82016c0028327000217c4249800f0022004c1c6851100aa22da008c3b705ea) (ReplayFast.packedGroup 6 0x9ec0ad805919be015448980a502b20ab42cf4079801a07bc0118033019a03144ad85af017e1b5c1d3824d00621da466f81590b3d014e4ad80310ed20efc48640318dd6085403c4003801e214c0078001000e026c006895b0b12008c0f982cd00ce00c437386810472081c11f803f0d7a25dc00180550b42014c1fe843d026a09ec0ad8059014a244c0ab825b0b3d014e0198053024601e619588a880ab16245b0805307fa10f423680ef0bea173408c4053819a0564140403183e628a402980f90f81000e4ad82cd001a162401181f300ce243402a80f900621b9c3408977047233541038003019a0ff421e815b01de01642028913050a0a2409e80a480ab019c011895b121a0b342c481f300a61ba437387410d0225dc11c8cd5040e000c06683fd087a02d407780ed13c624fa029c1f300660c344cc8a2901a21f0405580d3014a021407680cd025e22a2007c023013600340008007001e014c0cf866500960ad40fb85b70066085417a8a850dc21b9c4b489810d021b644bb879f019e09cc034893d00be0154013879d046e0e0c28c4055847e08e4106851880a71994498866500a6012e19588a6800b003406e80050569003e003800101360cac30e82f50066030400686650fc602b415a89990dc2260437b8053025a24f4246805f001e1f04316837d02021b9400b83370412095415e86d100c9003e03380f901a6012c0558111024e0294042800e80a700cc0068665056a26644b4879f020e1b9c4bb80690d021ba43a086e113021f8c479890b01ba0f9408f8c7b022e18fc3098053094e039406b83030a160e140c087d102f6137a025c06701f2034c02580ab152a04cc07480e700f1003609b8055001a023419688d4801b03c4193800c80bb03bc045400d925a228c0788951110a02243ed8503001a0cbc405801d127203bc010c47b0122057a006c885114602244a8836d195a25a43cf86e70d021ba43a086ad01c6140c000894f01e22134476890701ba0cbc405805d09a6008408680d51736003428585f30479023e1138125025204c2046c9510cca03d2044c089064e03c2044c00104a2228c09c81371016023c46a832d12a2023400085b1129e202c442836b05ea24b459d86e70db20cfc04788d5004a1f6c4268ac7058a09bc126813b1176048400d84e9011224e209dc13b02c20d0209cc141065e2352097c12f064104de0088950811b2544008808c80df0514037408d82720234078c14111a9023645d892d0072009419388a312a222141ab87db011a0f4c197832d05ca0c8c405884d003627cc49c86e1026e07244c080491962057a046c92d12a200044a7865706f60c9c4518951110a0d5c3ed832f065a202c4268b9700363094370893901e226040778aef07e2023425f4139827205064a880011a0504e607c8001129e254446a80250cae04c209bc025000207240de843d02aa122a098c13b02be0f4c0ad8322825b03bc1054129827a068a092c13b02b90076070801c8233320c14241058276057a00ec01d179d034e0a880d28157054c05540d381f205141a140c58002032a055c183068102761c6809d07d602aa05fc969017d030e3d1879f0dd602fe3b18b1c813f07dc564409182960504052408d89761012045c13702bd0226077843c810702140b4406f82d209e41a24007800e026a036c1f3142a31ea035c1f30105012e07c825d029a05241a34007800e2352010c4d300ba2f0c52640078122012c3fd8021107621cc017858911b6001c513875f0ed2260437586cf00d6102c19588730f86224417a8cf3025901ae46d8021107600bc4398007144e1da437585ab00961fec0f987c30656098c4488cd9013e195c0bf8a84800f012c3fd8021107600bc2c488db0b5621cc0f9802b00ce1f0c195889100de001c4cc867d0dc21b9c27484ff09de26041028977087a033c5018a090636143c4688517093a043a003c067004221cc1a5837100da001c03580e901160e64099800f05e60442037c2f50b12236c2d581f30056019c06088c914ba1d7c3b489810dd61b3c535830501a2046427e815502c6081c59e865700070564001828501de1012025c02f009616ac46d404b91b6008441d802f10e603840f988c50f8601bc1f683e9009623440318309061a185450187670e8219045e74063898e316c07081f30b12030437086e90dce08143a0897702622d8450184e500c6145a025c06f07c20084439883b18b6232401780e103e616240258b6114060bcc30a842304960c240278c028097044c0108333107600bc43981f30cc603843b486eb061a11e432b804a80df008441d802f0b1221cc0f980e118f61da43b386eb0e820c2418686170c82129a025c0ef025e057a010c873005e23143e188d5009623241f2819701a60cc43fd80e109a6053c46888db0b560a5c4f9847900422dec377402181c20f9426985ab052e29a40f489f306960bd4679806f0cc6053c18780c1011a31fc044873f0d3a1044236865701de12ec01089b9027102ce25187d1043200ea046c4d301c21d9c3a08641095102261fc899708021c5c125866f040e0a42025c0910096034a036c3710249012e46d802f0cae21cc1878089009601b423c88ad005e235446d85ab00021f0c19887fb01c227cc09481210dc223442748981019e03bc0b580bf02ae000a025c02f11aa))) (q (q (ReplayFast.packedGroup 6 0xcc089804518b6023c48687c1009224fc24684c7098100ce00988108033000c00680190532008c1b6800103e600cc05b830d0dd21d0401088a7126201742818bcf127900860138020806700041db803b005b0a54013c1f30b1216ac015401980460db400080030032211c41f850301c60cbc3f8800b024221243e080ef02090066187802306da0004001800d13321ba43a080190226009c08a8931015a0124258893c804f0c3c1b689990dc2260402086e712ee07cc06085890b5632cc5648d470b4610fc04784f30f821354372838b09920afc02b8bea8033000400183b7052a008c00681f3000616ac00bc32f0179003e00b80030532005c00180210046006400b800f0006006c0898001001a07dc1b585b70e8a1b9c4b489770f3e1cdc608806900120c9c3de88a700920c6c0134009801a16dc0fb8115005a185400440198046005c0078003001a00cc01b803f0096162400c404b80061fc41928836807f000c01dc805064a227201bc00310220c9445440338002000c0518325114d006616285b706d607dc0618beb017e25ec05c86d704e609bc0548019049a01fc34a868d00c208bc09d87c0802f008c17a800d001e07dc00180250002005c01988531266014c4ad80e1058a29ac56f86e7040e25dc35e80548067008c00b800105ea003400781f706d616dc4d286e70d0225dc35e802d081600cc423803d043e162416281ed08fe0ae41ae835b02f900ce006800f0b6e07dc17a89a50dce25dc39b86e113020dac0898001061e000c1db8033012e01244248da114ca143c1bd815e8067038417a89a50dce25dc37487410dc226042db836b022600040fb830f043e0124019893d01be12342638da101620604095403381c20bd44d286e712ee1a0437486ad0dc226042db836b03ee16240d781ed013e11fc5c882b9041a1274059402d801a16dc0fb89a50dce25dc39b8681000a0454016884716962402016c1f7134a1b9c4bb85b706d6027c21f80b108fe1a04070802d09de0fb442084db05721a441144017801e000c00b8031865e204200bc00100460bd400681f706d616dc00b840b00261fc43fe80a3100a2b14075806b058a2fbc03680bf0dce13bc5f583ed0f0625dc2728bc70061005e00685b700460dac0008003000a0cbc17a87f1100a20041f2806c801f000c00b800f00370c9c454400f801a000c00780170042008c00d80e1022600e40128001064e229c41b87bd112604c42d581f30b121f04134826303be0d5c27f806d043e0fb4024802780c6227a010c3271139006e1938c95106d005e187800f0226000c01c8025076e003401180c102621f04000801710a624cc022810b01c2243453580490dc21ba449f89810d5a03ec263838b0dca00ea00bc0230006009401c8113061e04c43e08357001a005c15a8071022a24c4022801b07a1005e0018025007204c43e08023001a16ac00b80ef00420d5c0068005004e211c0fa806a804f03840fa8120802f00342d580230006009401c81310f820d5c1db8027108e24a42c4806b002e13a41bd83d30646056c21e40278b560d5c17a80c101c22e5c00f81210dc21ba4373884911ca1f4c27784ff13021ab44bb81f30b1201b4372838b06362e442d1849d007603cc28d401f8182038453a801a802f308436086ef108e25944cc400f8006003c19783270fed003e0018039004a003401180c105ea004c3f88b0710221eb405188050b1216ac09887c100b618b413180c3159201b410f86e10dce02e427484ef093a0f841f283ed093208143408801002e13ac1aa843d001e201a009c32f0005003e287810e8007000c00383310136007c0534003801e001c04d801f0006028c00f8cca8007026c0038003004e00dc0038003001a008c000804b00a61b8437389810d02004c01f80410066013c4534033801a0b346298207006500fe07781088067003401988a9024601ca009c00112b603bc0848023121a012c3738681059a047401f8c5312ee07cc2d189690e121ba43a080e3006603bc1f28a5d023e157c2d6861307b6129c27484f1087a22a40cd820d00260f1201bc09b0a0603bc0068023000207cc33280e300961b8437486e713021d044bb8037009e0424453404f815a04b201bc00d01ba091c0404027800e026c0068003004e00da025c1f3069900de0038003001a0004029832b0002256c01181f3069a1ba43a080e3127e18bc48681f3069a1b9c34082cd04721ba43a080e30c5e25dc3708205130200dc278850103e6168c1668041091a00cc06088f71152139409182f500be1c5c032827d07fe0c4425a403783e60d343738681059a08e4103811d009e25dc3708981091a1ba43a080e3094e0f841ea842704f604d4166804103e600cc454812305ea017c140813d02b20294489815b09ae057c272837b00c9009e04d80230002199449e804b01c6140c24681f3069a1ba43a084a706ce1b9c4bb89690f3e01a434186e113021bac332803701820bd402f80590056077c4e880270c5618a43ce850d099e0f0407f86b7028501662ab86390c3100c6345877d00c2024c05780f6801f20ec6a980468007000c04c80068007003c4298007001e000400180530062026a029c00d0b12256a018c00d004600c402940558b5e0152018c0790582008c033800d12b6032c01885af07fa10f43b48789026a) (ReplayFast.packedGroup 5 0x45400980ad0092007c49e4019807201bc191400f80060e1c003801b1022000c1c380070046038400a8025001a0c3c196885318b629ac02286e1040a2434007804909d210f46c5893e802b000c1c38007001a005400c8001065a008c1938837004e229a00cc0150a06000c1c3800d061e00641158001004600b4013804500e2045400ec01d07a100660018075002b000c1c380070036204401180190002014c187800d01b629ac370898100821b9c4bb86e90d5a01140f98c5b0456000c00a88f7121a003c02484f1127e13942638c2117361412008c6570005002600480030cae008c0018387000e0084008810b00610046008890c8043000c00486570031005e32e8002802300240018657002e102c0018387000e0064197881100461f9c47b832701b20044454401980060e1c01080068023003400485af03de0da416280190dae09cc03d826f168a00a437d858900062b1417a8adf12f601b437086e7041a08244c0868112ee2a1c5e3801104ae1b4c36a86d10d1a19cc04a842b0a0a018407e813f033a06040c2401992d2076a00bc0030012195c0018387000e005c01280231266000c1c38007065a003400c832f064e01240638225001d0066004800d10a60b140018387000e16bc193807c802f000c32e80088023000c04e800c8013000c00683870046002400a85b70c4e011c12980a3010e25a43cf89d10079002601e8023002a011c0018387005e005c1938003070e00bc00880250002003411580130192010c37086e709d208144bb832f01460024024843d1b1624f200bc003070e005c01740038032000a007c85310221f9c4548045003a00ca001c00f00060034011802b045624cc00d832f064e204462d804518562434019c049127d00ae0078021865a214a00cc0110005005e006802300020c9c01e80ad114d0056000895a80270004453400f8142000a002c083170203b2001c005065a000a005c02500720f4a002c001001e000c006802300320da40fb800510a624cc4ad85af058a004c408810b010e243437486e70d5a1d0436c897704e62d7c193804911522d1c49f40058032008c0078003001a001400b800b108e20dc00a805d098e2122005c5b706d2000401088a712620174281800b1279005e0078023002e0062002c00d0b6e07dc1b48001061e0bd400b8113009a1b9c34086d912ee00cc42380970a0600ac005800500922122019c00d0b6e07dc1b4821f006600f41c4858903da00a4504811b016213cc0814033822600040068503004e002c1e88114802f00342db81f7002e000a00cc023001e000c00c89330036003c07187e710a6000c006830f14d6)) (q (ReplayFast.packedGroup 2 0xc1c380070012005401c800f064e00140088076800b000c1c3800f000e002400a8327065a004c00284e900460004006801100e2028c08a80ad00390016012803900160f2405d808501060014076833d006a0a2a005c0250032002a009c003070e001c00a832d064e008c000800f001a1f0402d86570146) (ReplayFast.packedGroup 1 0x1800112b6005c002400380061964002c005126600140288002800b000c1c38007065e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267088 : (runProg 6 (evenMask 217) (s2267088,get4 s2267088 0) p2267088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h90 h92 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267088 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z912 u90 90) u114 114),Z1791,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R Z271 u5 5),(R Z4026 u90 90),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1111,Z2054,Z3335⟩,⟨⟨Z512,(R Z4105 u106 106),Z512,Z512⟩,(R u57 Z1251 57),Z2347,Z3611⟩,⟨(R u7 Z723 7),Z1556,Z2651,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3968,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R Z1867 u116 116),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z330 71),Z4043,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R Z2138 u58 58),Z3388⟩,⟨⟨(R Z570 u28 28),(R Z4128 u126 126),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1375 92),Z2418,Z3654⟩,⟨Z765,Z1588,Z2753,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3987,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z998 92),(R u37 Z1911 37),(R u64 Z3174 64)⟩,⟨⟨(R u71 Z370 71),(R Z4063 u126 126),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,(R (R Z2222 u105 105) u123 123),Z3495⟩,⟨⟨(R Z621 u5 5),Z4146,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2484 u108 108) u128 128),Z3713⟩,⟨Z796,(R u64 Z1616 64),Z2783,Z3908⟩⟩,⟨⟨⟨Z163,Z4009,Z163,Z163⟩,Z1058,(R u37 (R u7 Z1973 7) 37),(R u64 Z3274 64)⟩,⟨⟨Z456,(R Z4085 u106 106),Z456,Z456⟩,Z1220,(R u101 Z2304 101),Z3563⟩,⟨Z688,Z1512,(R Z2566 u58 58),Z3776⟩,⟨(R u65 Z849 65),Z1712,Z2843,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,Z1817,(R u57 Z2921 57)⟩,⟨⟨Z289,(R Z4030 u90 90),Z289,Z289⟩,Z1121,Z2059,Z3351⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,(R (R Z1312 u28 28) u58 58),Z2370,Z3616⟩,⟨(R u71 Z736 71),Z1564,Z2660,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 Z1885 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z335 7),(R Z4048 u126 126),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1163 71),(R Z2143 u58 58),Z3433⟩,⟨⟨(R u92 Z578 92),(R Z4132 u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,(R u124 (R u92 Z1429 92) 124),Z2427,Z3663⟩,⟨Z772,Z1592,Z2762,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1013 92),(R u101 Z1933 101),Z3225⟩,⟨⟨(R u65 Z415 65),Z4067,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1197,Z2228,Z3510⟩,⟨⟨Z635,(R Z4151 u126 126),Z635,Z635⟩,(R (R Z1499 u89 89) u125 125),(R u57 Z2490 57),Z3721⟩,⟨Z800,(R u92 Z1637 92),(R (R Z2804 u114 114) u126 126),Z3915⟩⟩,⟨⟨⟨Z180,Z4013,Z180,Z180⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R u64 Z3284 64)⟩,⟨⟨Z477,Z4089,Z477,Z477⟩,Z1224,Z2329,Z3569⟩,⟨Z700,Z1517,Z2616,Z3783⟩,⟨Z873,Z1729,Z2855,(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3958 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1839,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z304 7),Z4035,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1127,(R u57 Z2074 57),Z3372⟩,⟨⟨Z545,(R Z4114 u106 106),Z545,Z545⟩,Z1358,Z2388,Z3633⟩,⟨(R u71 Z745 71),Z1572,(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,Z977,(R u101 Z1892 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z342 7),Z4053,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),Z2194,Z3443⟩,⟨⟨(R u92 Z589 92),(R Z4136 u106 106),(R u92 Z589 92),(R u92 Z589 92)⟩,(R u124 (R u92 Z1440 92) 124),Z2435,Z3670⟩,⟨Z782,Z1598,Z2768,Z3899⟩⟩,⟨⟨⟨Z153,Z3995,Z153,Z153⟩,Z1028,(R u101 Z1937 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,Z1205,Z2236,Z3519⟩,⟨⟨Z652,(R (R Z4156 u114 114) u126 126),Z652,Z652⟩,Z1504,(R u57 Z2503 57),Z3746⟩,⟨Z805,(R u92 Z1649 92),Z2830,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z186,(R Z4018 u90 90),Z186,Z186⟩,Z1101,Z2033,Z3321⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,Z1229,Z2336,Z3577⟩,⟨Z704,Z1528,Z2639,Z3791⟩,⟨Z878,Z1735,Z2859,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3963,(R u1 Z36 1),(R u1 Z36 1)⟩,Z947,Z1844,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),Z2122,Z3382⟩,⟨⟨Z553,(R Z4120 u114 114),Z553,Z553⟩,(R Z1365 u28 28),Z2411,Z3645⟩,⟨(R u71 Z751 71),Z1581,(R u101 Z2729 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z992 u28 28),(R u101 (R Z1904 u69 69) 101),(R u64 Z3160 64)⟩,⟨⟨(R u71 Z366 71),Z4058,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3454⟩,⟨⟨Z605,(R Z4141 u114 114),Z605,Z605⟩,Z1470,Z2450,Z3707⟩,⟨Z790,Z1608,Z2772,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,Z1051,(R u101 Z1941 101),(R u64 Z3267 64)⟩,⟨⟨Z452,Z4075,Z452,Z452⟩,Z1212,(R u37 Z2278 37),Z3531⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,Z1508,Z2553,Z3762⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1677 1) 37),Z2836,Z3926⟩⟩,⟨⟨⟨Z261,(R Z4022 u90 90),Z261,Z261⟩,Z1105,Z2050,Z3327⟩,⟨⟨Z500,(R Z4100 u126 126),Z500,Z500⟩,(R u57 Z1244 57),Z2342,Z3591⟩,⟨(R u7 Z714 7),(R (R Z1552 u90 90) u126 126),(R (R Z2645 u116 116) u123 123),Z3816⟩,⟨Z884,Z1765,Z2895,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z914 u90 90) u114 114),Z1799,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z285,(R Z4027 u90 90),Z285,Z285⟩,Z1112,Z2055,Z3337⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,(R u57 Z1253 57),Z2348,Z3613⟩,⟨(R u7 Z725 7),Z1558,Z2654,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3971 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z964,(R (R Z1868 u108 108) u116 116),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z331 71),(R Z4044 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),(R Z2140 u58 58),Z3390⟩,⟨⟨(R Z571 u28 28),(R Z4129 u126 126),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1393 u89 89) u123 123),Z2420,Z3656⟩,⟨Z769,Z1589,Z2754,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1001 92),(R u37 Z1912 37),(R Z3183 u58 58)⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,Z1194,Z2224,Z3505⟩,⟨⟨(R Z625 u5 5),(R Z4147 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1496 u89 89) u125 125),(R Z2485 u128 128),Z3715⟩,⟨Z797,(R u64 Z1626 64),Z2795,Z3909⟩⟩,⟨⟨⟨Z164,Z4010,Z164,Z164⟩,Z1064,(R u37 (R u7 Z1974 7) 37),(R u64 Z3278 64)⟩,⟨⟨Z459,(R Z4086 u106 106),Z459,Z459⟩,Z1221,(R u101 Z2311 101),Z3564⟩,⟨Z691,Z1513,(R Z2567 u58 58),Z3778⟩,⟨(R (R Z859 u89 89) u113 113),Z1723,Z2847,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3954 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,Z1818,(R u57 Z2922 57)⟩,⟨⟨Z290,(R (R Z4032 u90 90) u126 126),Z290,Z290⟩,Z1123,Z2060,Z3352⟩,⟨⟨Z538,Z4110,Z538,Z538⟩,(R Z1313 u58 58),(R (R Z2376 u106 106) u126 126),Z3619⟩,⟨(R u71 Z739 71),Z1565,Z2663,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),Z2170,Z3436⟩,⟨⟨(R u92 Z580 92),(R Z4133 u106 106),(R u92 Z580 92),(R u92 Z580 92)⟩,(R u124 (R u92 Z1430 92) 124),Z2430,Z3665⟩,⟨Z775,Z1594,Z2764,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1019 u116 116),(R u101 Z1934 101),Z3237⟩,⟨⟨(R u65 Z418 65),Z4068,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1199,Z2230,Z3512⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,Z1500,(R u57 Z2493 57),Z3722⟩,⟨Z801,(R u92 Z1638 92),(R (R Z2805 u114 114) u126 126),Z3916⟩⟩,⟨⟨⟨Z182,(R Z4015 u126 126),Z182,Z182⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z3317⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4090,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1226,Z2330,Z3570⟩,⟨Z701,Z1518,Z2618,Z3784⟩,⟨Z875,Z1731,Z2856,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3959,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,Z1840,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z305 7),Z4036,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1128,(R u57 Z2080 57),Z3373⟩,⟨⟨Z546,(R Z4115 u106 106),Z546,Z546⟩,(R Z1362 u28 28),Z2395,Z3635⟩,⟨(R u71 Z746 71),Z1577,(R u37 Z2710 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,(R u101 Z1895 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),Z2195,Z3445⟩,⟨⟨(R Z594 u108 108),(R (R Z4138 u106 106) u126 126),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u92 (R Z1441 u90 90) 92),Z2437,Z3689⟩,⟨Z785,Z1600,Z2769,Z3900⟩⟩,⟨⟨⟨Z155,(R Z3997 u126 126),Z155,Z155⟩,(R Z1044 u5 5),(R u101 Z1938 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z443,Z4072,Z443,Z443⟩,Z1206,Z2238,Z3521⟩,⟨⟨Z667,(R Z4157 u114 114),Z667,Z667⟩,Z1505,Z2511,Z3752⟩,⟨Z806,(R Z1656 u128 128),Z2832,Z3923⟩⟩,⟨⟨⟨Z188,(R Z4019 u90 90),Z188,Z188⟩,Z1102,Z2035,Z3322⟩,⟨⟨Z496,Z4095,Z496,Z496⟩,Z1233,Z2339,Z3578⟩,⟨Z705,Z1529,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3792⟩,⟨Z879,Z1751,(R u64 Z2874 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3964,(R u1 Z37 1),(R u1 Z37 1)⟩,Z950,Z1851,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),Z2126,Z3384⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,(R Z1366 u28 28),Z2412,Z3651⟩,⟨Z758,Z1582,(R u101 Z2736 101),Z3874⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,(R Z994 u28 28),Z1905,(R u64 Z3161 64)⟩,⟨⟨(R u71 Z367 71),(R Z4059 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3456⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,Z1472,Z2457,Z3708⟩,⟨Z791,Z1609,Z2773,(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z160,Z4002,Z160,Z160⟩,Z1053,Z1957,(R u64 Z3268 64)⟩,⟨⟨Z453,(R Z4077 u126 126),Z453,Z453⟩,Z1215,(R u37 Z2291 37),Z3545⟩,⟨⟨Z681,(R Z4163 u126 126),Z681,Z681⟩,Z1509,(R Z2562 u58 58),Z3763⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1678 1) 37),Z2837,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z264,(R Z4023 u90 90),Z264,Z264⟩,Z1106,Z2051,Z3328⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,(R u57 Z1245 57),Z2343,Z3593⟩,⟨(R u7 Z716 7),Z1553,(R (R Z2646 u113 113) u123 123),Z3818⟩,⟨Z885,Z1773,(R (R Z2906 u116 116) u128 128),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3951 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z916 u90 90) u114 114),Z1813,(R u57 Z2919 57)⟩,⟨⟨Z287,(R (R Z4028 u90 90) u114 114),Z287,Z287⟩,Z1115,Z2056,Z3339⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,(R (R Z1310 u28 28) u58 58),Z2353,Z3614⟩,⟨Z728,Z1559,Z2657,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R (R Z1869 u108 108) u116 116),(R u57 Z3015 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4045,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),(R Z2141 u58 58),Z3427⟩,⟨⟨(R Z572 u28 28),Z4130,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1426 92),Z2421,Z3658⟩,⟨Z770,Z1590,Z2758,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1004 92),(R u37 Z1913 37),Z3211⟩,⟨⟨Z387,Z4065,Z387,Z387⟩,Z1195,Z2225,Z3508⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,(R Z1497 u125 125),(R (R Z2486 u108 108) u128 128),Z3716⟩,⟨Z798,(R Z1627 u28 28),(R (R Z2800 u114 114) u126 126),Z3910⟩⟩,⟨⟨⟨Z178,(R Z4011 u114 114),Z178,Z178⟩,Z1067,(R u101 (R u71 Z1988 71) 101),(R u64 Z3279 64)⟩,⟨⟨Z460,Z4087,Z460,Z460⟩,Z1222,(R u101 Z2317 101),Z3566⟩,⟨Z696,Z1515,Z2594,Z3780⟩,⟨Z864,Z1726,Z2850,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1822,(R u57 Z2923 57)⟩,⟨⟨Z293,(R Z4033 u90 90),Z293,Z293⟩,Z1125,(R u57 Z2067 57),Z3353⟩,⟨⟨Z540,(R Z4112 u126 126),Z540,Z540⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2380 u106 106) u126 126),Z3620⟩,⟨(R u71 Z740 71),Z1566,Z2666,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,Z973,(R u101 Z1889 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z340 7),Z4050,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2191,Z3437⟩,⟨⟨(R u92 Z584 92),(R (R Z4134 u106 106) u114 114),(R u92 Z584 92),(R u92 Z584 92)⟩,(R u124 (R u92 Z1438 92) 124),Z2432,Z3666⟩,⟨Z776,Z1595,Z2765,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3993 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u101 Z1935 101),Z3257⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1200,Z2232,Z3514⟩,⟨⟨(R Z647 u69 69),(R Z4153 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1501,(R u57 Z2497 57),Z3724⟩,⟨Z802,(R u92 Z1643 92),Z2806,Z3919⟩⟩,⟨⟨⟨Z183,Z4016,Z183,Z183⟩,Z1091,Z2011,Z3318⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4091 u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1227,Z2332,Z3572⟩,⟨Z702,Z1519,Z2619,Z3786⟩,⟨Z876,Z1732,Z2857,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,Z1842,(R u57 Z2927 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4037,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,Z2118,Z3375⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,(R Z1363 u28 28),Z2406,Z3642⟩,⟨(R u71 Z748 71),Z1579,(R u37 Z2719 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3981 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z986,(R u101 Z1896 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z364 71),(R Z4056 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),Z2196,Z3446⟩,⟨⟨Z599,(R Z4139 u106 106),Z599,Z599⟩,Z1447,(R u64 Z2438 64),Z3691⟩,⟨Z787,Z1604,Z2770,Z3901⟩⟩,⟨⟨⟨Z156,Z3998,Z156,Z156⟩,(R Z1046 u5 5),(R u101 Z1939 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z444,(R Z4073 u114 114),Z444,Z444⟩,Z1209,Z2241,Z3524⟩,⟨⟨Z675,Z4158,Z675,Z675⟩,Z1506,Z2542,Z3756⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2833,Z3924⟩⟩,⟨⟨⟨Z191,(R Z4020 u90 90),Z191,Z191⟩,Z1103,Z2048,Z3324⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R u57 Z1239 57),Z2340,Z3579⟩,⟨(R u7 Z710 7),Z1534,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3808⟩,⟨Z880,(R (R Z1762 u106 106) u114 114),Z2882,(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R (R Z1865 u108 108) u116 116),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z327 71),(R Z4041 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z2128,Z3385⟩,⟨⟨(R Z567 u28 28),Z4124,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1372 92),Z2414,Z3652⟩,⟨Z759,Z1583,(R u101 Z2742 101),Z3875⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R Z995 u28 28),(R u37 Z1906 37),Z3167⟩,⟨⟨(R u71 Z368 71),Z4060,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3463⟩,⟨⟨Z611,Z4143,Z611,Z611⟩,Z1487,Z2463,Z3710⟩,⟨Z794,(R u64 Z1610 64),Z2776,Z3905⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z1054,(R u37 (R u7 Z1962 7) 37),(R u64 Z3272 64)⟩,⟨⟨Z454,Z4078,Z454,Z454⟩,Z1217,(R u37 Z2294 37),Z3546⟩,⟨⟨Z682,Z4164,Z682,Z682⟩,Z1510,(R Z2563 u58 58),Z3769⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2839,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z267,(R Z4024 u90 90),Z267,Z267⟩,Z1107,Z2052,Z3333⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,(R u57 Z1248 57),Z2345,Z3601⟩,⟨(R u7 Z720 7),Z1554,Z2648,Z3820⟩,⟨Z891,Z1787,(R (R Z2907 u116 116) u128 128),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,Z1814,(R u57 Z2920 57)⟩,⟨⟨Z288,(R Z4029 u90 90),Z288,Z288⟩,Z1118,Z2057,Z3341⟩,⟨⟨Z526,(R Z4108 u114 114),Z526,Z526⟩,(R (R Z1311 u28 28) u58 58),Z2359,Z3615⟩,⟨(R u71 Z733 71),Z1560,Z2659,Z3830⟩⟩,⟨⟨⟨Z61,Z3973,Z61,Z61⟩,Z968,(R (R Z1870 u108 108) u116 116),(R u57 Z3106 57)⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,(R u71 Z1161 71),(R Z2142 u58 58),Z3432⟩,⟨⟨(R u92 Z575 92),Z4131,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u124 (R u92 Z1427 92) 124),Z2424,Z3661⟩,⟨Z771,Z1591,Z2760,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1010 92),(R u101 Z1932 101),(R u64 Z3221 64)⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,Z2227,Z3509⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2487 u108 108) u128 128),Z3718⟩,⟨Z799,(R u92 Z1633 92),(R (R Z2801 u114 114) u126 126),Z3913⟩⟩,⟨⟨⟨Z179,Z4012,Z179,Z179⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u64 Z3280 64)⟩,⟨⟨Z467,Z4088,Z467,Z467⟩,Z1223,(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨Z699,Z1516,Z2615,Z3782⟩,⟨Z868,Z1727,Z2853,(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1828,(R u57 Z2924 57)⟩,⟨⟨(R Z296 u69 69),Z4034,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1126,(R u57 Z2070 57),Z3359⟩,⟨⟨Z541,Z4113,Z541,Z541⟩,Z1341,Z2382,Z3632⟩,⟨(R u71 Z742 71),Z1571,Z2700,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z974,(R u101 Z1891 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),Z2193,Z3439⟩,⟨⟨(R u92 Z586 92),(R Z4135 u106 106),(R u92 Z586 92),(R u92 Z586 92)⟩,(R u124 (R u92 Z1439 92) 124),Z2434,Z3668⟩,⟨Z777,Z1597,Z2766,Z3896⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z1025,(R u101 Z1936 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4070 u106 106),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1201,Z2234,Z3515⟩,⟨⟨(R Z651 u69 69),(R Z4154 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1502,(R u57 Z2499 57),Z3739⟩,⟨Z804,(R u92 Z1644 92),Z2813,(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z185,(R Z4017 u90 90),Z185,Z185⟩,Z1098,Z2030,Z3319⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4092 u114 114),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1228,Z2335,Z3574⟩,⟨Z703,Z1521,Z2620,Z3789⟩,⟨Z877,Z1734,Z2858,Z3939⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3962 u90 90),Z35,Z35⟩,Z940,Z1843,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z319 71),Z4038,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1132 7),Z2119,Z3380⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,(R Z1364 u28 28),Z2409,Z3644⟩,⟨(R u71 Z749 71),Z1580,Z2722,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z991 u28 28),(R u101 Z1901 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z365 71),Z4057,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),Z2214,Z3449⟩,⟨⟨Z602,Z4140,Z602,Z602⟩,Z1469,Z2439,Z3696⟩,⟨Z788,Z1606,Z2771,Z3902⟩⟩,⟨⟨⟨Z158,(R Z3999 u90 90),Z158,Z158⟩,(R Z1049 u5 5),(R u101 Z1940 101),(R u64 Z3266 64)⟩,⟨⟨Z450,Z4074,Z450,Z450⟩,Z1210,Z2276,Z3530⟩,⟨⟨Z679,(R Z4160 u126 126),Z679,Z679⟩,Z1507,Z2547,Z3757⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),Z2834,Z3925⟩⟩,⟨⟨⟨Z247,(R Z4021 u90 90),Z247,Z247⟩,Z1104,Z2049,Z3325⟩,⟨⟨Z499,(R Z4099 u126 126),Z499,Z499⟩,(R u57 Z1242 57),Z2341,Z3589⟩,⟨(R u7 Z713 7),Z1540,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3811⟩,⟨Z882,(R (R Z1763 u106 106) u114 114),Z2888,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R Z1866 u108 108),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),Z2135,Z3386⟩,⟨⟨(R Z569 u28 28),Z4125,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1373 92),Z2415,Z3653⟩,⟨Z764,Z1586,(R (R Z2748 u113 113) u125 125),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z996 u28 28),(R u37 Z1910 37),(R u64 Z3172 64)⟩,⟨⟨(R u71 Z369 71),Z4061,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,(R (R Z2221 u108 108) u123 123),Z3469⟩,⟨⟨Z612,(R Z4145 u126 126),Z612,Z612⟩,(R Z1494 u89 89),(R (R Z2482 u108 108) u128 128),Z3712⟩,⟨Z795,(R u64 Z1615 64),Z2777,Z3906⟩⟩,⟨⟨⟨Z162,(R Z4008 u106 106),Z162,Z162⟩,Z1056,(R u37 (R u7 Z1971 7) 37),(R u64 Z3273 64)⟩,⟨⟨Z455,Z4080,Z455,Z455⟩,Z1219,Z2299,Z3550⟩,⟨⟨Z683,(R Z4167 u126 126),Z683,Z683⟩,Z1511,(R Z2565 u58 58),Z3775⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z2841,Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4025 u90 90) u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1109,Z2053,Z3334⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,(R u57 Z1250 57),Z2346,Z3610⟩,⟨(R u7 Z722 7),Z1555,Z2650,Z3823⟩,⟨Z902,Z1788,(R Z2909 u128 128),Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267088 ok2267088)
