import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 286739) (lf 127005875364007) (lf 53331750363153) (lf 3522871)) (node (lf 5570224147) (lf 1450033) (lf 6510338139) (lf 3252619)) (node (lf 1946378259) (lf 855785096552431766) (lf 1080992019110232232) (lf 1946378259)) (node (lf 7084274890716363292816) (lf 35738356162593) (lf 3252619) (lf 7084274890716363292816))) (node (node (lf 1122313) (lf 8560118009301034123428) (lf 6107619411) (lf 3227975)) (node (lf 86321931657363) (lf 106114751783085) (lf 6913040483) (lf 100067101294636)) (node (lf 8117414155484147122316) (lf 1414164371881738282) (lf 15906676909) (lf 8117414155484147122316)) (node (lf 55528894275619) (lf 869298094524989600) (lf 3162383) (lf 55528894275619))) (node (node (lf 110512261177481) (lf 59926403964941) (lf 6376054807) (lf 3277151)) (node (lf 6641530511650192507012) (lf 434227) (lf 1892455) (lf 1884262)) (node (lf 12819095703) (lf 12953559221) (lf 13577312605488510992432) (lf 12819095703)) (node (lf 125906229436579) (lf 1630279) (lf 3391773) (lf 125906229436579))) (node (node (lf 11678236816) (lf 7449485359) (lf 6510157849) (lf 3539307)) (node (lf 118209782210711) (lf 103366442524836) (lf 57731273269289) (lf 118209782210711)) (node (lf 88521357631641) (lf 4362592311) (lf 974935) (lf 88521357631641)) (node (lf 56627600613411) (lf 1044945627757707400) (lf 3326251) (lf 56627600613411)))) (node (node (node (lf 1335443) (lf 1384489) (lf 15101206729) (lf 3522875)) (node (lf 84672462880915) (lf 35737416622121) (lf 12913153249393756520478) (lf 3416479)) (node (lf 87421711769747) (lf 101717107974297) (lf 7449960491) (lf 87421711769747)) (node (lf 2885984291) (lf 11806208975238779502624) (lf 3391749) (lf 2885984291))) (node (node (lf 40134925950981) (lf 8560118009301034107016) (lf 5704933445) (lf 3195211)) (node (lf 117108525670547) (lf 106114751766697) (lf 6913024035) (lf 1474612)) (node (lf 6375612447) (lf 1548349) (lf 7584211051) (lf 6375612447)) (node (lf 29139809902597) (lf 55530236715013) (lf 3293455) (lf 29139809902597))) (node (node (lf 1155085) (lf 90673421238059478307602444) (lf 14899929238) (lf 3490145)) (node (lf 30238247673875) (lf 3691405347) (lf 108203214782563847118569510) (lf 30238247673875)) (node (lf 35736342749213) (lf 103915996946589) (lf 1085498367919587536) (lf 35736342749213)) (node (lf 99517145063557) (lf 14362935495) (lf 3211559) (lf 99517145063557))) (node (node (lf 82209907429036952849055752) (lf 7449468967) (lf 53332555817045) (lf 3285391)) (node (lf 1253401) (lf 1499191) (lf 62129453998121) (lf 1253401)) (node (lf 123705863954585) (lf 4228309023) (lf 1941693) (lf 123705863954585)) (node (lf 56628540137507) (lf 22146793562) (lf 3522861) (lf 56628540137507)))) (node (node (node (lf 78582687194285503361908741) (lf 10920940892388331913224) (lf 15101206673) (lf 3440961)) (node (lf 15944596496389) (lf 62125695672361) (lf 1843297) (lf 3441023)) (node (lf 15944730714125) (lf 106115288703145) (lf 59930565189677) (lf 15944730714125)) (node (lf 11208532131) (lf 106115691421857) (lf 3482023) (lf 11208532131))) (node (node (lf 9740205143287027277828) (lf 7181017131) (lf 12544200348022960848916) (lf 3293521)) (node (lf 117108525703317) (lf 132504104607917) (lf 13134550210374361710628) (lf 116561655005256)) (node (lf 6375596055) (lf 4094074925) (lf 7449960551) (lf 6375596055)) (node (lf 55528894341157) (lf 15369576645) (lf 3211543) (lf 55528894341157))) (node (node (lf 95118293082253) (lf 8707655931444491223180) (lf 5839167561) (lf 3424613)) (node (lf 10256777031044749778962) (lf 11363464594523139899412) (lf 127558852591782) (lf 10256777031044749778962)) (node (lf 53328528777241) (lf 864795044384964764) (lf 1085497268139327664) (lf 53328528777241)) (node (lf 125906229502117) (lf 40136939708425) (lf 3326247) (lf 125906229502117))) (node (node (lf 11879456905) (lf 12819243183) (lf 15101305045) (lf 3408241)) (node (lf 6789122479188201341064) (lf 11437512780695877238806) (lf 132506789404873) (lf 6789122479188201341064)) (node (lf 123705863938201) (lf 4228309023) (lf 210014640652350) (lf 123705863938201)) (node (lf 96218610196643) (lf 1810629) (lf 3424565) (lf 96218610196643)))) (node (node (node (lf 11074117765) (lf 97318121824393) (lf 132506252353681) (lf 3547567)) (node (lf 29139004465157) (lf 62126769446953) (lf 123709958095008) (lf 94568469331996)) (node (lf 103914654638229) (lf 864792845495992488) (lf 16175177957) (lf 103914654638229)) (node (lf 24741763391523) (lf 7121298999747529801888) (lf 3383707) (lf 24741763391523))) (node (node (lf 110511187370117) (lf 11678351531) (lf 14295793812) (lf 3359067)) (node (lf 99516339626117) (lf 132504104607889) (lf 129757943210148) (lf 1736788)) (node (lf 14966595743) (lf 35738221977629) (lf 16108085422) (lf 14966595743)) (node (lf 99517145063587) (lf 125907571875973) (lf 3326231) (lf 99517145063587))) (node (node (lf 148437157003280) (lf 1433647) (lf 5839069209) (lf 3408231)) (node (lf 118208171548823) (lf 11363464594523139899412) (lf 57731273498697) (lf 118208171548823)) (node (lf 35736342700049) (lf 4362592287) (lf 811091) (lf 35736342700049)) (node (lf 8412526040113556504708) (lf 128106595147913) (lf 3522857) (lf 8412526040113556504708))) (node (node (lf 14027202705) (lf 12819226791) (lf 1810645) (lf 3359091)) (node (lf 828750302635278472) (lf 855785096552431766) (lf 132506789388457) (lf 828750302635278472)) (node (lf 106113677861009) (lf 105565935550622) (lf 3162371) (lf 106113677861009)) (node (lf 127005338443943) (lf 1941645) (lf 3359031) (lf 127005338443943))))) (node (node (node (node (lf 141839281831940) (lf 819750800968704162) (lf 62127843385361) (lf 3359035)) (node (lf 10134659219) (lf 26941189365801) (lf 6510338135) (lf 3449251)) (node (lf 6107144219) (lf 104465886920854) (lf 1080992018976014504) (lf 6107144219)) (node (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 3293443) (lf 8265006124671624773776))) (node (node (lf 40133315338245) (lf 8560081976655523119240) (lf 5839151123) (lf 3260743)) (node (lf 99516071190675) (lf 106114751783081) (lf 7181475939) (lf 125355869110316)) (node (lf 8117414157133615890572) (lf 1414164371881738266) (lf 15906676909) (lf 8117414157133615890572)) (node (lf 29140078370853) (lf 1613893) (lf 3211535) (lf 29140078370853))) (node (node (lf 110512261243017) (lf 59926672416805) (lf 122609976533143) (lf 3293535)) (node (lf 7822122132367603810436) (lf 3557187619) (lf 108203214782563847118798918) (lf 1966192)) (node (lf 14966579351) (lf 106115557073053) (lf 111225344864161882050265136) (lf 14966579351)) (node (lf 99517413531813) (lf 56630687899719) (lf 3490077) (lf 99517413531813))) (node (node (lf 1187857) (lf 3154468903) (lf 6376087579) (lf 3178861)) (node (lf 819742003801809042) (lf 103366442524820) (lf 62129454227529) (lf 819742003801809042)) (node (lf 106113677910173) (lf 4362592303) (lf 974903) (lf 106113677910173)) (node (lf 30239724216359) (lf 1044949476249747592) (lf 3391789) (lf 30239724216359)))) (node (node (node (lf 10872832132) (lf 10920940892388331929636) (lf 16174948553) (lf 3350935)) (node (lf 1220629) (lf 62126769446959) (lf 123710025162911) (lf 3359103)) (node (lf 10604470418) (lf 106115288719529) (lf 13355938164705535475754) (lf 10604470418)) (node (lf 2886000675) (lf 1441187619047604256) (lf 3416479) (lf 2886000675))) (node (node (lf 22541666230281) (lf 1400875) (lf 46734814781461) (lf 3244363)) (node (lf 117110136283283) (lf 97318390276241) (lf 1876069) (lf 123157516910646)) (node (lf 2080595991) (lf 4362575925) (lf 62129856929839) (lf 2080595991)) (node (lf 55528894308389) (lf 55531042021381) (lf 3326223) (lf 55528894308389))) (node (node (lf 24740957921293) (lf 97318390243469) (lf 14430027926) (lf 3514795)) (node (lf 30238650343447) (lf 3691405331) (lf 131407277777095) (lf 30238650343447)) (node (lf 35736342749209) (lf 12685058221) (lf 1085498367919587504) (lf 35736342749209)) (node (lf 125906229469349) (lf 15436677319) (lf 3227943) (lf 125906229469349))) (node (node (lf 9731940489) (lf 7449600047) (lf 53332555816989) (lf 3309935)) (node (lf 84122774184073) (lf 11437260579116744491030) (lf 132506789404901) (lf 84122774184073)) (node (lf 123708011454623) (lf 516151) (lf 1810621) (lf 123708011454623)) (node (lf 56628540203047) (lf 1712325) (lf 3359023) (lf 56628540203047)))) (node (node (node (lf 9463472261) (lf 97318121824421) (lf 132506252353737) (lf 3473729)) (node (lf 29139004497941) (lf 35737416605713) (lf 6510338081) (lf 3473791)) (node (lf 85835946946058649289785356) (lf 106115288703129) (lf 62129722662957) (lf 85835946946058649289785356)) (node (lf 11476983971) (lf 106115557171377) (lf 3514795) (lf 11476983971))) (node (node (lf 84122371432581) (lf 7181033515) (lf 14765695172) (lf 3342673)) (node (lf 99516071190661) (lf 106114751733905) (lf 13134568224772871192612) (lf 117661166649416)) (node (lf 10805829787) (lf 4094074909) (lf 7449927727) (lf 10805829787)) (node (lf 55528357404677) (lf 13490495621) (lf 3227927) (lf 55528357404677))) (node (node (lf 10537279629) (lf 8707709976289488486540) (lf 5839167513) (lf 3457381)) (node (lf 100615582834835) (lf 1387141674136125476) (lf 130857387475110) (lf 100615582834835)) (node (lf 35736342732817) (lf 1564735) (lf 974947) (lf 35736342732817)) (node (lf 125906229436549) (lf 44535120453641) (lf 3375401) (lf 125906229436549))) (node (node (lf 14026940553) (lf 16040468655) (lf 123709890928797) (lf 3441009)) (node (lf 720660063086346376) (lf 11437512784544503480342) (lf 132506789404841) (lf 720660063086346376)) (node (lf 106113677893777) (lf 106115691372719) (lf 210014640521278) (lf 106113677893777)) (node (lf 100616656707747) (lf 1941701) (lf 3473717) (lf 100616656707747)))) (node (node (node (lf 11074183301) (lf 128105521160357) (lf 5839167571) (lf 3178821)) (node (lf 46731190509573) (lf 62125695639569) (lf 1013431976714698912) (lf 105563585773596)) (node (lf 6936696433977169445004) (lf 864792845495894168) (lf 1974509) (lf 6936696433977169445004)) (node (lf 29139809902627) (lf 869299194305118384) (lf 3227913) (lf 29139809902627))) (node (node (lf 110512261111941) (lf 1417261) (lf 120960574849172) (lf 3391835)) (node (lf 117108525670533) (lf 7084346957107568115856) (lf 127558718357668) (lf 1753174)) (node (lf 10671579287) (lf 35738221912093) (lf 16040902830) (lf 10671579287)) (node (lf 125905424130211) (lf 15369674949) (lf 3195163) (lf 125905424130211))) (node (node (lf 1302673) (lf 3288719403) (lf 6510256201) (lf 3424615)) (node (lf 118209782161559) (lf 1387141674136010772) (lf 57731273498665) (lf 118209782161559)) (node (lf 53330676293657) (lf 532543) (lf 811059) (lf 53330676293657)) (node (lf 8412526040113757855876) (lf 1044949476249747652) (lf 3195179) (lf 8412526040113757855876))) (node (node (lf 7674638256168252833928) (lf 16040452263) (lf 14832803997) (lf 3391859)) (node (lf 828750302635262088) (lf 104465954168998) (lf 128108474212521) (lf 828750302635262088)) (node (lf 123705863905425) (lf 105565935485086) (lf 3187075) (lf 123705863905425)) (node (lf 127005875314855) (lf 1062970472298741900) (lf 3408183) (lf 127005875314855))))) (node (node (node (node (lf 1204357) (lf 1035923583082487970) (lf 62128917192721) (lf 3391803)) (node (lf 10403094675) (lf 35737416622125) (lf 6510338079) (lf 3187075)) (node (lf 6107160603) (lf 106115288719541) (lf 7315742763) (lf 6107160603)) (node (lf 8265006124671624741008) (lf 1441187619047702576) (lf 3318163) (lf 8265006124671624741008))) (node (node (lf 22541666164741) (lf 8560118005452542083208) (lf 12470404365078758055954) (lf 3342663)) (node (lf 117108257235091) (lf 132503030849705) (lf 6778806307) (lf 1409068)) (node (lf 2214846491) (lf 1414163271698956314) (lf 1941677) (lf 2214846491)) (node (lf 24741763391493) (lf 55531042054213) (lf 3244303) (lf 24741763391493))) (node (node (lf 756688309946753156) (lf 90673421238059478307651620) (lf 14899929286) (lf 3318163)) (node (lf 7822230220957683957892) (lf 3557187603) (lf 108203214782563847118798886) (lf 7822230220957683957892)) (node (lf 14966841503) (lf 12953559213) (lf 13577312605488242360368) (lf 14966841503)) (node (lf 95119098552453) (lf 179226167279687) (lf 3178785) (lf 95119098552453))) (node (node (lf 3288473609) (lf 7449468971) (lf 12765570287955625000986) (lf 3211631)) (node (lf 963857191877664914) (lf 101167217803412) (lf 62129454227497) (lf 963857191877664914)) (node (lf 123705863954589) (lf 4362592287) (lf 7986798647) (lf 123705863954589)) (node (lf 56628003282983) (lf 1044949476249731208) (lf 3440941) (lf 56628003282983)))) (node (node (node (lf 1089541) (lf 89464347790445215167578120) (lf 14027399313) (lf 3375425)) (node (lf 29139004465171) (lf 35737416605737) (lf 15034212510) (lf 3383707)) (node (lf 1286173) (lf 106115288719513) (lf 1941613) (lf 1286173)) (node (lf 6644097059) (lf 1441187618913386528) (lf 3449251) (lf 6644097059))) (node (node (lf 40134926016521) (lf 3154485291) (lf 5704818709) (lf 3342667)) (node (lf 86321931657349) (lf 132503030833321) (lf 13134568226422340206660) (lf 1490998)) (node (lf 6375596059) (lf 4362575917) (lf 7584211047) (lf 6375596059)) (node (lf 55528088969221) (lf 1459212463588810756) (lf 3457297) (lf 55528088969221))) (node (node (lf 24740957888517) (lf 6936768500368374268044) (lf 122060220711062) (lf 3375461)) (node (lf 47832447000599) (lf 417827) (lf 130857454854342) (lf 47832447000599)) (node (lf 53330676293663) (lf 12685058205) (lf 1085498367919390896) (lf 53330676293663)) (node (lf 125905424130181) (lf 15436792007) (lf 3260711) (lf 125905424130181))) (node (node (lf 10805715085) (lf 91277957943850287122169894) (lf 53332555767837) (lf 3342703)) (node (lf 101715094462613) (lf 11437512784544503578662) (lf 128108608659657) (lf 101715094462613)) (node (lf 88521223381137) (lf 516143) (lf 15839494332) (lf 88521223381137)) (node (lf 10847144907794660253730) (lf 1810641) (lf 3375413) (lf 10847144907794660253730)))) (node (node (node (lf 10000343173) (lf 92919941079177) (lf 123709085524113) (lf 3506497)) (node (lf 46731190542357) (lf 62126769446957) (lf 12986944728738600452128) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 101716973658265) (lf 1639371844329750572) (lf 85837127663781805736280084)) (node (lf 93469629776035) (lf 106115557171361) (lf 3522821) (lf 93469629776035))) (node (node (lf 92918464454789) (lf 10994736874783114616866) (lf 120960574849172) (lf 3227987)) (node (lf 117108257235077) (lf 132504104607913) (lf 13134568226422339960868) (lf 1638472)) (node (lf 10805829783) (lf 4094009373) (lf 13503521126143666995246) (lf 10805829783)) (node (lf 55528894275589) (lf 125908377215173) (lf 3277079) (lf 55528894275589))) (node (node (lf 95118293049477) (lf 8707709974640019669132) (lf 6510272585) (lf 3539301)) (node (lf 118207768879251) (lf 1387141674136125460) (lf 1908841) (lf 118207768879251)) (node (lf 53328528777233) (lf 4362592311) (lf 974931) (lf 53328528777233)) (node (lf 8412526040113757855906) (lf 44535120437257) (lf 3424553) (lf 8412526040113757855906))) (node (node (lf 11879587985) (lf 11745452199) (lf 1843421) (lf 3457393)) (node (lf 828750302635278484) (lf 93696104730988573316399126) (lf 128108608430249) (lf 828750302635278484)) (node (lf 123705863938193) (lf 106115691372703) (lf 210014103650366) (lf 123705863938193)) (node (lf 127004935774371) (lf 1613965) (lf 3506485) (lf 127004935774371)))) (node (node (node (lf 13221666949) (lf 128105521225897) (lf 6107603027) (lf 3227973)) (node (lf 46732801187861) (lf 62126769446929) (lf 123709957996704) (lf 1277980)) (node (lf 8117414157133615939732) (lf 864792845361676440) (lf 16175177901) (lf 8117414157133615939732)) (node (lf 55528088969251) (lf 869299194305118368) (lf 3326217) (lf 55528088969251))) (node (node (lf 92919001391241) (lf 59926672416811) (lf 1761367) (lf 3539291)) (node (lf 117110136348821) (lf 8855234388183685070992) (lf 129757741613220) (lf 1835104)) (node (lf 12819095707) (lf 33538661785629) (lf 1974385) (lf 12819095707)) (node (lf 99517413499043) (lf 15369543813) (lf 3244315) (lf 99517413499043))) (node (node (lf 1433745) (lf 3288719399) (lf 6510256153) (lf 3457383)) (node (lf 100615985488019) (lf 103915996881045) (lf 62129454243913) (lf 100615985488019)) (node (lf 53330676293649) (lf 35738356211759) (lf 1666396739890462770) (lf 53330676293649)) (node (lf 1368103) (lf 936859236700815496) (lf 3244331) (lf 1368103))) (node (node (lf 1204243) (lf 16040583343) (lf 1810589) (lf 3424627)) (node (lf 1269787) (lf 104465954168982) (lf 132506789159081) (lf 1269787)) (node (lf 123708011454617) (lf 105015575691422) (lf 3195139) (lf 123708011454617)) (node (lf 100617059360931) (lf 1712209) (lf 3424567) (lf 100617059360931))))) (node (node (node (node (lf 1335429) (lf 1035927981531652258) (lf 1513262256791027728) (lf 3440955)) (node (lf 10403111059) (lf 62125695688749) (lf 6376054815) (lf 3219847)) (node (lf 10404368998033204142098) (lf 101717107974313) (lf 7449960547) (lf 10404368998033204142098)) (node (lf 1335331) (lf 1441187619047702560) (lf 3350935) (lf 1335331))) (node (node (lf 40133852209157) (lf 8560118009301034123400) (lf 1744981) (lf 3162443)) (node (lf 99516339626131) (lf 132504104607919) (lf 7181492323) (lf 116560312827956)) (node (lf 4228128799) (lf 1414164371210584090) (lf 1957999) (lf 4228128799)) (node (lf 55528357437477) (lf 46734143692805) (lf 3260687) (lf 55528357437477))) (node (node (lf 900812294115631236) (lf 90673421238057828838834188) (lf 122060220711062) (lf 3342687)) (node (lf 1237015) (lf 450611) (lf 108203214755541699262988326) (lf 1237015)) (node (lf 1318945) (lf 12953559197) (lf 13577312604388730732592) (lf 1318945)) (node (lf 125905692598437) (lf 127008023060679) (lf 3359011) (lf 125905692598437))) (node (node (lf 3288604689) (lf 4228243495) (lf 1810525) (lf 3260783)) (node (lf 963870386419851410) (lf 103366241058964) (lf 57731139051561) (lf 963870386419851410)) (node (lf 106113677910169) (lf 4228309039) (lf 7986667575) (lf 106113677910169)) (node (lf 56628540153895) (lf 876635) (lf 3457325) (lf 56628540153895)))) (node (node (node (lf 4630618117) (lf 10920940888539839889416) (lf 16175079633) (lf 3408193)) (node (lf 46732801122323) (lf 26941055115281) (lf 14967029918) (lf 3408255)) (node (lf 18143888236565) (lf 101717107875993) (lf 62129722712165) (lf 18143888236565)) (node (lf 87650737709102135901454371) (lf 106115691421873) (lf 3457285) (lf 87650737709102135901454371))) (node (node (lf 40134926082057) (lf 3020251171) (lf 51132995510293) (lf 3244369)) (node (lf 99516339658901) (lf 106114751766673) (lf 13134568226422340206628) (lf 1572928)) (node (lf 4228112407) (lf 4362575901) (lf 7584210991) (lf 4228112407)) (node (lf 29140078338053) (lf 14295834821) (lf 3490065) (lf 29140078338053))) (node (node (lf 1206980094371930116) (lf 8707709976289488486564) (lf 6510272597) (lf 3391845)) (node (lf 47832446984211) (lf 1482805) (lf 130857454854310) (lf 47832446984211)) (node (lf 35736342732825) (lf 12684992669) (lf 1085498367650955440) (lf 35736342732825)) (node (lf 99517413499013) (lf 1646665) (lf 3309863) (lf 99517413499013))) (node (node (lf 10805715081) (lf 11879702695) (lf 15101305045) (lf 3375473)) (node (lf 88520954929289) (lf 11437512784544503578646) (lf 128108608659625) (lf 88520954929289)) (node (lf 106113677893785) (lf 516127) (lf 210014640652382) (lf 106113677893785)) (node (lf 10847144912193109418018) (lf 1941713) (lf 3391797) (lf 10847144912193109418018)))) (node (node (node (lf 11074084997) (lf 128104447402149) (lf 132505178546321) (lf 3522881)) (node (lf 46732801155093) (lf 35737416572945) (lf 123709958095056) (lf 1245208)) (node (lf 85837127663781805736230924) (lf 106115288604825) (lf 16175177957) (lf 85837127663781805736230924)) (node (lf 1351717) (lf 106115557105825) (lf 3547567) (lf 1351717))) (node (node (lf 92919001325701) (lf 96218878664867) (lf 14765695124) (lf 3490133)) (node (lf 117110136316053) (lf 132503030800529) (lf 129757943210180) (lf 117661971955796)) (node (lf 12819112095) (lf 35738221977645) (lf 132507192058031) (lf 12819112095)) (node (lf 95119098552483) (lf 117111478853765) (lf 3293463) (lf 95119098552483))) (node (node (lf 11611119757) (lf 8707709976289488437388) (lf 6510272537) (lf 3359079)) (node (lf 100615985504407) (lf 1387137825643986964) (lf 62129454243941) (lf 100615985504407)) (node (lf 53330676293661) (lf 4362592303) (lf 974899) (lf 53330676293661)) (node (lf 8412490009117514285188) (lf 110514274869385) (lf 3457321) (lf 8412490009117514285188))) (node (node (lf 14027071633) (lf 12819226795) (lf 15101304989) (lf 3482023)) (node (lf 828746454143238280) (lf 105015642742935) (lf 132506789388489) (lf 828746454143238280)) (node (lf 123708011454621) (lf 105565935550638) (lf 1720439936224313406) (lf 123708011454621)) (node (lf 100617059377319) (lf 1810573) (lf 3522869) (lf 100617059377319)))) (node (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 5704933395) (lf 3211591)) (node (lf 46732801122309) (lf 97318524526761) (lf 123709823778976) (lf 1376296)) (node (lf 8117414157133615939724) (lf 4228210715) (lf 1941733) (lf 8117414157133615939724)) (node (lf 29140078338083) (lf 869299194036617376) (lf 3178765) (lf 29140078338083))) (node (node (lf 110511187435657) (lf 59926403964965) (lf 5839151175) (lf 3211615)) (node (lf 117110136283269) (lf 3691421747) (lf 1062977070777794724) (lf 1867876)) (node (lf 14966579355) (lf 106115557138589) (lf 13577312605488510992464) (lf 14966579355)) (node (lf 125905692565667) (lf 125908377182341) (lf 3277083) (lf 125905692565667))) (node (node (lf 1433759) (lf 4228259887) (lf 5704851481) (lf 3539303)) (node (lf 118209782145171) (lf 846777897163456660) (lf 62129454243881) (lf 118209782145171)) (node (lf 87046200935750735069642768) (lf 35738356211743) (lf 974951) (lf 87046200935750735069642768)) (node (lf 30239321546787) (lf 8560226109437932765320) (lf 3309867) (lf 30239321546787))) (node (node (lf 1812127763) (lf 8781505959783715651750) (lf 1826911) (lf 3539315)) (node (lf 2080612379) (lf 101167352037526) (lf 1080992019110461640) (lf 2080612379)) (node (lf 123708011454609) (lf 1581121) (lf 3227907) (lf 123708011454609)) (node (lf 127005875298467) (lf 62128917192777) (lf 3473719) (lf 127005875298467))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ac136418f8b8e063a034c5ad00d116862d7806880b316a402c45958b4201622c7c5a500b100462ca80108b13163c00845838b120042001c5830005045619a81148ecf0c3c3b346db865a1b6a36fc4db0dbd1f5e23787d68f0313f43f746e7858e1e0213ac2750dcd1d162968679894213122d3c5a700b115f62be8002806b00d410f46658c0a1a2434746098c321822301c68d0c0518a603a87448bc3156c25745bd81be0bf22bfc68d0cf10de604786d686ef041c001857f0b79017e1bc805f06ed0fa61f485350c521a1c33245db846a161e1f485870bc10fde1fb807a8b7711fc22240018d0e16ec2ed8107000208d2406c0e105f9202e02180fa8b8b171402c4809811603ca403c52709a517162d086850b890df602e805b06f9201606c848b088d169e33485a690070afc3ce4801878e11123ffc2d70bae082a215c559085612c23fec0db08911d9e17e82fb01ae1d9a1f6c3f107da0f6a3fdc37506e601823fcc2bf0dd51cee159873a8fef036c07c407b807a01ea3fac4f7096d1fce06387f188fe11223f7c2b700830104113416d80a205b409145798d0a15e4001461d8d0218723f6c043044d166e340859a8e7f0c2c39f47eb85520e6a3f4c31105bd18b631683e88fcf06ac27282108fcb0b0419582d48e870bfc17e82790e851f8e0fb82fa894f129c25485ee8fc3032c06486d68f8706ac3a7473d874a1f0a226c0c708fe11322ebc73d0bad1c260f987088acf03342b382ee855f0abc15080608b47168c02c47df87d615423eec3c30fb7128426147c5832a0d4c3e247d98daa0b623ebc49f07d610ca09fc3f30865042e09f810a8fab18442fe879c8b2316442eb47d383f60bea36cc00901061b6417f827905f91f461f783ed0ad9175634185d48f9f074417347cd87ea12f23e5c4eb09711f2606f82fe8f8f0cbc3e3462b8c560fa23e3c14f070d1f1611583208f87128425647c181b6112a09dc3a509c612d2043c08702751efe06d82fc8f7b0d4c17d47bb82de048a3dcc4fb09711ede06d830f05f91ed627784b88f6707ec3d0405380a6047a3d8c2b50aa103be077821e8f5f0eec25e47ad834a08423d5c32d07091ea606387568f4f015c12b47a583c60d9c176413b8276042a3d1c33105821baa376c1690dd91e8606d82fe8f3f0f1c27684d08f3b15940f382ec8f37136c0f3820a89c3079c270820e83b70fc43c441d5812e0b6a003c1d5000e076a3ccc17905660c5c1cf479782721e5603a80608f27035c030479186c20e12345c68b0d1a17b2152c2a500c1189e05a8438807300e41db83e0854f0ae415380608af715ec31383e88f1f036c3ab478d85820cac169478b879a13d41e447898a3615b23c3c5570ae51e1636a82d28f071aa40d586be8f03158c1b582ee8eff09e4113453f8a5a14fa3bec3c70899170e31483e88b27164c2e1477b836e06523bcc1b7043d1dde30685998b32180c19145878b0e18b23bac4830ae51dce2cc868b0ae51dc605382e28edf0d34364476d8812127a3b5c47702e21c623b4c227032208a23b3c1f700c11d9634e876381621d8623d84368ebf06ec11246538962194c2c885f305b51d761a581bd05cd1c860de87208b831a242e0475b8a3a15b239ac2ad0e69060624b849f027206023acc1fb044916d62da86238cd2188a3abc3c708951b8e37184b48eab070c39047538a2e12e20f8c1b7053e07c4111475183e6087a3a7c2bf05ad1d3616b874b8daa12c23a4c2bf05d91d1e12683f9049d1cfe0fb873e8e8b09c43a1c13700c11d060f982fe8e7f0dcc17c473d8b2217ca2f3c6770bcd1cee15180608ce319c4327c6890c9d1ce6114822703220762364c3150d9216de0dc82e08b1712d4327858b0ce2151a2c2c5850b6d1cde1f183eb07c11cd628e85508e670f1c2684723838e1c8a398c5b10e5f1a1c2dd45e38d12178a2f8c5f10d061792393c0a305c51b8e371864e85a30ce439382d10e5b05d4307472b814a03da394c3b509751c9e19c83828e4b1a1c2ed47238a4212e2390c34b05c11c7e20983e28e3b0c54354471b862e1aba38cc413093d194634186508e2f13ec25b45cd8cd2173238ac6f107111b6e1aa86da8e2712f4388c3f10ad91c3e2fc85d28e1b0dac2b9470b80b20fa42d186870c511c2617d82ff02820392383c3a3087111ce23984368c93192c32447058dfa19ba37ac0ab05c51bc6378868a8c2f185c37a85728cb71a0c32d4703816e1c061a082e28c0311c421b45978b2e180237fc157070d1bf6346868a8df7196c34186908df314b42a046f788fe15ba37ac5970d291bce34885fd8d0617f2378c68d0c1917de2cb85f68ddf029421b46ed82f6018233cc6790ab916ae02c85870b551bae0d182d28dd306c416946e78326081a372c1ab05a518de2c986368dc71a2430746e18832126a36fc5650942069c0f384af098a1b7632686578d1a195a36dc565051a079c1c182ed0c1a17e634685f88db3002c102808305fd045e002800903ad045608b8115009a040407f86d7800601642be86870b451606001857f8b0215fa36ac5f30da719dc32946d1857e0b52367c5970c2d17be00183e90afe1a04315458d8b1a17c20bac6890bdd05960ba816500c11b3627981fb044d1b2e0f384c50ab60bb2364c31505c20b8c0e480a300151b1e35286c3065a0d54362c2950709) (q (ReplayFast.packedGroup 6 0x1192098c1310719049e09381290ae5199e242838c8b9b0db429785708093012434f43558fe215ca176c5af0d21041e2b881dd100d03262b18355058e0e1c30685f90c061bf437382ed06420c8c15785730ae2032406582690316118c08381ed0b9a16fa318c09709370cac40e42af86b619ea0ebc345055d01a62e581ee809301a402481d70d2e1ae4361845d057712a435e41d78d2e1ae435480970576075c35742bb8d2e1ae437087f50d7a1aa416080970c620ca41a2834705aa1a9434e85ed0be6068c37e8591005e1ad415d86bf0a3e1024415849b0d8211fc2f3c52d0abe15ba15dc2d50be617ac36985e70346139428984af0a8e1a0c15d46318c621aa215dc4a1094a0aea318c56d0a1a0b0404b85830d4a199c0d183310be6147c2c885e70bd61afc3f3802f048a1394015822f0df2151c15dc2bb080e18c42e747f585221cba370c6b90d33117434b450f8a1e128c25745c18a52143c2a0438d86de15ca15dc2d70be617ac2a087ff04d207ba0ebc32b05321f940ba860f06b60e12024c6970d720124361878906520d041a5834d0d5e1a9434e828d029e02541c6860d0c1e184437e85c10baa117c35a856906b6102c02986bf034e075c105821103ba00ac15d86c10abe07940f08573022a11fc236868d89361af215dc4f11051075e26a84db0a92154436085270a6e0aec2ba847f0dc21c3a029c3b10fe9012634b86b900a60ca41a0834b069a15a435786a50d3a0a641ad87770f8e1b0430786130bc6193c2f5845f0d6a20ac35f84e50a26069c2a38249009212d2029c6ad0ada160c286851f0d4a1afc34686af060a0b8c170801b03ae014c00480c28d1b069c272829106b60cb441286890c1e18442f1864f0baa092412284b5095e082c117822d001e156c0f786990d1a172440f869c90570ec427684b680a70c1405c819105f60bfc3fd808700a5012602483a307fa0fea414c4cf09a2149c1e38571104f158435d482586b614b433d87058e0a1502411c45f0d69208613e8538903f04042be42af87420e741ba82ae8df315b428686f8903b1f941ad872d070d0386070844a9037171c2f9481986c60d942c748178942136c25748158caa12c2409c35b0e6120460d384ae81cb0bec17f814101060392407c6710a810386070848d08891aae22e86aa90130f1c3cf84cd04f614e22c5c2910a260ffc2c547ef874a12c23bbc35b0eeb0e14378867a86f305740cd81a906f11cc62b087748cf7157c29685708acf15940f384db0942131a254c40f093d01a6034836b0d5e1a5c35c856309521b0c31086a50f120d0435487a30bda17e430186fd0ae6159c2b84621868a1d6a254c5630d2e1ae416386210d4a0a4439886a9012e0cc40d187a30c7217b42f980cd0bf21bf433d85910d761e742b882110d82149c25447318d721a5c22e86bd068215b41f7849e8e5f1884352470f88ba1af2351c481090a1c2a017c02f09d20842254c4d509d213341e386b4831f08bc254818e8d070a3c02582488c430d142c145678ac61d240f186e701960b1c3ce856706620c8419182310a6a1884231864108ba1222333c0970dbe1e8c16b8329035615b428f86a28637118c08341cf8ac6078c29782ed0de615c2034c6b90d2e0d54034809706561f940ba860f0f8e1a241c2869d0d4a0a641a7875b0d8501a634b86b90d52073c352832d00d2199c34e406986aa1a2430686fd0c0617e4309834d00d1073e35482e906fe0c6c38781cf0d051c3e390834b05c602e605c80a700151bae30781750dd51b7e04b82d48db715c419382650a120164335c66b0a69073e1a581cf05c1000e00185df0469190e11885ee80d30d541968643058e1e742b385630dce15c42b980c9019601a2353c19705c118fe083873101a101a6086828d065a1a3419080fd08c608c408f8107009216fc39786210b4e18fc29a802b02b201a420284888d330a34196868d070a03f4307811f0bc60124124468d851a0cb43bb83848d130a343d546878f3a1c3c105468386fe1a0c34b869d0d520c6c163835506961c843e3800b0c1a17e417185670f3a117c04186bb0d821a163ab86b48d071a9c1a585838a4a15b20d2c09b009a0e9c01481a50b050d9e1b386428d03118c1bb467f845a1b5a33ec5730de61e7233dc02b004a0b1c2fc860305da190c0ef87e08cef14b428986de8ceb0a442a34667851a053c1c6860d0dfa17e4229845f06aa182c35a86bb0d820f1c33384470cd3031c373466788fe158c2b94661865e0cb434c45a1845e0c82200c04b0802168232ec7a90dcd192e0d382108c8b158c1764643858e08b4190463d818e202231cc2bf0c720b5431dc1750bf50b0e16182c50b0118e615f82ee8c170b1c36d45d18c1617422dcc60b0b711676305859c80b3191402c40038c8a000a318c6450c6118d632286428c4319a433344258d0210922e5c6810b9516ce34085b28c331a0431045c38d0e170a2bec6870af9165634285948023186400845d98c3217622f4c6190bd116be34185ae8b5b1a242d645a58d1216922c1c6890b05181634486048b43192c2d040698cee01a22c4c6770b1117ae33b86748b8f19dc32e44658d1a1192136c68d04d9063e346818e8abb19fc2ae45af8cfa15722d6c67b0ab9142e330850a88cb18e423245a98c7a11922d2c63b08c9109631a842484db) (ReplayFast.packedGroup 6 0x1b7c36188118a26139440847bd868a1db623a85828dbf0f1c278841310fe0f8c1d983f10eda01bc022431d8b1a184441641198c0200741f987d7018204642b6425391a623441bf82090ac2158c2af80e9059e1af436086bb063a1ab436f86b90c0210cc12980df0f92112417e820109160dea129c01d063a002c06081ff05f605041bd887104ee09c41f983bb07ea001c1a782528dbf0cac2b086bb0abe1b0446886bd041203a42ab86df0b1a18443de845f0d6a0f1c41686c30a3613c420983e30aa20ecc45c47bd8aae1b7c2c686110be616442b186ad01d208241bf82cf063a158435d855f0d82234435e88d50d7e117c35a83c710fe1ef4361487f89e2104c1ed47bd853221643de887e91ab157c3608869105a1b0a469c4750d7a23462b085630abe1244467c46101c11e7e36086bb0d6a1e7c35f40e18d821aec35680e10d69233635c847b0d39232e1ad832b070d232604e87e48d8b0cdc362425b829a096a3a2c1e70e890b0e16182da90df21bc0f748c7828e10020adc15b0c612316057834d1181230e0d182da91830c24171459b8062166c2c748bf83ce0baa459c2c71165083e0d5820e8c8b0afc1b08644917b0a54407c513114a135c40748b19162224245dc72d0da10bce05782de85d70bcc2ab82ea909b07fc42680ed05f522e60388044916f17e437e82ef0fe71fcc2b9481984e614e23d7c0970d2d01a603488188a4706fc29187ae916b0e1439686e491670dac32242c381320b0a458c52d101d13a61d284e88b3303f42cc487182820bec0ca827706f5206e0d4819b0b01171618682fc82bf17140af465f8942158c0f384db098e197c32d85970d221f763c3879c8c97139c32547a789b61e9a177c56305dd1e9e250856503ce1f0c40d84c689d3069c27445558ab215522c5c4f310e113a6274858a8d971594365473d86921e9a01dc1cd0075175e18585d688030824024415582aa100236cc4d70fb9063e166818e800b001436c4035855600d228cc4d90e790e062b1838080a7146402948698a2e21a2457c0b303920b92456c0f5087203dc03783b5008d12fe25084d9095d0fbe23084550d2e1f0435d403b89f60ee401d83ef097d19c60fd86709157148412b41c58176002a01ac1c50069228e44d8221036e002a399c1fb0e65175e45185d70ff519c627784d08a7f144c45286710a7d20363fd880d00c122a61a388a788fa15b2452c1b10a2622423f5c3450fd5228e1cd839d0546058a384c1f5099d00260048708827b04f41bd48a1875217ba0a0c2ff02820bea44fc53b0a9d227628981b10fb2224244dc221002e089a01dc03b07720f7a44cc051023d225e26782fb05fe050442945338abe0d8c2998570912b0dac3984893886e02ae055800a9123128426b84ae911f157c3a24381858e0dac17a425b82ba0e04190818904b61b5a446c34106b61aba445c51703b612f2119c62b0466163a444c1ff05fd221e02380f8910b03d400a80f8844b08840388224910707340dd800a9103024c16a487f85320e123e6c3f90f9921f6189872690f70cd4191487981a60bfa30cc4a30c3121de18b82b305461fec030830181ae0c02399c4f50e65186e38384b08af315e430d83ac8eb30c3c3ac4875861e035c07c487381f604d407b4871861e07ec11380fb01ee04d41524653886e10cc04583a30ca521be2e5858e90a3155c428486d834206d4161857d011a0b52435c1a10b0121a627584b690cf06ac25a416382e6058a432c1cb0ea5037606e830082c7058c0304863857e0b4a430c147073d217e0f181df0dad038e0a180e290bb0e8c219485b818e1122382c7050ae111ce05e84728bc31784169485989ca06ac10548578a5e14a4385485587fe137429f485384fa0dea0a2c44905fe09e40a2837a8fb7135c2af852d0fb51d1626b87448fbb158429687dc90a30b54427c08b086d21360ff83028b3f112c22281430106038a1e1c3c3099116560fd82fe809f16542cf804e81cf03ec04180e6909711e421b4849876e189a423c5510a9209cc29d48178356205a101c4d10322080a2a0c5130a811b9615f86e48baf05cc15983a0805f175c01748458caa176401748438272123a3a9c4f90ea50d7e1af8841829a0e1a2aac5550836107c263857d0c3e0f1241fc1b505ad20f62b1809d10790a9615b82a4907b0ce41b0863885df0afc1b082ee90770e8c1ee47bd83ba1ef21f2c41307c912a623784a88adf0c343fd82fb05fa08043c943598a220d62266c30905fd108e21084230bdd0b2616482cb0af909ee2b084830add080e26884cd04f6080a41cc0df0ead029e1a480a705cd03861e380e0906f0b1c1b5879d0de71bcc33d438d82060e323d2c5270a910d662518810824b0d64092838684c309a4130820a824b049419144ad894612b21b4c2c70f49032e16380cb06d1186631584a50b01121e31586190e16121c1e247258e4a168a41ac1ff099d20ce1b58570833b12940ce47ad89da12e2012c0250f5920c60cc81df041520be0ac858e86d30da4177482d86b60a641958384851f0a3c108482985821b7a0cec19d095d209618282e0903f148425e46ff865e1bfa3d3c1bd0f4d14ae2be85810b4614ac315481d86b61a22404c19705cd201e18282e28feb15f42e446f989da20221abc28906ae0e12232c0970fc90e3620e84690902))) (q (q (ReplayFast.packedGroup 6 0x1ad201dc0ed0cc600ec35f40ad861e036c0378741015a002a01dc30f0086028427d86b100161c541e6803a8143034c05080f68e2b155c037466387961f043b1868488731e342f6858d0c06184446d4355870e183430786fd02ea1e1c16940ed8d7a1abc07686c10d3e0d5418483d90d76198c05b84388cc70f642efc6bb0977113c35c43d98612036c037888911a50d5635483550ec61a740ab835b1196183437e88130ae61aec23f87fc86ab0d5435c43578a4e15d212dc35b04b503b635e86af01da0d5c1ad83d901621a740a288770d7510e617188c50e2a055c34e43d98982109c21c414581b6051417e43578d720d5c1ebc44f0d750d5e076835706b61ae434f84c101b6112c1e585df11a6231426682fd0e421a740ee819103061a94330815701f20a3401083d907ae0e2425d86110d7e175426d81a70419177e1ad869f01161aa419587e504b60b04434849b10a217b434a814d02ba02b405086030ae214cc02c800b064214c42ef818704690d5e07683570d3e1aa4462806f05c61a7435d81570e290d5e076869f0d720d5c2bdc6bb00df036c07b80f500de1d0a076c6af0af61ae41ad866301da02c434e86ff0c1a1bf440985730fe21aea331c4c108730d6c35c86630dfe183437e881308721aea331c6b9119a10da21cc0db08960f2c224843907ae123409c80f28af71abc1848355889e1a7c35d80db0d52113c35d835b04b61a541aa425b86560b0436785f70c12096c1c343798ae6124c1c343658d520d5e19588130d2a1b3c2fb88cb06ae0d941bc878c8a2b15ec331851491cb16bc30348e38e5a232a155c8cf0d3d0a7e0db821f053e0aac03048e181ae010c18782a5044e08a417b8017082e1d9a46fc2fd030704dc0c1837a91bb15c429985310d45236e160832b11960d5c092815f06b6019c1c248d98a2e13dc25c48d7866e0a341c248d584fa1cca392c725046921060a481530b1d0d961b2884085870b0c169425b8f1a1f941c281a904b50de61bc87e48e2b0ca4446834b0d4a0a3438a881291a7028c468c0b30015233e416872d8e5a1e3243bc6ff0de2204a434c1a310d1096e047825a90d31e34396881c90a31a740ab809d09351fbe0dc81c900151ece18381fb037221c2070c5b705c603841704017802e007c1ef42f9861e07ec17c4627877e189a08cc1fb10ed038600d800a80e3046434b80e10ac6158435686bb01b601c40bc87fb0b8901c607081190d2e15842b186ad00e21aea039c2b90aa101c606d830d0b8a03e41ba87fb00e201cc1d084490ad6127c24647ad801607fc17d479782f2059c030478b88fa1a723bdc51f0f590d761ae828b0709155e05680a1001508ce2ab83230642040408180ff0b0208ca3bcc2a50d991d7e18782fe8d6f00d4155877900151ace0ff84d08d6307cc3af418380ba060a342c685089e116c35946858d6e11543584033806603ea2a9c03f00c1038607083b78ac61ab2070c11901c21a5c2af8561061e1b043d986ba863b0c3c2ca41db806e221407b86290036087a070c6af0d3e076c08c86970ac21aec06d855f0d820ba4167855706560c7435f878305a617cc36980e10d721a142a9877a81c315842af83b709ce038218ec55f0d820c74361851709d611d42078551093e125c2a482730f2d0c7608c86970aae0cac24a86b9063a068c352882d0c1e05d416a808b013a1a740b88477069e192602b8122863b155c18e82d2892b11c41dd41db8d7a1abc34f82cf0aae125419581db0d7e1e0c16985f30da6046434b85610d76036c2af86c10aa61d5c35a84e709620e8c1d286b9086610e4466808b02ae126a0edc55f0d82155c28b886909d612e40ed819705a61634308874d0d3a055c46544958d3e1b0c35e85610d76157c36081190d2e1e3c35a84950c2b116c35c44958d6a0ffc19581190d2e158435d80db0aae109c224847f06b620b4306860f0c2a180c0ba86490646214416a8467119a043c24a477b89ce1fba3b0c45b0d691d361a7881d0d4916f62de800a8e67134c3c584ce838b02a40e2469b86560ccc34d45d7868e175a126c327045609321dbc4710e99030604180c086070edc21a42538a36102c2a440e381c6111208cc5630d5a157c36082530d3e158435d81190e66208a08cc5630d5a157c36082530d3e07ec2b086bb01d20b3c35c88cf08e210cc18187c902310c0e2b086bb0d72233c2af85630d5a1b04129869f01d20b3c18587610d8611c43c484f3086618040fd877b01be02a4224830306a2122c1bd851d04fa09c42a5477b88e204623b0c2530d3e158c356830b0d5e1ae4467847110221d84300855f0d8207ec2ab835b06561f9424d85ed0b1a053c30186110d3a0c8436280a904561a943bd800a919f1af42b086b90ac6157c23080e0902310cc00e84368ec3022c04987610d3901e60398079044d094e40886bf059e1e0c2b082530ac6157c07088cf09ce1d32467c4711173118435e40e18d6a0384238887f875e10ca3a6c5530aae10dc219808b07461d32408c56104a6158c2af881108e2233c35e481184a60eee1dd843284a71ae4129870e8f7b154c40846df89ca12ba129c2530d5e1b7c3de86a48dbf025c2ab81a305ae158c35685610d76157c36085f30da61b7c22f86bf0d761b0435a879f09da07fc41c800b0a3e0ee425b46df841203a42a9845f0d6a) (ReplayFast.packedGroup 6 0x234c0e981ff10e10cee36083d909250a4e06d806f0e82234a0a9c33b02a60a4a1c4c475092d0a4e1498388895707f41bd449388a21aea144c34b0e420a221a4c4fd0e3d060e35a86c3008613f40c187ef015a08a20abc34902ad0de60d38513116107263f7869e803b005400e83e4827b04f435e41b982b2168a09ec45d06fe0de206fc4890c6a173a044c2e5039206e43f785bd01be1f2404482790279121e18382e287c30c1c3aa41858ee2038434f413388fa160a00cc77101c1005e00c80170242048c20b813303090de601d869684cf099c262435f8b3a18ca18cc41f0afd0bce232835b0b1a1844362415b80761a5c35e815b0d710b0e3a5886284bb00b442f42238cca0c820e7c339070a0e1c1ae806702c305240b0419f836e07d4111403b8d7a1abc0cf80b70075067e354803b0d360d8418c869b06c200ec3b1848682c3168c2c7886d0585057607b80c70701055e38e869d0d52070c179403b8d721abc34d815706c200ec07486c906520d341a5869d0d4a0b1c43b86ff0c1a17e430186fd071a1b9c43d83210cce040411883e101a1055e35483d70d360d840ab869d007610f40ae81610d49057634e82bf06c203a42dc86bf0656067c2f6860d10c61b442df8385070e0d7c0d0808f0afa057424985a304ba073a0cfc32b057e0d842fc86030dfa0bbc19186670ae601fc231863e82c30d8419b81610bda1834368835f011e067a0b0c33708b60d8437e81610d7e06c4431858d0c220de20b0c5f90c8a077417780c70dfa0cdc35a804306c203a425584fb0f3e169c0f488630da2065c0d7808b011e088c2be80f30b62058406882a5090a1b0c29685748b7f027c41f428991a60b8a0abc157051116e6290834f114d067e19b85ed0c1a1b444318385013e067c14982850dad169e19b83610bda16342fc861105de19141af838503ba07ac14082930b1e088c2d981cd0376034403e800a898f14b4407431b86c20c6a01dc6bd00761aba0a6c6950ae100ee0a6803b016e1aa218cc32b0d761cc434a86cf070e055c3b2403b8d3e0c6401d86ad06c20b3c263815706720e1c30781750f06218a263c7650299121e34e832b02ae0e1c45b860c86330534313803b0ec61ab415f8361059e0c6434e815706720e1c306860f0bf205d417782d5018e022c456443f8836107c06843b9869e1d6a18dc52d09be19ec37986fb0d95073e18d88b280070cac1b082bf0c5220b446781cf0a5218340cd81a90bf2180c3738323064201fc001414d829a1aba164c1e70cf1080e0f388b2829b1a7c35c844f04061afc0a6869b06c21ae407486bb08b61ad41dc860d0bf21dcc23f8485020e0b2436043b986c21bfa101c6b9089e053401d869b06c21ae437f860d0dfa17e407486bb08b61ad410186c107721e7445f8481090a0b2c2b880d10a620f862dc862c85131ae43548339013a22ec1c3414d8d3a1ae41eb869f0d361ae40a6834d015e03a414483e108fe10fc22d88010d6910fe242848108fe1afc35c83610d82079c26d84a108b60b242ff85fd0b22171c34884c5098e14cc298880904160a5c24342c98942136c0f3843d0f3a22fc16580c701a2111c2d883c10592131c36e836487c31afc1b086b9087a0f84360845b0d6a0c6c32e43e186c2136c25083b90cbe193422d83c50c3e0d94164867c86cb06b41f0428986c20d34057828908fe1f3c35286890c1a17e442d86e685130d841a68288863717f4348857283a707040e9800a851302bc3e786a50c2e1a2212dc7f30dcd041e37e85f9078e1df40638106829b1a7c0a686b906ca1aea0a6c69f0d360d8435c86a908b61ad412d86bf0f06053426d8803094217ec0ba864f0f8610b4258425b86c200ec21f414d8d820f1c15f836106561e3447188cf04b622d42f6814d02ba1a5414485f90c06169c36d81070ae616fc03f831a85d70f1c3d48107820e0baa21fc43f04070f1c27686f90406236234dc03b0d591a16146833b0709198e04e86d0816702cc390800a8c530cdc37588d6887f1b0440185f90bfa183434885731196057446e43e1875612c21dcc5f90dfa1f720edc1b105b506fe0df881e81db0ff441d403b807603b418783b9007a02dc1f083d903f61d9c0a081da816f02dc42543e181da0ee402183cb0f821af40218684877300ec076830f03060ee405b82e5115e06e400543b981da0c3c01d81830772177c35e43b9861e036c037874111a10be60f988708307028c06980f6815b0c3c15282b701ae1d0c43a403b8d7a1abc0c180ed00760c3c05681fb0d521aec34e869b0906055c22a86b5008613d417d8759044e0d4c0cb82810c520e2407d860d0c1e022c37e81750f0e0b620edc8d500c1060e076803b015a1aec22787630d7102b60fd830f01b61f2417c874103b6002a050c52d117900ee35480ed061e00ec3318043014202b42ef83cd0d821aec34e84a102ae0ce41dc80d306b60b0440986950d1e1a4c36785ad0b8e0e2421f82810fb61b0c27e81828773010c187874101ee1cac176c0b50015060e4708769001502b6076830f0142036c331804311be03e2050c0ed0cc6010c01d830f014202b43b186a90d821aec35c84a108360b041768812807703b401d866303060f3435f8043061e13ec35883e307c20ee400580d301f201dc3a14183861e010c06d80f903061eda331c3cb07de)) (q (ReplayFast.packedGroup 6 0x18342fc86030dfa032c19185cd0ae6040c06f8188801b028c21e80150d5a158c1b0800300be1a7c29e86c100321a741a6818508be0abc34a86930d9e165c2e383150d8e1b9c06588b30386029c0f481eb0fc216ac006862500160f1408387db0d7d041e0e185210972022610e873c8033005436086ad06c2000c15786f10f8d0056001805f0d3e0c1c00c869d029e0d6c1f086a5052a03a4213837f020e0e2c35d860d0dfa04240fd80150111042633d86c080330d3400c405f80be000c084813d0ac61aaa084c05f076e017c001829901d2109c356836106361b0408386bb024a1a7423b8401028e0422092c31b0d820d840018299029e04261c5860d0bf21bf422f82eb0d69041e229800280bf000c387835b00be157c360856100060a640748427020e11dc200814702ca0e2c100860f0c9e042435287bd08be1e7a084c34d0ed9041e02f8003104e157c360835b0d3a1f1c22f860f0d6a193c41c81070d7e1ef4352834b0ed9041e0e9877a80bf0d6c09e8003053203a4213805f0146041c34e84770802051c0b2838b0402183437e85710a4e208c1e384d2820f0d6c02f80a300061f1c22f860d0d6a1bf41e385bb0ae5028e001806788a61aea02fc35b027a000c14c80e9084e1b0415787770d2a0cbc367869d071611dc4634003800601c435480030ac61ab434b80030abe209c018c3d90d81000e1ad8107000600c4306860f0c061bf40ba86970d3a1a7c3b780a30d5100c60018107006204f4248835b00ab1a7402a805f0d5a02cc19588cb070a0d74033815680bf0ca41a78385070e1a8414e828b058e057c092812880ab0a543d5400383360dfc018805f020e0d6c09e86970d3a0b1c0b88477034a18342fc86030dfa22cc2b881dd0a4e000c1a680af0246047407e8323064e0cb411586a502da1d7402a80a70212092c13f8060834b14f4363874d105a1aa40578648833700c435640558aae0152098c2c70dce17340c481310b9e1614191807f01a106362fc86030dfa21042e582af03130b1c1bc88b2820f00c41ad86ad058e0cbc08381890c1a17e430186fd11660c8419185cd055e15c40c58509020607b42e185c88313041c19780310d5a14f41ad86c7070a0e1c0c486a9069602ca083c0310d5a0d6c1978299070a183437e857100060b1c301832302060c8411585f90dce01fc459831b020e0632001c0030d51041e2728106831b1afc0c686a50696074429084bd07ea09520c6c60d0dfa15cc0ef81dd034a11043cf410786b60cbc14c83850c1a1bf42b9847f00621ab42fc86e706361b040d686b5020e110435d418982920a2c19c809d00620d6c35682bf107a1b4442085ed0bee16cc2e585f9087e191437e867b03da06342ae40b38d3e1a5c36486a880630d6c34b80310166183430786030dfa05d40cd80a386560b1416087e50f1a15cc1908323013e0624051419b8d3a231435440b381660cac1ad80b3006204f42488385053a0a2c0abc293070d02ce34b815701661aa20abc19b00621a5c1ad8385052a055a094c1290ae5055e0ab86a48527057c09482c10ae60496332812481670ca446280b30cc1066e0188697027a12441ad869f0d3a2314354832b105a10e4160860d0c1e066c0d486030dfa05d41918573058a028e096868080631a5c01880a30c1a183c37e8175055e0a4c46486a882c313bc39140a3865e0d6c1c28295070e052403380310d4a0f8435482c1013a0b542f686030dfa0c8c2b8810310ad00c61ad869f065e0a641c2860f02ea2324197835b05ba1a5c09e849106fe1aa4184833b0b4e028c01886be82530e1c1c280670251024619c8160804f085c0134011812200421a4c29106910b262b282c8847f136411f41078ac6041a013c1fb004d00461d4801089af135c45840eb861e03aa29fc4d70a7d17f6038863882670d3c09942c989b60b222f1c55f0e89176e038874881670c244608727016516e62ac84308b4f1a94354830905110b1604782c505a90c560ac829d0715055e34e81570d510a4e18a833b052501560918055001514ae34588288373052c0dc41618d9e17dc1c28387053a0a2c0b0435f8cf61bec36c4031834e0a341ad84e50a261a2430786110c26178c2ea85eb0d0609241088547009a00c41af840689bf200c31d86e4879b11dc1a7856c834b183437e85710a52183c0d285ee825304a40af4369829620ba0d6c2c705320e14306860f0c2617e430186fd0c9e17ac2e088b306d21b9c19083230ae215cc0ef813108c601fc0d685130bb506b609d8547035a100c29543798642062c0f6434989be0de216ec2990ee9009e0fb8213113d004602681b3004e004440a401585f60bfc0a080830fde03841a6837b018609c400a821e847f0e942508605047d03ae0fd82ff028203ac3bc40f780860d2407b80db079902b6056873883fb12ac16e81fc895711d43c441fd91a6104c1c481fd01b6122c26684ab05f907f617088d308260e240fe8141091d07f60fe86ed0ad61c622cec04309fa104c1f283f3108d15d606c80f8847f193c1908519047e12c22a9c03d01f50ff60fd873287bb1b0426a84d909ba1afc3618517081e211a172c3fd07b90a4e14986c103f60bec17f814101a61ccc13e80610d6a1fbc27a822481471b0435a80a3098a0b94100887903a5131637680f501f6035c2a940a38146) (ReplayFast.packedGroup 6 0x8ac1ad82c104460aba056c06f003a1a5c001837f016e02b436140b7861e1aa4038803b08e21bbc30084ab016202d4005835103e606dc43840ad80de0d6c35f8697003a000c354807106fe00ec03483c90d761ad418784710dde0d7c36081fb0ebe035c40880a38f5a0dec13e84d280df0d6c00186a900de0074038837f0d2e00ec23880a30d86104c1958719092e051c23f83548147000c15586a8811302d4181407f88e21bbc02f807f001501be34b801d00061aa4038837f007611c4377806f00be002c34f88cf0d8601fe30084ab0162148c1a8405f877e017a037c6b500061a7c00e86a900e20dfc34b803b08e21afc273835b06560b04467878d0ca61b0c2f685f30946180425586030da602c41a883230d3a08ec21981030746145425a40698f82036c18e83ca80bf02d421a402d8a5a1374261401f803e002a00ec0030d5201c41bf869700761ae400086c3003a145c195805f032e1d4c46c87cb0d3e1b040d181a90d4a04cc34e835b058202743f285ed0bee17e430186fd10060c8c3568103020200b4253855c805b1ae420d802c80bf007435c80010d86000c354807106fe1a5c01d85170f1a17b437e805f09ee104c2a8854904e6149c37686f70939017e00e86b900021b0c00186a900e20dfc34b803b0a2e01a427c840f0a92017c423406980061aa434b807106fe00ec35c80010d861e342f685f9003a145c34f835b00d21ab440186c109d6103c02f854880d30d6c00186a90d2e01c41bf803b0d720004361878d003a1ad42f686fd0d7201c4228802d8d76036c28b87c108920f2c23f84eb0aee103c3d2401d8d72000436180030d5201c41bf869700760074360802d0d3e13cc037841300d101be00186a900e20dfc34b803b0d720004361801d0d8200b434f84f30d7e01bc0d886a5081e1cd2037c69700061aa4038837f00761ae400086c3003a00b434f806f0d5a0d8436084f30f1a17b42fc85db03ba133c207805e80df1b0427980eb03f6162c3af803701b6034c1e486b3001500b600e86c10d72000436180030d5201c41bf8697007600b435a841309e201a602f851b0a91017e29b86ed08ea127a016c0030d521ae435f81ab06561e342f985910bda180c2fc84e7074a028c2ad84a3094a00b435683610bb60bbc0f18323064201fc095806e805b1afc00186a90d2e01c41bf803b0d72000436184e703560cac1d280a3094a128c2ac855b0f1a17cc36984b50a1a163430885910bea18dc2f686fd0c060074174849301b600b4352835b064602dc25183a50356139c25a81030a2900b61d284e700020a34325820b004200b40348383028e03cc045843108ce127c24c841908fe122c030857704b214d402f81ee80d30d8c034401d8d7e1ae400086c300061aa4038837f0d2e00ec26084a101120074356832b015a010c27e841307ca1cd41d186a50362218c2f986d30966143442340ad80061aa434b80710d72000436184c1094202241bf803b06561ad41e583dd074a114416186bb0362201435282a50a3a02b42f686d1013a02de1e6869c815b1ae400086c30a3a000c354807106fe1a5c01d83610bf21bf417780c7088e11fc2bb8527081e153200ec6b900021b0c00186a900e20dfc34b803b0d7e0224260830f016e010c27e841301ee1cd400e80ac816f1a5c26086b90d6a0f2c053c7c10925028e25886d50f19022634b80030d5201c41bf803b0d721a7c0d584db09420004361832b0f1a17b42f986030da6205c25883a50d6a1dac34e80010d86000c354807106fe1a5c01d84ab011208ec1ad82c106460c8408185050a2902261bf835080df01bc108828d052e1c92037c02904b900ce05a8032803313940d385130dc61a12006c513034e183c30886130c9e17542f584b504220f542a34003859e000c34b80b70d71000e001855f0ac61aa434b88270d820f6435640038d520d6c00186ad001a04f400086c309560b1c1a586a5069a1a741948491003201bc3068153070e0e140a482850b560164323866d0b9e022434a85970c120622044c5710ae614d41f385090a0e1224190841b11c901be16385f90c061bf445983210ae209a428481890a6a017e2e8866c80330b1c000881d0c1a180c37e836706420c8c2b8850902060fa2006c13d00021b0c25582c706961a941a6869d06521a5c260800d0d3e21942ce86bf0d6a128411f84d9074a183c2fd868f070e0e143738533024e21042d9843f0afe193428c82430961003616387d51039000e34b86a900021b0c09e835b06fe0c2400185a7001a036c3df806f099a09e40fe837b07962012006c6970612000435d800d08a2060a006c0010d8604f434f86890c1a1bf42b9847f09261ad4209838880070c2400086c3027a0dfc260833b0d6a13c444b830903fe080446984c480030034038835b00061194318832b05e60b042f6814f0296180c37e8321064617342b8857308c606e42948000801b00343544015860e1652006c53d002a017c34f86ad001a006434e834d030a028c34a86cf0d8e14940e1834d05ce022405c88190e79028e001801500be1ab42b1813d001a006434e834d09821734051876d0d4902260e1834d05ce02e4044870881470d8429e823b065a1b1c064860d06d217e430185cb0311006600684c1014610f400a86ad0ac604f424883610006017c16387c7065e)))) (q (q (ReplayFast.packedGroup 6 0xb042bf410783460a4416c85f1049103de1a3888a81ab035422540f388f21e22075c323064203fc080867e81bf2214443403b819a00ea067c1a30415032e3e185f30da6164427381ab09421e9c27083d1096103263a582d8817f187431740b986de0c8c0968572816f0b040d8833105a502d61b6832104ca15c2056c479077502ae16c86510ab61b7a052c85d0969028e18282fa812b06c425f4091836a21aa044c469085e005a03ac12100da0472037c1b102750166116826c80ab066401bc1e1031d007601082e4802f1864258400d835e0b6a000c001001a000e23c887e8003003435c80010d86014c35c80010d86003400b86ad06c2158c09e841300061a7423b83b90d4a007435480370656218c2c6861100de127a00ec34d0955000e00086c3001a1ab42b1813d08260d8400186bf029e025400e86a9006e0afc195886305a217b4140865700ea1a9428e85510a9a13f427885270d3e0b24360401d8006053c00086c3001a158c09e841306c212ac194834b0d4a015428d80590706183437e85770a4e152427e84f10d3e182c36040178d720004361800d00060dfc1ad80170d5201c40ad832b082600dc0ea858d0c22007434e84770772127c352806f828e01bc1c14075882601be28d8058802f1ae400086c3001a000c074837f003a1a741a684ab027a157c41386c109e220e41e386b308fa02e400b401d8d72000c38786b90006043400086c3001a03a41bf841308a61aec00e8475093e060402e80750a3614ec2a640558826015202cc281051a154427e869e80ab11fc1c440378d521afc3c181b100de1a7a00bc2e7002e002a00ec3c7107213c435983db0766002a006c0030d6a22e4044801d0c02022c2388433001a1aa4160832b06b6000c1fa805505aa126c34e85ed028e166408f401d80061ad445c808908e20eec00686a900e2016435f400d80061ad400688b8803303fc242878710f5003600c84ab0d86000435c84710776000c00c84ab0d86000435c84730d3a11c4219801d07ea0fcc1ad87c70c1a1bf433d86c1001a1a9439081bd04aa095c0c98819099e0874281400d8122006425586c300021ae4239869d08e210cc1ad80030f8e184c2f5860f0c9e1834301832f0d6a1afc27183a3003a061c14a8513001a12d42a3869f0366100c034803681430b342d040198032028435a845f000500661a6869d111a000c074837f0d7e1f1c30686fd011211c400e843307d60e8c1f980190d8612a40c0849700ea11fc1ab854c8033061c1a6869d111a000c3e386130bd6183c327860d0dfa180c1a586a50652024435a837f09c6144c14a867b0032151c25a86c10d3e100c0d987b3006f08cc01b86ac8143125435c405981420b04195835b00061ad402a869d069e1a940d888e30f1a052c0ac85ed0be6163430186fd0da618441908571070a08c4116823d00b212fc33540a186b6000c02a869d069e1a940d8872d0d8901a6183806881231ad400184590d75022635a800308be1ae203fc0bf015501a637a80e080ab053c049849a8077024c2fe40378dfa17e412d401d9022224a001c37f00061aa434b80710076007402a80370d8601fc034406f8d4a13f439a40698c02017c23881970d521afc3c181b10d3e1a9421982ad0fae01a411b86ec80d30fd41f9825080bf0294176403780aa065c34b80030d5201c41bf803b003a00dc23886ef0112002c034869f0086017c35f81b101421a94356832b00de1b0427a819f03e20a0437687910c1a183c2fc81750dce18f4368406f80061aa434b801d006e0154038837f007611c404486ef001601a434f819700be1afc05086ad06c20cac24882af0eee1a5414e828b0d9e02440ab40698d521e0c0d183b5037e1a9202fc4fb0e5100de34b80030d5201c41bf803b003a00dc238832b00be028c34f806906b60b04356806f02c21b043b182af0d3a1a5436785f70c120e1c191810f0da101be001801d0d5200dc19580a30d3e1a5c038837f007611c402f80690d5a0d6c0c3853d00aa1a9436381af052a18343bb85f90c061bf409886e70b9a01ba051c697003a000c354807106fe00ec01b847100be061c195805503461d8c34e835b058220b430686030dfa0c8419185cd0ae2142411a810110361772034c055032e1a5c1bf830f05f1017e02f86ef001500de02a81970d2e000c354807106fe00ec00e86bf0f0606c40da81a10d3e1a9423886ef0ec61a7419c835b006e1ab40488695055e173403485f90c061b9c098806f8312033c3fa40698bda18340e740378d6a01a418786bb07920d7c36081fb0ebe035c0518037006a087c03082730e65015603780030d5202b435682bf06c21a5c00e807106fe00ec23886ef00aa1b0c300832b095602c405a88630ad2002c2f6843306a206dc30183f5055a0c84115825080ab000c354806f041202b4356836100e20dfc34b803b09220cac3c688e30bda163437e86110b9a063402a40ad8d2e007400186a900e20dfc01d84710dde01bc18780ad0112010c00580b701921b0c05086bf09f61ac2064c4fd054a1da2050c6970086007400186a900e20dfc01d84710dde022400581f3061e02dc14f86a50142051436083fd10a61eb205bc16910e902b60378697003a000c354807106fe00ec23886ef00d20f24056832b00be19c400586c103e606ec3a981950d86) (q (ReplayFast.packedGroup 6 0x16c06f407d81b60c340be80f9007e1fec3df405784960122029c24b02ca063402483ed04b501260bf816b04f900be049802e808f188c320402580d6087a002c195004a02b428f827f000a1b82014c7af0d71001600280250092011c014819700a61ab410185fb02ea1d3c3d181f901161a9434e805708fa1eea029c51f004a09fc0248047041200a4056805301b6177a002c0050d51014e18682ff0b8a0dcc03e40498a3e069401280ad029a09fa012c047015a001428f8029032e0ca41a383450d721a94354869d0582027416c85ed0be617e430180250d5a080c1b581a506461ad40808146804b02b435c856b0a3e00940d286b50516069435a81a902f2116c12c825a804b02b400286a9058200a40cb8329068e1a7435c809d05b217b432b8047041215ac28f802500921ad40a780a680930c3403883b100a612dc36184d50a5a01240ee807d09920dcc13783c10f820e7c35d844f02f9012618681410f420bec35d848f0ff60e44227840d0d19009605680050d520b04014819706520d1c34e86b9013a0b642f985910bda180c1a286a5008e08242b5851f0d2e00941ca8048804b208c16083b100a612dc36184d50522033c012821103ba078401582fb06a603aa03ec19102bd011e34f8005008e0d141a38329015a147c0148197039a06ec005807d01ee04a435c86a50d521a7436186b5058201c404e82d90bda17cc3018657028e0d4c1b586ad06160bec2de807b03ba1aec26e852d0785051e1918321014203fc081822d04621c2c2f7804b074e049207bc51f09f20ad43ef84b680f7070c0c287c90791011e002851f005209fc34f81cd0376071c00586a50d520b04198804709aa05c427d84f9042e086c35a86c307fe14b422a86bb0f921ab41b582730d2a1a4c30485eb0642215411e8544808f147c38884b6803f117435c4005800a011c01481d3068221f41454005803e13541a0802903a2072c0cb81d30d3e1a9435a816909ee1b0c148807b000a1ab203dc2c706d6079c3434047815a1ae2002c305000a201a00fc3410052070428f80ad096e007c43e83b10d720a2c35a402980f608e41678001015a1ae428f86af097a12e41d883f1077a1ad4014835306d61ab40a481470c4203dc22f8697008e0c343df83d6829300a41b586ad06a6147c25e83b10d6a0ef41f884b900f61a7c00086af015a1ae411c81490d8622a42b6869d068a0274352802f0d2e0c342e280d30379053630a86b48053147c25e83f1050a147c25e83b10d6a0fc41d18239015a01ec34f86b90ada000435782c1068e0d1434e86a5013a068c16c85ed0be6180c43d83210142040c08082310bde0134014858880f708e403880ad0ea6065435c851f0d8612f43dc81d50f9a0fac1f8852d115215b434e8329068a0274352807b0d5a0dac0a682c10bee182416c887b064202840d781030202190a03dc6b90d6a01ec145c45f0d2d08e635481950682147c389419580021aba023c30d02fa011c00280c480f701ec0fd4047861a0a2c06b80d3001603ec1468047032a017411c428d83260bdc0a382a7073d0a2e18680f4850b0ca42b6402f8522068c01781de83eb090c13c41ef83ea07ba12ec16b00c108fe121823f04b90a060c6844484ff08dc2b6427d80c20a9c0c4854e84f305f412d4275866a07f2077c31701dd052e18b814a83eb0c340fa406f8a2601ba016c55f005907ce27e81f2841f0c5c107407b82f201ea139c563106509b62b1870c827b0c3409e412186160482134c4910919099624e86bc84bf126435e425d892e1af212dc49f0d7905ee0bd86bc82ff05fc35e416b82d61af20bec17d0d79096620886bc84ab106435e4251882a1af2125c4130d79090e20786bc847f11bc35e423788ea1af2119c4090d7905de0bb86bc82af06340ab4229867a1ba20f9c2b5040903be3cb81f701de1cfa0a5c1f30295088e0c6859e817f0eb405f8406843b064c0ca420f82f2154a105c18506161e04103c7fb037d081618b87ec81bf035c06f413b908a04ea0fac1f502ce0a9a100c3af087507fe0c680d483fb028407541fb8ff61d9a0fcc2c106660b4a0fac1ef07360dcc3cb41f3837e00f43fd41f18ff60e7a0edc33d03b507be18681ed873a0e8415c87fa818f031c0cf40cf8522033a0f5c33305b104be1ce826f026a1e52032c1e7057e01c41788803025e1e6c107825f00ca166a03dc2b300f5078e189870281d70cd407541df867a230a071c0e30895049e260812683ab1ed436041cf8982227a00ac0150d81070e33886c08233046436041bf8fa61b020dec7ad0d8106e635986c0836b1ccc36041b3909a1b020d6c78f0d8106a62b786c0834b20ac36041a1906a1b02002c4c10009067e3ab86c0833707e4360419983ea1b020c9c1ff0d8106361e386c0831314dc360418583f61b020c1c4cb0d81060627986c082e313bc360416d89ea1b020b4c4ed0d81059627886c082c3130413a415f898208120adc4c1040d056626986c082af13443604153898213fa0a7c4c10795052e36686c0829313ac3604147898214020a2c6e90daa2292085c3330cc50216042810a827b010c06d87f70e7e1e5a099c4050536151a098c1bb0ea104ae0218317045104a61d88716824f105c02e84fd113d0496011858882430e841ce83750e75043e1a0882480330dbc00c410980e2) (ReplayFast.packedGroup 6 0x29628885c2812f09ac133400980121ab204ac33510f6028406d40918caa17dc05b407d8d7201f41a386ae810717cc36980a48103118434b407f801a1ab203ec47b00ed01ee0cd820480f30634226405788f2015c0a64077827e15b203ac2cb063101b60be807d073a0dd43fd848f02d101ae097839a80d305b40af4063812218aa01ac18d033e11140a18268804f02040668424804b013402582c703f9005634f83110dea16dc0e4807f0fd1004629882310a161824190400d8d3e0654006807b001a1a7c0ca8119068201a4370400d8d3e046400a8035032a00940138697001a001435481f703ba0c2c35f804106520d1c1a2869d0d4a024c0d880ef0bda063c00886b509fa102c0e74011812606c407785f30da617d42c985ed0c060b0425084d9012a004428880db064a21ec120835310c2044a020c0f30d71003634f8119002a00d40ca8025004e1ae41858697008200343f5404183ee009c36186b906161a5c0068041068e058c1cc40418d4a1aa434e8697012602e2013c6a903ee0c2c34b8075004e1a940358063008101ae04b80270d4a01ac0fb830b00c6073c1cf807700c204d409c844f08921aea035c2c109aa13f427c86b50d7e12841d280dc80c7175c34e833306a61fec03181270d6a01ac02e402786160d143f5851d03ae1fec0368077004d01d63548697012e037c02e4041810609741cf40258d3e00d40ca830b0232005402080790d721aa401480c10ff61a5c1a9807501be1afc01280e50d4900960e3802501c1039636186a9066214ac33d40e1868a22aa06fc6c30d52034c352834508ba03aa03ac2c10ff60c2c03a87810d7e175c35a84a109b20e9434e80dd06661a9406481d7068a14740cb806c81bb0cc40d880c880f3010434f8195006a005408c869700f2030618582fa810705fc1cf40798d520c2c1a987fb00c600343c085d701e61ad434e8329068a1a9403586bf00eb13e428b80790aa101ae04982c1094206c426c82d90022037c2f6400d8d520b043fd8353084e1b0c04186950d1e17dc304864f001a1a941a2807506661a74466817300a2048c03581c501fa06dc126407585820c8c07e806b11021a72035c34508f605cc44c400d85821fec0318353084e0c2c19888a506461afc07e800d0d3a23341a38173023e01d403581310389003619882c10126003413a40b981a6017205ac811018210da041c3530cf5010634f8195008202d435c404182321a5c34f8195061601040e487c900cd01ee1a080ea8083043c0ca4035832a005434f82b505521b0c35280410426043c01a40418d3e005439d82a90d4a0ad4361830b01ba010401ac6a9006a017600286be808307240874035859e229432a85f7010500560ca869f006a005435a4035861606140b681bf06160dd43fd873b0081005634f830b037e1a7c1e7805d0d7e00d400480150d4a01ec05ac34100d101ee3fd806306a61afc354807105820cc4041807b0bd9020e05b86a880f7180c37e8321064602d405c85730462118c385405d861606140df817100f61fec4418224806b046435c869f001200543528185006a1aa418584510d761f241a080e0806b1ae416081b1066200a43ec806e802b0c2c10382a90616061401a80150f92002c35b81b700d614941a28256802b061402e853d02f5002634f818502321b0c0c08009055a0004357830b0416228c35a87c90d76039442584510d71002634f86c3030206140048307002a050415282210392020c0ca8341090d002634f86c30302061408c869700021abc185820b056a1ad4110889b00121184090400980120f240e181d8824306040c2830b056a04dc3e4889b037e0e4400582ff025206e403c844304c9046634f803d0329035e08180ff0e15034e160814a807b035c18786b5028e05bc01e80b1101500f60a38209007a034c0e486a911061afc08c84a101ae1ad409e86bb0d72106c0908557032206dc0f986a50d862294084864c828f082401e80d303921aa444186bf0232128406b86b5027a1aec0cb869d028e1ae420d809d01de04242f64147841200f406981c90d520b0444186bf01ae1ad408c84270242022c02f8191036e07cc352814b0d8504860d1820f06e61d9a069c0d70d6a0c3c069873f0f2e05aa07cc5f701df0b040f540d78332035c0bc81fa81af035c3fd81ae81af035c08c83cf029e0fba06bc30f01f603bc06b873b035e0bdc11380f904aa0fdc12d40f9807a006c07780d3079e046400581bb02a503be187873f0f2e069201ec30f01de051c07c812101de0c3c01e821903e105ae02180f8828f04840fb8146824303bc090830f02d61cec1c78300828f035c17b879900c103be0a380ee835f0c3c1cf88750e7506960cc80f883471e5c187820f0f2603d20ccc03d03f5017e02f86b882970cc444e4119830a0c3c3d081a900ba04640a5817b8a7206d20b5c30f043e03bc01e81f082d305ec128826482bf06640ab414d8496096a0a4c4790ddd051e151879681d70c2c09080eb02d61cec1cd413786160ad4075839a8137026c1d585b906c904a63fd87e3101902fe2f586d3096a02fc2a340dd86ea0372093c2b7024d03de0ee87a081d71fec0bf812081bf180c13a40db8202040c2f740cf86220e6c1ce816b0e75029e0a1825e80db095c127806d026e029a056c5970dcd029e13b806080b7))) (q (q (ReplayFast.packedGroup 6 0xac32685f90c06195c03a857f05ea0c8c2b3841b01fe0f142da80d080571afc07482cf0166136c2af84a1034e0c4c1b2814b012a181c380865b0b5e234c0c38554804f004400080a30d5d005e08a830d01ae07b2008c05d0d52017c19e86bf0362000435786c30d720024008802b002e1ab4186802680931afc0d88817009203e432a40278d7e136c25086b90362009c077808b0132012428887070962193402a8109084615ea024c08d01320b0419e86bf0362205c32686550c0601542f480c10b021a0c116827506de163a013c6bf09b612840d885f30da612c41d184790865005e0a086be80231aa400086af00ba010416086bf0d86002425086b900be0cf403f836b00221a5c04981430bfa17b4301810901c20c8c1188103004e18aa008c07f06d6000435786c30d3e0ad435482c10d7e0024250804900be0cf40d88317028e1ad426c8017029a022c04c80110a22025430386510c35004635f84a1002212fc326860301290176354805f00021abc36180490012032c35f84db094202740d880ef01ba17b42f983ab00aa04241c686d3083e0172065c6bf0d860124354805f00021abc22d86b5013a06c434f807f029a113c2f686bb0bf21a6427e82b500020c5c02181f3025604c40ee801b02b900fe01f81a880bf000435780d700be010602086c280bf1b0c024805f0d5a000435780d70d8607bc34c40c580921b0a02fc0c505d2000435782090d8600240f3805e818b000435786c30d3e0ad402480d7027e03cc37040af84461aea04dc0c30d2d0196236809d09b61f0c06585ed0bea17cc2fc86370b221b4c04d8064812f025c094813e81470c4c05780a305c50116021816d101621cc39d804481870c5c34f40298d5201fc014874e816302c440540c1848e044419240b58efe0392042c237021e021408e402f8d3e1b0c354802f0d6902960918696810f010c073816a80f708dc08f4073824e0302036c11501e2021c08d40618d861afc27186b4808b01ec3cb402586d601b2011c58d0ca21782009c3310d510026004816504a6002420580250ad200240b2802501ae0294039813910fe15441cb8393031201841a080490046177c00983e3008a035406c80c501e9004e1d983fb00260f7a052c56b004902861708701022e006c061402580120594205851b0e2200941ed405f8d7e1a7c35680eb0d51009607980090092008e0c685de8013048400486a9068203ca004c005024214f435f86b50046135405a869f001211e4079836b056a0b0405c81b101ae0ca403880490a3604e42a583eb0a4e10ec04582d90bda17cc30186fd01c221ec01280a10aee08c411681010206036c35188a10249008e09080f30582001435f80b903620ca435a82cf084e012429e80230d5a00241048461000e1a5c05282d90bda180c425805f03261f140d940a58242022c425402381e60b0405c81b101ae0ca40248229002f0dac2f685f50be6180c36980e110f602840a5822d020203fc08188a1096a08f400b80a5004605520a6c2bf06620b62059c6a9068202ca09fc317022a0e8209cc1810f61048635a86b908b6012208fc0d70ad902962d1870b014a12b2086c1ab0f0a219a061c10d0185031608680c48237046c34e411d823e1a7208cc11d0d390146028869c817702ec34e411582de1a7206bc3470d3902be19f869c815302a434e40a3815e1a72036c33501ad01960d58064804b0cd4012406389ca046202cc4e5024100de186806c80570b0403880f30652012434b809302a204e42f685f50be6180c01b85930b221b4c00286bf09b612841ac802b00b2045423580630e1501ae18280a300d60bf2095c0430e3604ac39d81670ae904e604981de824704e41898194821f048c34e407984da01e41c040eb866203aa085c8b30c76042a039c41700e502de05b86a881d71b9431d88b2816b1ad427386be80bb0d642f7405782f206a2019c30d006606a2029c321064608d408185868093065402484d50a36014c15a82430aa1014e02484d50d3e017400286bf09ce1ad402b80530d721aec11b810f01d5017626d805c80c70dbc06b40498a3608dc0fa827f06821aa4454869d06521a5c04980b50d7208dc09b80050d7e06c416082d90be61b4c0a585ed08be018c15d86b50212128402440b584fe22a41a082370486000c15d813f016a0e5c22585510a9a053c0c1414b8946144425740d7864221ec11680d682870ca41a381430da102f605e869c816302c434e4097812e1a7203ec33700f9051e02184fd109204c203ec33d00fa1a72042c0850d19050e049869c825f05dc34e40df861a02e406f879706e604bc1cd414186d6137a09fc243047e210c12d40e581ca089a093c3a106fa09c4093413d8e8e1a9208bc23b022d04e614486a4826f188435241358b061a92098c23b0e71014602886a4825f0a84352412985521a92093c23b0579001e11d8006812f0d0c352402b80560a3a02cc65704c20a0c0f2809700b101a610f82210086054a01cc1ff031a05b403480390015048614885408233144c33a40c9858e15fa031c5590852107c20e806301910246048806e8093092c0b2804881bb0b0406e41138d6a06b435d410f849609e2075c4530d2d03963b4815a81c30b1c1b5832081bf075c35240cd85621a92060c341062605f41ce40b9868a1a9205bc09303b5) (ReplayFast.packedGroup 6 0x652006c18b00a5002e00180b908f204d2003c6e10c2a1ae435a80e9089e1a7c003816d004e1aea003c0010006048c354800b013a000435780c30006001c006803d000604a429e819700d2058405c813c801b0004357800b0006001c29681230d5201fc077868b04e5002e3578003012d001e06186c30d3e1ad400680cd09fa02e40048043016a0e6a001c00700021abc23c8003068201da001c0010d5e001c00c800f08f20054104842700061afc00885130a7a1aa4017807d0d2e05f40a4825f08fe012400986ad061a016c019848f0016064c3d040138d7e004c3724019800e000c35a80010d5e006435481e30101006635f80110a26000c35a83ff0a7a018400a82910a8e19cc0d38007084e01f40114015800e109c00180110a7a018400086af0d7e144c03f80150d5206c403e82bf08f2020c16940138bda1bf4136400f81ae04bc03d87d1001d001e35c800300021abc008853d000e004c104850300321aa41a0801d0d5a2094403806b022e006c01881a10015007600882910d7e000c35a84e9034e082400086af0a2614f4174802b02761a5a00cc6b90d7e000c35a80910021004e00186b50d720004357801d00320004357807f0d72000c35a80110d7e1aa40d8806f057e193432a86030bee00a40be801306d60b64191808b013a03f406b82370231007635c80030ec1001e35f80030d6a1ae4008853d00c2144c29684a10a32193432a86510cae1764339802d000e0a442a183d30c95001e00086af00061ad435c800700330b3c22f80b2800f004435f86b90a26000c35a85190c9a195c447807f03d21bf4301855f094214b435482bf0026034c1b58109064601d404e809f0aee107409683768007000c00086af003e004429e80190682007435c800704120084356802500561a5c22986bb031a167c071811705cd00c6008853d104100ae1a0817d062601ca012c0110cee1afa010c341060a00dc050401f8d7e00740d380110a260a4426b800700021abc00c83410412007c3568305014200c42ef401f8d7e00740d380110a260a4426b85df003a004435f85130ac60a44272836b0e0a149c0d3818d02b2077400f85d30c9a19bc10684b500c60084076401f8bf21bf403c4019803a001c1e786a90056109c00c8479109e0b0419e86bf0022139414881a70a2603bc08385f3009a012c05f4019803a00ac00882910d7e1aa426383cf000e109c012833d00e213940d385130582007c34b8093016e1ffc01181070be6181c348804b0da600642e6819d10dd007e00882910d7e131c1e78007084e009435680010d5e0c3401f81ad0d76007c045805701f5007e24182c100220cf435f807109ca0a440d38513003e03bc08386070ce6179434885f7009a012c00c82750b8209142e6870b063e11ac21085a8804b0cf435f801109ca0a4428987f9057e009408685f3013202342c888310af100ae00386a9003a1ae40158007013a009435f80110a26069c19e8291003e1794124804d048a1a0c30382c101de08b411782750be60dbc2c8886f10b1009635f80110a26069c19e801f0bca1a0c30384e50ff20afc2f986d306b20092015c0110d7e144c02486a8803f1634055401d80021abc00e801f002b0d0400a401f803a003403f869f000e000435780110d7e1aa419e82bf003e11e41b581450056024c01d85fd018e1aea015c697013605f401c816b014e021a00fc0070d520cf403f801f0056115c01a86ba80571a7c03f86a9000e0cf400f82bf0d7e06c400086af01361a5c01c80450d76022c16c85ed0dfa225200fc011057e051435f401d801a1a7c00086af0d72007c16783410d9202cc22e80cf06a600ac033831106820072015c00700fe1a7c00086af0622019c35f83350022144c1e7843d00561934353889080571afc250852d058e158c30186570dfa032419187db0aee107407f83c5008e122200fc6b900fe001c00886bf0d5206c419e82bf013a0b642f685f30bf21b4c4528041003e1a7c03f804f00561a5a027c0010d5e05f4334816a803f1a7c00886bf0d52001c19e807f057e06c435c809d05b217cc36988a502da113c35d801f004d010600886bf0d52001c19e807f057e06c435c809d05b217cc36988a50bda17e400086af013600ae22986bb018e1b9a00ec16d031a088c0ab82df042a1cda003c0010d5e001c09782370466096a007c3f90109001e003801d017a109c4668200800f1afc35481b100e2007421380110a26233403e802b04120a442728349000e008c33985e50d22016409985c1048a0924297822b0d4615cc00786ad040202ec054821d0015003e35f82bf06e20434007804e80571aa400086af00221afc03f800d057e00ac074814508ae02bc21b402b8d3e026c34b81150161007600086af003a1ae40518698803b007c34b801100560f3c35f805500821a7c2ef80110d7e1aa41e7843d031a044c3568013057e0a440d885130ff2043401185f3074619cc2c88063003a1f9a02ac4e50d3d00ae1e7804102da00aa020c6bf0d5206c400885130a7e14b444884c7080a193414386570dfa1f6c020827b0789010631285ab090a179a015c5df004f063434b80430e6d004606280270d2e000435780110682117402040278d86009c00086af00220d04004804103de1ab422d80e9059e02cc0f3836b058e0cd42af86bf0942)) (q (ReplayFast.packedGroup 3 0x4c0ba864f05ae022c21585ad094200fc03680510351004e34b842700021abc00b86c3061a003c35f865909761aec08980f7111d004600086af00060044361878b026d004600180a50d520afc213800f000e1e0c35f84e50026005441b801102ea193c3e1808f0b7e0222008c68f002100560078427000e000c05286a900261afc27282bf0f0612ec00a81750c9e16fc3e1808f085610b425884a50c3215f424085a50b6209b4082869501a202b200ac6bf0cb21a3c2f18011802209b2009c45b001d004635a800f08fe120c14086ba801b0b04199800306d6042c07082630019003e11b80010d5e000c397400b8016) (ReplayFast.packedGroup 2 0x14000800b0d710006007845d00061a5c00086af01be000c05286a9001e109c00380110d7e027435687c30bda180c00086af00ca002436184e50be61b4c3c1850f00190046007845b001e109c00386bf0d2e000435780110d5a005c36184e50006029435482c1061a01c43c180b90d6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h124 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u29 := (R (R (R Z4062 u60 60) u93 93) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z961,Z2029,Z3579⟩,⟨(R u1 Z402 1),Z1182,(R u63 Z2385 63),Z3854⟩,⟨(R u29 Z605 29),(R Z1392 u123 123),(R Z2698 u124 124),(R u29 Z605 29)⟩,⟨Z805,Z1614,Z3322,Z805⟩⟩,⟨⟨Z141,Z1018,(R u57 Z2076 57),Z3645⟩,⟨Z467,Z1210,(R u57 Z2490 57),Z4000⟩,⟨Z703,(R (R u29 Z1469 29) u61 61),(R u126 Z2797 126),Z703⟩,⟨Z873,(R Z1658 u128 128),Z3382,Z873⟩⟩,⟨⟨Z186,Z1086,(R u44 Z2177 44),Z3754⟩,⟨Z487,(R u57 (R u29 Z1242 29) 57),Z2594,(R (R Z4159 u60 60) u124 124)⟩,⟨(R u71 Z748 71),(R u126 Z1539 126),(R Z2881 u64 64),(R u71 Z748 71)⟩,⟨Z899,Z1765,Z3452,Z899⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1139 7),(R u44 Z2241 44),Z3809⟩,⟨Z538,(R (R Z1336 u89 89) u122 122),Z2657,Z538⟩,⟨Z785,(R u63 Z1560 63),(R u63 (R u57 Z3011 57) 63),Z785⟩,⟨Z921,(R Z1868 u108 108),Z3525,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z970,(R u102 Z2048 102),Z3596⟩,⟨(R (R Z436 u89 89) u105 105),Z1187,(R Z2404 u39 39),Z3875⟩,⟨Z626,Z1423,(R u37 Z2716 37),Z626⟩,⟨(R u1 Z817 1),(R Z1630 u64 64),Z3330,(R u1 Z817 1)⟩⟩,⟨⟨Z157,Z1022,(R u44 Z2119 44),Z3663⟩,⟨Z473,Z1219,(R u57 Z2503 57),(R (R Z4031 u60 60) u124 124)⟩,⟨(R u7 Z714 7),Z1500,(R u63 Z2808 63),(R u7 Z714 7)⟩,⟨Z878,Z1728,Z3388,Z878⟩⟩,⟨⟨Z247,Z1102,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3762⟩,⟨Z496,(R u57 Z1250 57),Z2619,Z496⟩,⟨Z761,Z1543,(R Z2906 u128 128),Z761⟩,⟨Z904,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3500,Z904⟩⟩,⟨⟨Z360,(R u7 Z1148 7),Z2330,Z3823⟩,⟨Z546,Z1341,Z2666,Z546⟩,⟨Z791,(R u29 Z1565 29),(R u126 (R u125 Z3193 125) 126),Z791⟩,⟨Z932,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3534,Z932⟩⟩⟩,⟨⟨⟨Z61,(R Z996 u28 28),(R u102 Z2052 102),Z3616⟩,⟨Z451,Z1195,Z2435,Z3883⟩,⟨Z657,Z1431,Z2760,Z657⟩,⟨(R u65 Z840 65),Z1635,Z3335,(R u65 Z840 65)⟩⟩,⟨⟨(R Z163 u3 3),(R u29 Z1032 29),(R Z2142 u58 58),Z3694⟩,⟨Z479,Z1223,(R Z2565 u58 58),Z4105⟩,⟨(R u7 Z723 7),(R u29 Z1505 29),(R u63 Z2817 63),(R u7 Z723 7)⟩,⟨Z882,(R u102 Z1750 102),Z3424,Z882⟩⟩,⟨⟨Z287,Z1125,(R u44 Z2225 44),Z3778⟩,⟨(R Z515 u3 3),(R Z1309 u28 28),(R (R Z2644 u113 113) u123 123),(R Z515 u3 3)⟩,⟨Z771,(R Z1547 u93 93),(R Z2911 u128 128),Z771⟩,⟨Z908,Z1822,Z3506,Z908⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1163 71),(R u126 Z2367 126),Z3827⟩,⟨Z593,(R Z1365 u28 28),Z2679,Z593⟩,⟨Z797,(R u63 Z1572 63),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z797⟩,⟨Z944,(R u102 (R u101 Z1936 101) 102),Z3566,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1002,Z2057,Z3620⟩,⟨Z457,Z1200,(R (R Z2484 u108 108) u128 128),Z3961⟩,⟨Z690,(R Z1442 u124 124),(R u102 Z2791 102),Z690⟩,⟨Z865,Z1653,Z3341,Z865⟩⟩,⟨⟨Z182,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3733⟩,⟨Z483,Z1228,(R (R Z2589 u113 113) u122 122),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u71 Z740 71),Z1512,(R (R (R Z2856 u103 103) u117 117) u127 127),(R u71 Z740 71)⟩,⟨Z892,Z1754,Z3430,Z892⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1129,(R u44 Z2232 44),Z3786⟩,⟨Z526,(R Z1313 u58 58),Z2650,Z526⟩,⟨Z775,(R u29 Z1556 29),(R u57 Z2926 57),Z775⟩,⟨Z915,Z1854,Z3515,Z915⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z1172 71),(R u126 (R u102 Z2372 102) 126),Z3833⟩,⟨(R Z597 u108 108),(R Z1388 u89 89),Z2686,(R Z597 u108 108)⟩,⟨Z801,(R (R Z1602 u93 93) u127 127),Z3317,Z801⟩,⟨Z950,(R u102 (R u101 Z1941 101) 102),Z3572,Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z964 u67 67),Z2030,Z3589⟩,⟨(R u65 Z415 65),Z1183,(R u63 Z2388 63),Z3861⟩,⟨(R u29 Z609 29),(R (R Z1393 u89 89) u123 123),(R Z2699 u124 124),(R u29 Z609 29)⟩,⟨Z808,(R Z1627 u28 28),Z3325,Z808⟩⟩,⟨⟨Z154,Z1019,(R u57 Z2080 57),Z3647⟩,⟨Z469,Z1213,(R u57 Z2493 57),Z4011⟩,⟨Z704,(R (R u29 Z1470 29) u61 61),(R u102 Z2798 102),Z704⟩,⟨Z875,Z1712,Z3384,Z875⟩⟩,⟨⟨Z187,Z1089,Z2214,Z3755⟩,⟨Z488,(R u57 Z1244 57),Z2615,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u71 Z749 71),Z1540,Z2882,(R u71 Z749 71)⟩,⟨Z901,Z1773,Z3456,Z901⟩⟩,⟨⟨Z334,(R u7 Z1141 7),(R u37 Z2291 37),Z3810⟩,⟨(R Z540 u67 67),(R (R Z1337 u89 89) u122 122),Z2659,(R Z540 u67 67)⟩,⟨Z787,(R u63 Z1562 63),(R u63 (R u57 Z3012 57) 63),Z787⟩,⟨Z922,(R Z1869 u108 108),Z3528,Z922⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z992 u28 28),(R u102 Z2049 102),Z3613⟩,⟨Z440,Z1191,Z2415,Z3880⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1425,(R Z2722 u61 61),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u1 Z823 1),(R (R Z1631 u28 28) u64 64),Z3331,(R u1 Z823 1)⟩⟩,⟨⟨Z158,Z1023,Z2126,Z3665⟩,⟨Z476,Z1220,Z2541,Z4043⟩,⟨(R u7 Z716 7),(R u29 Z1501 29),Z2810,(R u7 Z716 7)⟩,⟨Z879,Z1732,Z3390,Z879⟩⟩,⟨⟨Z261,Z1114,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3763⟩,⟨Z499,(R u57 Z1251 57),Z2626,Z499⟩,⟨Z764,(R u126 Z1544 126),(R Z2907 u128 128),Z764⟩,⟨Z905,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3501,Z905⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1149 7),Z2333,Z3824⟩,⟨Z574,(R Z1362 u28 28),Z2674,Z574⟩,⟨Z794,(R u63 (R u29 Z1566 29) 63),(R u126 (R u125 Z3194 125) 126),Z794⟩,⟨Z935,(R u102 (R u101 Z1932 101) 102),Z3536,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z997,Z2054,Z3617⟩,⟨Z452,Z1196,(R u44 Z2442 44),Z3884⟩,⟨Z673,Z1432,Z2766,Z673⟩,⟨(R u65 Z849 65),Z1643,Z3337,(R u65 Z849 65)⟩⟩,⟨⟨Z178,(R u29 Z1038 29),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3696⟩,⟨Z480,Z1225,(R Z2566 u58 58),Z4106⟩,⟨(R u71 Z733 71),(R u29 Z1506 29),(R u63 Z2824 63),(R u71 Z733 71)⟩,⟨Z883,(R u102 Z1751 102),Z3425,Z883⟩⟩,⟨⟨(R u102 Z288 102),Z1126,(R u44 Z2227 44),Z3780⟩,⟨Z522,(R (R Z1310 u28 28) u58 58),(R (R Z2646 u113 113) u123 123),Z522⟩,⟨Z772,Z1553,(R u57 Z2920 57),Z772⟩,⟨Z910,Z1825,Z3508,Z910⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1165 71),Z2368,Z3828⟩,⟨(R Z594 u108 108),(R Z1366 u28 28),Z2680,(R Z594 u108 108)⟩,⟨Z798,Z1584,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z798⟩,⟨Z945,(R u102 (R u101 Z1937 101) 102),Z3568,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1011,(R u57 Z2067 57),Z3632⟩,⟨Z458,Z1201,(R Z2485 u128 128),Z3965⟩,⟨Z699,(R Z1445 u124 124),(R u126 (R u102 Z2793 102) 126),Z699⟩,⟨Z866,(R Z1654 u128 128),Z3353,Z866⟩⟩,⟨⟨Z183,Z1076,(R (R Z2168 u105 105) u122 122),Z3735⟩,⟨Z484,Z1229,(R (R Z2591 u113 113) u122 122),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u71 Z742 71),Z1514,(R (R (R Z2858 u103 103) u117 117) u127 127),(R u71 Z742 71)⟩,⟨Z894,(R u102 Z1755 102),Z3443,Z894⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1132 7),(R u44 Z2234 44),Z3787⟩,⟨Z529,(R (R Z1314 u28 28) u58 58),Z2651,Z529⟩,⟨Z777,(R u63 (R u29 Z1557 29) 63),(R u57 Z2927 57),Z777⟩,⟨Z916,(R Z1865 u108 108),Z3519,Z916⟩⟩,⟨⟨Z386,(R u71 Z1174 71),(R u126 Z2374 126),Z3835⟩,⟨(R Z598 u108 108),(R (R Z1389 u89 89) u123 123),Z2689,(R Z598 u108 108)⟩,⟨Z802,(R (R Z1603 u93 93) u127 127),Z3318,Z802⟩,⟨Z952,(R u102 Z1957 102),Z3574,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z966 u67 67),Z2031,Z3591⟩,⟨(R u65 Z418 65),Z1184,(R u63 Z2392 63),Z3866⟩,⟨(R u29 Z615 29),Z1421,(R u37 Z2710 37),(R u29 Z615 29)⟩,⟨Z809,(R (R Z1628 u28 28) u64 64),Z3326,Z809⟩⟩,⟨⟨Z155,Z1020,(R Z2086 u33 33),Z3651⟩,⟨Z470,Z1215,(R u57 Z2497 57),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u7 Z707 7),(R (R u29 Z1472 29) u61 61),(R u126 (R u102 Z2799 102) 126),(R u7 Z707 7)⟩,⟨Z876,Z1726,Z3385,Z876⟩⟩,⟨⟨(R Z188 u67 67),Z1098,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3756⟩,⟨Z491,(R u57 Z1245 57),Z2616,Z491⟩,⟨(R u71 Z751 71),(R u126 Z1541 126),(R Z2884 u64 64),(R u71 Z751 71)⟩,⟨Z902,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3469,Z902⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1145 7),(R Z2299 u61 61),Z3820⟩,⟨(R Z541 u67 67),(R (R Z1338 u89 89) u122 122),Z2660,(R Z541 u67 67)⟩,⟨Z788,(R u63 Z1563 63),(R u57 Z3014 57),Z788⟩,⟨Z924,(R Z1870 u108 108),Z3530,Z924⟩⟩⟩,⟨⟨⟨Z35,Z993,(R u102 Z2050 102),Z3614⟩,⟨Z446,Z1193,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3881⟩,⟨Z652,Z1426,Z2753,Z652⟩,⟨(R u1 Z827 1),(R (R Z1632 u28 28) u64 64),Z3333,(R u1 Z827 1)⟩⟩,⟨⟨Z160,(R u29 Z1025 29),(R u44 Z2132 44),Z3670⟩,⟨Z477,Z1221,(R Z2562 u58 58),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u7 Z720 7),(R u29 Z1502 29),(R u63 Z2811 63),(R u7 Z720 7)⟩,⟨Z880,(R (R Z1734 u33 33) u38 38),Z3395,Z880⟩⟩,⟨⟨Z264,Z1123,(R (R Z2222 u105 105) u123 123),Z3775⟩,⟨Z503,(R u57 (R u29 Z1253 29) 57),(R (R Z2641 u113 113) u123 123),Z503⟩,⟨Z768,(R u126 Z1545 126),(R Z2909 u128 128),Z768⟩,⟨Z906,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3503,Z906⟩⟩,⟨⟨(R u71 Z362 71),Z1151,Z2342,Z3825⟩,⟨Z575,(R Z1363 u28 28),Z2676,Z575⟩,⟨Z795,(R u63 (R u29 Z1568 29) 63),(R (R u126 (R Z3210 u122 122) 126) u128 128),Z795⟩,⟨(R Z940 u3 3),(R u102 (R u101 Z1933 101) 102),Z3563,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z999,Z2055,Z3618⟩,⟨Z453,Z1197,(R Z2459 u64 64),Z3886⟩,⟨Z675,Z1434,(R (R Z2777 u38 38) u62 62),Z675⟩,⟨(R (R Z859 u89 89) u113 113),Z1644,Z3338,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z179,(R Z1046 u5 5),(R (R Z2165 u105 105) u108 108),Z3701⟩,⟨Z481,Z1226,(R Z2567 u58 58),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u71 Z736 71),(R u29 Z1508 29),(R Z2829 u39 39),(R u71 Z736 71)⟩,⟨Z884,Z1752,Z3427,Z884⟩⟩,⟨⟨Z290,Z1127,(R u44 Z2228 44),Z3783⟩,⟨Z523,(R (R Z1311 u28 28) u58 58),Z2647,Z523⟩,⟨Z773,(R u29 Z1554 29),(R u57 Z2921 57),Z773⟩,⟨Z912,Z1831,Z3510,Z912⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1167 71),(R u126 (R u102 Z2369 102) 126),Z3829⟩,⟨(R Z595 u108 108),Z1367,Z2683,(R Z595 u108 108)⟩,⟨Z799,Z1585,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z799⟩,⟨Z947,(R u102 (R u101 Z1938 101) 102),Z3569,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1014,(R u57 Z2070 57),Z3635⟩,⟨Z459,Z1202,(R (R Z2486 u108 108) u128 128),(R (R Z3977 u60 60) u124 124)⟩,⟨Z701,(R Z1446 u124 124),(R u126 Z2794 126),Z701⟩,⟨Z868,(R Z1655 u128 128),Z3359,Z868⟩⟩,⟨⟨Z184,Z1080,Z2170,Z3741⟩,⟨Z485,Z1231,(R (R Z2592 u113 113) u122 122),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u71 Z745 71),Z1517,Z2859,(R u71 Z745 71)⟩,⟨Z895,(R u102 Z1757 102),Z3445,Z895⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1135 7),(R u44 Z2236 44),Z3789⟩,⟨Z531,Z1331,Z2653,Z531⟩,⟨Z778,Z1558,(R (R (R u57 Z2929 57) u58 58) u61 61),Z778⟩,⟨Z917,(R Z1866 u108 108),Z3521,Z917⟩⟩,⟨⟨Z387,(R u71 Z1175 71),(R u126 (R u102 Z2375 102) 126),Z3837⟩,⟨Z599,(R (R Z1390 u89 89) u123 123),Z2692,Z599⟩,⟨Z803,(R (R Z1605 u93 93) u127 127),Z3319,Z803⟩,⟨Z954,Z2011,Z3575,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z969 u67 67),(R (R Z2033 u38 38) u39 39),Z3593⟩,⟨(R u65 Z424 65),Z1186,(R u63 Z2401 63),Z3868⟩,⟨(R Z621 u5 5),Z1422,(R u37 Z2712 37),(R Z621 u5 5)⟩,⟨Z811,(R (R Z1629 u28 28) u64 64),Z3328,Z811⟩⟩,⟨⟨Z156,Z1021,Z2117,Z3661⟩,⟨Z472,Z1217,(R u57 Z2499 57),Z4025⟩,⟨(R u7 Z713 7),(R (R u29 Z1473 29) u61 61),Z2806,(R u7 Z713 7)⟩,⟨Z877,Z1727,Z3386,Z877⟩⟩,⟨⟨(R Z190 u67 67),Z1101,(R (R Z2218 u105 105) u108 108),Z3757⟩,⟨Z493,(R u57 (R u29 Z1248 29) 57),Z2618,Z493⟩,⟨Z758,(R u126 Z1542 126),(R Z2885 u64 64),Z758⟩,⟨Z903,Z1799,Z3477,Z903⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1146 7),Z2329,Z3822⟩,⟨(R Z545 u67 67),(R (R Z1339 u89 89) u122 122),Z2663,(R Z545 u67 67)⟩,⟨Z790,(R u29 Z1564 29),(R u57 Z3015 57),Z790⟩,⟨Z926,(R u37 Z1885 37),Z3531,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z994 u28 28),(R u102 Z2051 102),Z3615⟩,⟨Z450,Z1194,(R (R (R Z2434 u103 103) u109 109) u127 127),Z3882⟩,⟨Z653,Z1428,Z2754,Z653⟩,⟨Z833,Z1634,Z3334,Z833⟩⟩,⟨⟨Z161,(R u29 Z1028 29),Z2135,Z3691⟩,⟨Z478,Z1222,(R Z2563 u58 58),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u7 Z722 7),(R u29 Z1503 29),(R u63 Z2815 63),(R u7 Z722 7)⟩,⟨Z881,(R u102 Z1749 102),Z3397,Z881⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z1124,(R u44 Z2224 44),Z3776⟩,⟨Z509,Z1288,(R (R Z2642 u113 113) u123 123),Z509⟩,⟨Z770,(R u126 Z1546 126),(R Z2910 u128 128),Z770⟩,⟨Z907,Z1818,Z3505,Z907⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1161 71),(R u102 Z2366 102),Z3826⟩,⟨Z577,(R Z1364 u28 28),Z2677,Z577⟩,⟨Z796,(R u63 (R u29 Z1569 29) 63),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z796⟩,⟨(R Z943 u3 3),(R u102 (R u101 Z1934 101) 102),Z3564,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1000,Z2056,Z3619⟩,⟨Z456,Z1199,(R (R Z2482 u108 108) u128 128),(R (R Z3957 u60 60) u124 124)⟩,⟨Z678,Z1437,(R u126 Z2790 126),Z678⟩,⟨Z864,Z1646,Z3339,Z864⟩⟩,⟨⟨Z181,Z1050,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3713⟩,⟨Z482,Z1227,(R (R Z2588 u113 113) u122 122),Z4132⟩,⟨(R u71 Z739 71),Z1511,Z2839,(R u71 Z739 71)⟩,⟨Z891,Z1753,Z3428,Z891⟩⟩,⟨⟨(R u102 Z293 102),Z1128,(R u44 Z2230 44),Z3784⟩,⟨Z525,(R (R Z1312 u28 28) u58 58),Z2648,Z525⟩,⟨Z774,(R u29 Z1555 29),(R u57 Z2922 57),Z774⟩,⟨Z913,Z1848,Z3512,Z913⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1169 71),(R u126 Z2371 126),Z3830⟩,⟨(R Z596 u108 108),Z1384,Z2685,(R Z596 u108 108)⟩,⟨Z800,(R (R Z1601 u93 93) u127 127),(R u63 (R Z3237 u61 61) 63),Z800⟩,⟨Z948,(R u102 (R u101 Z1940 101) 102),Z3570,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1017,(R u57 Z2074 57),Z3644⟩,⟨Z460,Z1209,(R (R Z2487 u108 108) u128 128),(R (R Z3996 u60 60) u124 124)⟩,⟨Z702,(R u29 Z1461 29),(R u126 (R u102 Z2796 102) 126),Z702⟩,⟨Z869,(R Z1657 u128 128),Z3372,Z869⟩⟩,⟨⟨Z185,Z1083,(R u44 Z2172 44),Z3752⟩,⟨Z486,(R u57 Z1239 57),(R Z2593 u122 122),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u71 Z746 71),Z1538,(R Z2880 u64 64),(R u71 Z746 71)⟩,⟨Z897,Z1758,Z3446,Z897⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1137 7),(R u44 Z2238 44),Z3792⟩,⟨Z535,(R Z1335 u89 89),Z2654,Z535⟩,⟨Z780,Z1559,(R u63 (R u57 Z3010 57) 63),Z780⟩,⟨Z919,Z1867,Z3524,Z919⟩⟩,⟨⟨(R u1 Z398 1),Z1177,Z2382,Z3841⟩,⟨(R u29 Z602 29),(R (R Z1391 u89 89) u123 123),(R Z2694 u124 124),(R u29 Z602 29)⟩,⟨Z804,Z1606,Z3321,Z804⟩,⟨Z958,Z2028,Z3577,Z958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
