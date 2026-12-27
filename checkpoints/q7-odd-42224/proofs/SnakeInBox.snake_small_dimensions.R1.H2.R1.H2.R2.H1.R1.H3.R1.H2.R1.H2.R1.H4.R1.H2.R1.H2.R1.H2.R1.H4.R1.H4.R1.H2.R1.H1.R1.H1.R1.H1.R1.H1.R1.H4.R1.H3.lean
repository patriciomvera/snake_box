import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 778319) (lf 1007735)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 132503030833321) (lf 14564384921) (lf 2072769)) (node (lf 720660063086346376) (lf 4362575917) (lf 15101206689) (lf 3178833)) (node (lf 2617548835) (lf 1630403) (lf 1908905) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 138550008840236) (lf 9463472261) (lf 9463472261)) (lf 97318390292621) (lf 6107603027) (lf 1728691)) (node (node (lf 10403111059) (lf 16107823216) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 53332555817045) (lf 3195149)) (node (lf 85837127663781805736280084) (lf 1135012671898730668) (lf 59930162520133) (lf 3490145)) (node (lf 2751766533) (lf 8412670172895966150788) (lf 68727060930605) (lf 15436144742))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 12544200348022960848916) (lf 8523833435)) (node (node (lf 86321931657349) (lf 138552827412566) (lf 86321931657349) (lf 86321931657349)) (lf 104465887019158) (lf 121510330736797) (lf 3195179)) (node (lf 4228112411) (lf 106115691372719) (lf 108203214782563847118798886) (lf 3408241)) (node (lf 56628003282983) (lf 1044953874766020804) (lf 9298240007368015970476) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 117660629778496) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 999917878962176150) (lf 1139548160517701820)) (node (node (lf 118208171532435) (lf 139654889193596) (lf 118208171532435) (lf 118208171532435)) (lf 138001260044443) (lf 8265145767599913156766) (lf 3162431)) (node (lf 53330676293661) (lf 4362592289) (lf 15638257893) (lf 3506557)) (node (lf 8486322024707362447494) (lf 1053962173398220994) (lf 62129856946257) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 1827023) (lf 1007715)) (node (node (lf 11879456909) (lf 17047249022) (lf 11879456909) (lf 11879456909)) (lf 132504104607913) (lf 1843417) (lf 1144052859925168320)) (node (lf 972865490711134344) (lf 4094009373) (lf 7181475939) (lf 3473749)) (node (lf 15235063971) (lf 55531042086981) (lf 16846282987) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 130304007577741) (lf 14430150867) (lf 8523800631)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 499749) (lf 68725987057749) (lf 3211535)) (node (lf 103914654638235) (lf 69823350956091) (lf 13134550210374361710628) (lf 3424613)) (node (lf 6778298373) (lf 15503909063) (lf 68726792233005) (lf 17046757502))) (node (node (node (lf 10268778629) (lf 117660227125306) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 990910679573217476) (lf 17114816747)) (node (node (lf 702645114753925252) (lf 131956428636256) (lf 702645114753925252) (lf 702645114753925252)) (lf 532535) (lf 9298167940976811344028) (lf 3522861)) (node (lf 10805829783) (lf 105015911309471) (lf 108203214782563297027211302) (lf 3359091)) (node (lf 96218610196643) (lf 1044953874766020744) (lf 69826572574823) (lf 131951596797976))) (node (node (node (lf 9961593105864873607174) (lf 131954281152576) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695639569) (lf 1777753) (lf 14093884496544902398014)) (node (lf 7896026205551422750854) (lf 9224227824150619963546) (lf 53332690051161) (lf 3375425)) (node (lf 106113677910173) (lf 12953575613) (lf 132506789404841) (lf 3408255)) (node (lf 3288670247) (lf 5167947789) (lf 62129722499121) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 62128917192721) (lf 811059)) (node (node (lf 11879587985) (lf 14362992726) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 8255152219) (lf 3227907)) (node (lf 10404369013426501148690) (lf 106115557187757) (lf 15504023779) (lf 3424599)) (node (lf 8338730055520019054755) (lf 14295867589) (lf 62129722712165) (lf 14228185172))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488486540) (lf 14430134419) (lf 1908953)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 68725718556749) (lf 3162391)) (node (lf 121508719730837) (lf 69823216705591) (lf 130307497435301) (lf 3359079)) (node (lf 95119098552453) (lf 15638077639) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 11342585993) (lf 131953878499386) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 990910679573102740) (lf 9372081034554964132026)) (node (node (lf 84022336846697872777953286) (lf 131956697071716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 532521) (lf 53332690034775) (lf 3375413)) (node (lf 12819095707) (lf 140200551833775) (lf 1044962122311188646) (lf 3449251)) (node (lf 127005338443943) (lf 1679555) (lf 110621361574202983892762670) (lf 100066027552796))) (node (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 91882494649641645356941328) (lf 53332287332377) (lf 17114587327)) (node (lf 2214797335) (lf 4362575931) (lf 53332555800657) (lf 3178821)) (node (lf 106113677893785) (lf 12953559201) (lf 16175145189) (lf 3539327)) (node (lf 97318121824393) (lf 14832738501) (lf 13577312605488510795824) (lf 105564391079976)))) (node (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (lf 59926403964965) (lf 15101206673) (lf 2056403)) (node (node (lf 1204243) (lf 15302516836) (lf 1204243) (lf 1204243)) (lf 417811) (lf 14832853147) (lf 3449251)) (node (lf 981871590655615122) (lf 139100906021037) (lf 15504007331) (lf 3318163)) (node (lf 3020202019) (lf 14295801989) (lf 68727060930661) (lf 15033491552))) (node (node (node (lf 1122439) (lf 138550679928886) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 48933972254741) (lf 8389615723)) (node (node (lf 5704425477) (lf 123159664394326) (lf 5704425477) (lf 5704425477)) (lf 100617327796375) (lf 121510733455517) (lf 3522845)) (node (lf 8117414157133615890572) (lf 106115691405495) (lf 1062977070777794724) (lf 3506535)) (node (lf 1026913085091496068) (lf 14564237449) (lf 139104127590573) (lf 13087473688))) (node (node (node (lf 9887797112474236461060) (lf 13087801408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 103367511432038939215151126) (lf 1711436586065559612)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 69825498701855) (lf 3522869)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 62129454243941) (lf 3391869)) (node (lf 127005875298467) (lf 1925327) (lf 8855513644349823500462) (lf 13892812828))) (node (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 119311441764505) (lf 2089185)) (node (lf 84122774184073) (lf 4094124061) (lf 12986944728738600452128) (lf 3162443)) (node (lf 106113677861009) (lf 581699) (lf 15638241449) (lf 11274616839)) (node (lf 1044931881915957412) (lf 15906480269) (lf 16175194289) (lf 13892911144))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 32438613270563) (lf 909391) (lf 974947)) (node (node (lf 5436219409) (lf 16107724912) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 1777877) (lf 1974497)) (node (lf 7969714099905612644488) (lf 4362575901) (lf 8302034753247350751392) (lf 3375445)) (node (lf 2886000675) (lf 1728707) (lf 16040960235) (lf 12482723847))) (node (node (node (lf 10000343173) (lf 139649520484396) (lf 10000343173) (lf 10000343173)) (lf 103915460059301) (lf 5704933395) (lf 137454121795762)) (node (node (lf 14161207443) (lf 16912449615) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 68725987057755) (lf 3244301)) (node (lf 85837127663781805736230924) (lf 1135012671898730652) (lf 55531981545509) (lf 3514795)) (node (lf 6778331173) (lf 1630279) (lf 68726792429645) (lf 16107233392))) (node (node (node (lf 84122371432581) (lf 12482895930) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 12544200349672429617172) (lf 8523833403)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 100617260679318) (lf 139103053717661) (lf 3244331)) (node (lf 4228112407) (lf 106115691372703) (lf 108202919607636519910162470) (lf 3441009)) (node (lf 56628540153895) (lf 972891882010476680) (lf 9298226494919463764140) (lf 123155503644696))) (node (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672361) (lf 972895731106496662) (lf 2089087)) (node (lf 118209782145171) (lf 7010609527555859234970) (lf 9371954918371161129118) (lf 3277119)) (node (lf 53328528744465) (lf 4362575921) (lf 15638257893) (lf 3539325)) (node (lf 8486322024707295297670) (lf 1679437) (lf 62129856946225) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 100067101294636) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 1958095) (lf 1007699)) (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 132503030800529) (lf 15101272217) (lf 3162371)) (node (lf 972865490711117960) (lf 8389107757) (lf 6778806307) (lf 3490133)) (node (lf 11476983971) (lf 55531042021381) (lf 16040943787) (lf 1597575))) (node (node (node (lf 11074183301) (lf 13893025846) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 14698586323) (lf 7986798679)) (node (node (lf 1946329107) (lf 117661971955796) (lf 1946329107) (lf 1946329107)) (lf 499733) (lf 53332555767837) (lf 3244303)) (node (lf 121506840682651) (lf 69823350956087) (lf 13134568224772871192612) (lf 3457381)) (node (lf 95119098552483) (lf 8486466157489704943750) (lf 132507057873069) (lf 85772107743256))) (node (node (node (lf 11342520453) (lf 123157785346106) (lf 11342520453) (lf 11342520453)) (lf 11745452199) (lf 990910679573217428) (lf 17114816699)) (node (node (lf 954846693886673028) (lf 138553498501216) (lf 954846693886673028) (lf 954846693886673028)) (lf 450601) (lf 9298167940976811278492) (lf 3178801)) (node (lf 12819112095) (lf 140200551866551) (lf 131407143526599) (lf 3391859)) (node (lf 100616656707747) (lf 1044953874766004360) (lf 62129856897071) (lf 138548666662936))) (node (node (node (lf 1187975) (lf 138551351017536) (lf 1187975) (lf 1187975)) (lf 62126769446929) (lf 53332287348821) (lf 14093884496544365527102)) (node (lf 1253401) (lf 9224218816401005428890) (lf 53332690051153) (lf 3440961)) (node (lf 106113677910169) (lf 12953575601) (lf 1908967) (lf 3441023)) (node (lf 97318121824421) (lf 14027432133) (lf 62129454063665) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 12396716465226540220432) (lf 679987)) (node (node (lf 14027071633) (lf 15033172047) (lf 14027071633) (lf 14027071633)) (lf 450611) (lf 14967087323) (lf 3252619)) (node (lf 102815008792731) (lf 106115557187741) (lf 15772459235) (lf 3490135)) (node (lf 1351717) (lf 15369609413) (lf 68727060930667) (lf 14362001415))) (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (lf 8707709974640019669132) (lf 14698569875) (lf 1900760)) (node (node (lf 5704458261) (lf 131955623329876) (lf 5704458261) (lf 5704458261)) (lf 4228309031) (lf 68725718556701) (lf 3408153)) (node (lf 6936696433977169445004) (lf 69823216705583) (lf 1062977070778040516) (lf 3408231)) (node (lf 125905692598437) (lf 14564253833) (lf 132507057823917) (lf 102264782405656))) (node (node (node (lf 11342651529) (lf 138550948364346) (lf 11342651529) (lf 11342651529)) (lf 16040452263) (lf 1761367) (lf 2072701)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 532505) (lf 69825498701915) (lf 3424565)) (node (lf 14966579355) (lf 140200551833759) (lf 1071984270166769830) (lf 3187075)) (node (lf 127005875314855) (lf 1794253) (lf 140203773485287) (lf 102265050841116))) (node (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 1549287205854937112) (lf 1148555359906676926)) (node (lf 2214797333) (lf 35738222026797) (lf 53332555735073) (lf 3211591)) (node (lf 123705863938201) (lf 12953460897) (lf 132506789388457) (lf 10200743943)) (node (lf 128104984289447) (lf 15906480325) (lf 13577312605488242360368) (lf 11274838056)))) (node (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (lf 90673421238059478307651620) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 14967070875) (lf 3482023)) (node (lf 981886983952629915) (lf 139100906021021) (lf 15772442787) (lf 3375457)) (node (lf 6778298403) (lf 15369543813) (lf 62129722662989) (lf 15301640199))) (node (node (node (lf 1237127) (lf 139650191573046) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 12544200349672429731908) (lf 8389615707)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 105015642742935) (lf 123709890928797) (lf 3178785)) (node (lf 2214846487) (lf 106115691405487) (lf 1892455) (lf 3285391)) (node (lf 1026915284114751620) (lf 15637979273) (lf 130307497500845) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 12885549120) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688749) (lf 103367511405016791359471638) (lf 14020088513050138345532)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558541550665770) (lf 69825364418591) (lf 3359031)) (node (lf 1318945) (lf 1581121) (lf 57731273498665) (lf 3416479)) (node (lf 127005875364007) (lf 1794243) (lf 9372026984762365821102) (lf 116558702215196))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 15101272279) (lf 2089153)) (node (lf 119307280507029) (lf 8389107771) (lf 12986944728738332016672) (lf 3195211)) (node (lf 123705863905425) (lf 680003) (lf 1974505) (lf 11275395112)) (node (lf 1044928033423917192) (lf 8707854109071898083468) (lf 16175177961) (lf 116559507521576))))) (node (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 1712335) (lf 974931)) (node (node (lf 9731940489) (lf 16912449603) (lf 9731940489) (lf 9731940489)) (lf 132503030833297) (lf 14564368537) (lf 1974465)) (node (lf 972865490711134356) (lf 8389140541) (lf 1859683) (lf 3391829)) (node (lf 11208532131) (lf 1859779) (lf 15906726115) (lf 12483354682))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 130303739125925) (lf 6107619411) (lf 8523800679)) (node (node (lf 12013756563) (lf 16913129596) (lf 12013756563) (lf 12013756563)) (lf 499763) (lf 68725718605909) (lf 3293453)) (node (lf 88521223397525) (lf 1135012671898615964) (lf 13134568226422340206660) (lf 3375461)) (node (lf 3020201989) (lf 12027664488512300269574) (lf 68726792429613) (lf 16912449543))) (node (node (node (lf 92918464454789) (lf 13893058618) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 121510330785989) (lf 16980599019)) (node (node (lf 117108257235077) (lf 125359358771296) (lf 117108257235077) (lf 117108257235077)) (lf 104465886920854) (lf 139103053652125) (lf 3309867)) (node (lf 6375596055) (lf 140200686117047) (lf 108203214755541699262988326) (lf 3457393)) (node (lf 56628540203047) (lf 1044949476048404616) (lf 1957999) (lf 125354526933016))) (node (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 999917878962077846) (lf 14093884496544902529118)) (node (lf 118209782210711) (lf 9224227824150620029098) (lf 9371950412022486253726) (lf 3309887)) (node (lf 87045020344130017658339344) (lf 4362477601) (lf 128108608659625) (lf 3359103)) (node (lf 1384489) (lf 5436448837) (lf 62129856716849) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 102266124582956) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 1712209) (lf 1007667)) (node (node (lf 11879456905) (lf 14228774996) (lf 11879456905) (lf 11879456905)) (lf 8855301943827497320592) (lf 15101272217) (lf 3187075)) (node (lf 1269787) (lf 8389107741) (lf 7181492323) (lf 3359063)) (node (lf 12013854883) (lf 11953868503918561476612) (lf 9224444023324234498218) (lf 1695879))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 6936768500368374268044) (lf 14295916691) (lf 7986798647)) (node (node (lf 5704425491) (lf 123159530176596) (lf 5704425491) (lf 5704425491)) (lf 303125) (lf 68725987057741) (lf 3260687)) (node (lf 103914386186389) (lf 69823350956079) (lf 13134568226422339960868) (lf 3506533)) (node (lf 125905424130211) (lf 14564253893) (lf 139104127639781) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 12819226795) (lf 972894631594852500) (lf 16846250171)) (node (node (lf 954848892909928580) (lf 139653010145376) (lf 954848892909928580) (lf 954848892909928580)) (lf 450585) (lf 9298167940976408625308) (lf 3211569)) (node (lf 14966595743) (lf 140200551866543) (lf 1071984270166999238) (lf 3424627)) (node (lf 127004935774371) (lf 12175328519692063703106) (lf 69826572574767) (lf 139648178307096))) (node (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 91880723694654925561987088) (lf 48934106603545) (lf 14093884494345342271550)) (node (lf 18143619768341) (lf 9224227823600260169882) (lf 53332690018385) (lf 3522881)) (node (lf 123705863954585) (lf 12953575585) (lf 15638257833) (lf 3473791)) (node (lf 92919941079177) (lf 14832771277) (lf 13577312605488510992464) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 116559775957036) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 15101206733) (lf 13651140118577370775602)) (node (node (lf 14027202705) (lf 15034081376) (lf 14027202705) (lf 14027202705)) (lf 483379) (lf 14832853203) (lf 3326211)) (node (lf 102814874558611) (lf 139101174472891) (lf 15369789603) (lf 3539287)) (node (lf 2751766563) (lf 13758931077) (lf 68726792478821) (lf 14362402902))) (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 1946329093) (lf 138552693194836) (lf 1946329093) (lf 1946329093)) (lf 4228309015) (lf 123709890977949) (lf 3522841)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 1062977070778040484) (lf 3424615)) (node (lf 125905424130181) (lf 15637995657) (lf 139104396091565) (lf 105563317338136))) (node (node (node (lf 6198790635083801870468) (lf 139650460008506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 52232775721031) (lf 1711436586065690716)) (node (node (lf 100615582834835) (lf 139653278580836) (lf 100615582834835) (lf 100615582834835)) (lf 335897) (lf 69825498701911) (lf 3473717)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 1071983720075411622) (lf 3219847)) (node (lf 100617059360931) (lf 1925325) (lf 140203773452463) (lf 105563585773596))) (node (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 14564384981) (lf 2089213)) (node (lf 84628054144109948558278664) (lf 68723839311931) (lf 12986944728738600517712) (lf 3227975)) (node (lf 106113677893777) (lf 869299194305052832) (lf 1908965) (lf 10201653272)) (node (lf 128104447385737) (lf 15906611405) (lf 13577312604388730732592) (lf 13087604776)))) (node (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 90673421238059478307602444) (lf 1728595) (lf 1859795)) (node (node (lf 10403094675) (lf 15436734566) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 9224371956933029675162) (lf 3514795)) (node (lf 981886983952621714) (lf 106115557073053) (lf 1876069) (lf 3408225)) (node (lf 3020234789) (lf 125908377247941) (lf 62129722662957) (lf 15301927012))) (node (node (node (lf 1368199) (lf 105565599039546) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 12544200349672429731860) (lf 8389615675)) (node (node (lf 117108257235091) (lf 126458199326806) (lf 117108257235091) (lf 117108257235091)) (lf 855784546461073558) (lf 123709890863261) (lf 3211559)) (node (lf 4228128799) (lf 106115691405471) (lf 57731273482311) (lf 3342703)) (node (lf 1368103) (lf 14564335753) (lf 139104127393965) (lf 13892780056))) (node (node (node (lf 95117487743109) (lf 13893107776) (lf 95117487743109) (lf 95117487743109)) (lf 62125695688745) (lf 119311441649815) (lf 14020088513050138345532)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 105015911211163) (lf 123710025195735) (lf 3359035)) (node (lf 53328528793625) (lf 4362592317) (lf 62129454243881) (lf 3441021)) (node (lf 6715398561535624495238) (lf 1925315) (lf 9372026984762097385646) (lf 117658213859356))) (node (node (node (lf 5435957261) (lf 15302418532) (lf 5435957261) (lf 5435957261)) (lf 106114751766697) (lf 1777879) (lf 2072817)) (node (lf 88520954929289) (lf 68723570860077) (lf 12986944727638820388896) (lf 3244363)) (node (lf 123708011454617) (lf 811075) (lf 16175145129) (lf 11543830572)) (node (lf 1044931881915957384) (lf 663631) (lf 16175177905) (lf 117659019165736))))) (node (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (lf 10994736881380318601250) (lf 1695943) (lf 974899)) (node (node (lf 10805715085) (lf 16913031292) (lf 10805715085) (lf 10805715085)) (lf 106114751733905) (lf 14564368537) (lf 1843393)) (node (lf 972861642219094152) (lf 68723839311917) (lf 6913040483) (lf 3424597)) (node (lf 11476967587) (lf 1613893) (lf 15906726059) (lf 12885426183))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 97318390243469) (lf 5839151123) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 17046683727) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 417813) (lf 53332555767885) (lf 3162383)) (node (lf 88521223397517) (lf 1564735) (lf 13134568226422340206628) (lf 3391845)) (node (lf 6778363941) (lf 12027736546106338197510) (lf 59930162339885) (lf 16912539772))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 117112149942421) (lf 16980598971)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 855784546461073558) (lf 9298167940976811344076) (lf 3457325)) (node (lf 6375858207) (lf 105015911309487) (lf 108203214782563847118569510) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 1044953874094915720) (lf 62129856929895) (lf 126454038577176))) (node (node (node (lf 918820095555379332) (lf 126456722931776) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446953) (lf 999917328870719638) (lf 14093884496544902529086)) (node (lf 7895918115861830975622) (lf 9224227824150620029082) (lf 1843297) (lf 3350935)) (node (lf 88521357631641) (lf 11806208975238779502624) (lf 16175145191) (lf 3383707)) (node (lf 26940786663461) (lf 6241755205) (lf 62129722695761) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 105564659515436) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 62128917192781) (lf 811091)) (node (node (lf 14026940553) (lf 14362001487) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497287824) (lf 1777817) (lf 3195139)) (node (lf 32437539397651) (lf 68723570745373) (lf 6913024035) (lf 3408215)) (node (lf 15235080355) (lf 11953940561512599404548) (lf 1941613) (lf 14227767303))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486564) (lf 14698602707) (lf 7986667575)) (node (node (lf 1946361877) (lf 125358553464916) (lf 1946361877) (lf 1946361877)) (lf 1387141673934684180) (lf 68725987057693) (lf 3326223)) (node (lf 121506572230805) (lf 69823350956063) (lf 130307497681093) (lf 3539301)) (node (lf 125905692565667) (lf 13356277897) (lf 130307900350637) (lf 94568200896536))) (node (node (node (lf 10268844169) (lf 126456320278586) (lf 10268844169) (lf 10268844169)) (lf 16040452267) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 3691323417) (lf 1826911) (lf 3326257)) (node (lf 10671579287) (lf 140200551866527) (lf 1071984270166999206) (lf 3252619)) (node (lf 100617059377319) (lf 1695949) (lf 69826438324327) (lf 92369446043676))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 91882494649641645491159056) (lf 53332287348761) (lf 17114718399)) (node (lf 1677910037) (lf 1548349) (lf 53332689952801) (lf 3547567)) (node (lf 88521223381137) (lf 12953559217) (lf 15638257833) (lf 3506559)) (node (lf 128104447402149) (lf 15906513101) (lf 13577312605488510992432) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 123709085556881) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 15301640271) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417827) (lf 16846135515) (lf 3350935)) (node (lf 120409073885339) (lf 103916399599773) (lf 15772475619) (lf 3227993)) (node (lf 55528088969251) (lf 15369674949) (lf 68726792478765) (lf 15033171975))) (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (lf 3288719399) (lf 1744981) (lf 8523849851)) (node (node (lf 5704491029) (lf 139652204838996) (lf 5704491029) (lf 5704491029)) (lf 93696104730988573316399126) (lf 139103053766869) (lf 3293467)) (node (lf 8117414157133615939724) (lf 96111964126363120197550110) (lf 1044961022799544484) (lf 3457383)) (node (lf 125905692565637) (lf 15638143173) (lf 132507057627309) (lf 10201096216))) (node (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 103367511432038939215151174) (lf 1711436586065690684)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 4362412057) (lf 53332690001951) (lf 3506485)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 1908841) (lf 3375485)) (node (lf 127005338427555) (lf 1794255) (lf 9372026984762366017742) (lf 13087506460))) (node (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 14564384981) (lf 2089201)) (node (lf 88520954929301) (lf 4094124077) (lf 12986944728738600517664) (lf 3342663)) (node (lf 123708011454621) (lf 565315) (lf 15638241449) (lf 10470088732)) (node (lf 792726454291169416) (lf 14832738445) (lf 16175194349) (lf 11274936360)))) (node (node (node (node (lf 4630814725) (lf 131952938975276) (lf 4630814725) (lf 4630814725)) (lf 97318390292645) (lf 5839167571) (lf 1859763)) (node (node (lf 12013707411) (lf 16107044943) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 1810525) (lf 3547567)) (node (lf 1286173) (lf 139100905906333) (lf 57731139264581) (lf 3440993)) (node (lf 55528357437477) (lf 125908377182341) (lf 68727060930637) (lf 15435874311))) (node (node (node (lf 1630343) (lf 12482797626) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 12544182333624451366932) (lf 8523833451)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 104465887019174) (lf 139103053717709) (lf 3227943)) (node (lf 6375612447) (lf 140200686117051) (lf 108203214782563847118798918) (lf 3375473)) (node (lf 56627600613411) (lf 15638077577) (lf 9298240007368016167116) (lf 116558433779736))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 999917878962176198) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (lf 102816351084699) (lf 140202699612375) (lf 3522875)) (node (lf 53328528777241) (lf 4362592305) (lf 62129454227497) (lf 3473789)) (node (lf 8486285992611741450374) (lf 1925339) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 3288604689) (lf 15435874371) (lf 3288604689) (lf 3288604689)) (lf 97318390276241) (lf 14564384921) (lf 2072801)) (node (lf 119307280507017) (lf 68723570860061) (lf 15101305041) (lf 3342667)) (node (lf 8265006124671624773776) (lf 1614019) (lf 16175145129) (lf 12214255623)) (node (lf 1044931881915941000) (lf 647239) (lf 8892402629997261095088) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19341724a5d841a0642072c0e50581296e00380cc87ef0fd41fb823093db27b432c4a5981ba119215ec78500f20a6c01d803d05791e16422878494af014c0854a558536294e326820f05c929460d188d0949f0c3417d87d28d770464173416580d2059435387530d7529360d9853886b301bc0368358949718dc32c4a4987521192356c0cf0209186e34686f085d31ab403442e385d2186c171497f8346206a24bc499092e04cc031897e892f125c24c82e6948f212c42a84d51091291602f813287430dfc1d040d38176034c0824a4381ae1182520c41f087928fe20584070aa5261616082bf01b226120bec17102fa132251ec02b019928ee19385c50ccd28e63108460946f0d0c1a08078946b069c0ce8800946700f401f8552920f1fd448387ce92a30a1c4a84a3181b20b02517c35106a601e2516c0dd021128ae026809694530a6c18982e692af1684385c70b12ae197a22dc41f08b5289e2d285a111a117560e885d50a9d1336288854c899313341e984c89373012c4dc47858f0a01e2512c4cf08c1288e0d5820b045928861058190943f01440fe4a1d852a0bec1574a1b8c6e19a250cc05f02de04e2345c7530d16000250bc05303f9251e247858100a60f2a388c9470e2128562318465085e138a509c8db0c5a20ea508c8c30c5e20ea507c2cd107528363518756941718f4504c4af0cb11bfe182886c879b1bfc1e64a078c6615ec3444a059012280e168886c94030b4c436414b85860b04128814a93ff27cc4d486588e77193439d49fd85f625924fdc60d0c2219744fcc72b0a4d27de247858100a60f1a4fac50d0a1e23ba4f9c4a9087927c6305843c93df19744f6c9a9087925be32b891d0be923a6141827500f109b613688e900d11cae4b7872a93d7166432b46b585a61f3234fc69f0d691aa6354806893d30b543e649e78a0e14fa47ac8f5055d279606e810693c7074c15f49e1819e277e19382c093bb19fc46649db874615424ecc0e305851bf637e83cc93af037423149d585aa2022369c0a10da5274e240863293a3037416049cf864e0afa4e6c0b3087d03f607e81f69397072c15f49c980ca08d24e3c24b03160852369c14f02391a6e1cd85368d331b4c36a86990d361d74395865d0c12149a480c16d1201271606e82c29387189c31b84d5095219a44c586589383149c3048656937b188c176842b137926fe17282e30c9e26f60a781188e1b1d9c386473b85360ce417346e3813a126408c46ad8d5a1cec37149bb8aee26e60da81fa89bb1374217845e936f06d429b46f981b201e22c4c5890c4509ee13d80788d1b1a3437c83cc936b172426a866a936709ac20885f4936315bc1d549af8c6e195a47dc29505f60abc47d86568cdb107c22c466b8cda180433549ad82e205cc43149ab84a609240fe49a98eba1c1e3a8870682ff05240bf499b84fa266a4d3c9a100f22696089834905cd268610489a0934717242f646fb8df60f324d0c34705c9267e1a6834f00f1267636c82ae933706ac0fb499984160baa4afc33b12bd265e26a8668932b09cc03c499386960b024b1c96310c5264624280c30205263e1a18374931b1a043e5498b8eca1d5a4c4c1fd030a07fa497c4a909f91cc64978730930f0ce41604985839e01e24c1c46908fa10fc20f87c093030c04182882092ff0a8c150801492fb1a04403497b850207fa4bcc353058125de4a983c707920e4c20d49758752118a4b9c6370b4a195a4b2c63d0cb114064b2894882ff14040bf4971890618ca363c21d0d8e195a4b7c7470ebd25b61cb853692d7072c14e82c292d3123c4b3c5810c6525961e483c70722106a4b1c67f10d5258600a83f986fe0e041e34067845a08bc1fc806692bf0cf403c495d839e256e1a082c492b3072c14e82bc92af1c8c3b04955848e052e0a5807892a7101420383c88d731a7c35c46c78ebe1d1c363495184f201e24a7c7410e4f1d6c393494d867e0b9a4a5c42b089525261e483c707d60e824a3c6990e3d251624786329287107c21f4941891e24ea490c4690c651c164908704927f24fc13e828110d124fe4078289103d24f62c081fa927715d43194939890a02f408346c18eaa1b02438c871002924de3c8888d00f1029e21680a68e531d44394484190821e1400a49358fe21a144024933851207f2358c6f10ea61ac2498c7650e35054e0a98118925f1d9c39f492d8b96171c495c069079a1aa43aa86fa92530afc161815501cd249e1c3844c8e431c8c3904925890e18ca491c4f70eb31d64490c75b0e39247e2148462923b23dc3a0491b8eca1cfa39ac7510e6924662bb8534922f155c31949158e4a1d963b3876492271cd43a8876a9223191c311490f89aa13da486c45912171dac484c7510e21241e25e84b507c11b6634f86d88e93185432c87490ece1d5a482c0bd085a112a481c4b30cb124060bd807891ff1d2430a48fd80be08d2357c6f70d2f01a434b86ae91f723b43ae469d8d3a1c2a47cc2350462061c10a48f78eb61d6236dc7250d471d9c39846938ece1b6a087c1230242016c08786a30d230004349869091eb1b54479c7470e551bb634f86ec91e31d6c38248ef80020f34348874f0df923b634c86d291d718f432b48e98d4e1d4c36548e7862e0b7411848e58ad2074c0fe43dd87ba00520e2c1c50b961502471c3970891) (q (ReplayFast.packedGroup 6 0xbec41e4a6185a22b2a350c24b0d41261e1508a608d530a8c08a82e68d43062c109427b851609ea0a0c29b130d016e09081230282016c35086a8939f06f44e74b13874a1bd437e4b118a8214fc0e086af8d5e0e9237cca37057e0b040ed86f8961f0a7414f837e961b0e5c29b8b0b8c3a1132584c6370b921894583c665160b246c2f64b038346149a580c6370aae15d42b5884d109e166428386550eae1d743af86a30e522bb63558aed0a4d2bfe4d78afd923a17ba57dc8f30ebe195a57cc62709aa199257bc657123a17b2558c6270e1a1d9422b8ab10cc92a9e2d28aa683bb15442a6825303b92bd62d0826312dd2bce20f846d095219543ae8707016610f2578c819063a1f7a4a1c46d128523f623884a911fa1952577c46d1481058e238841102c624ba496c5f50bde1044207892c81db12a420f862709aa27cc22c80ed09ed2bb62e486250bde079c2a04aeb88e227ca47ec75d0e0e110a0a2c28311f904ee09d814509ed240e31e82ff12052ba628c81d90a9d2b9e198866695cb0dd407288e895c70ff420084f486f70dec1bb843a832f142c0cb4ae18b8e14fa1c2c51507092b7e1d2854495bb2294009800900221d422dac5b50b7a22840098009002200520cbc1970a4d2b6e25084f695b30ff420185f289f70e0c1c28622894f0ff420084fa887f103c25384f4827f10f41f3843e827b04f409f866895af100c200866495ab0dec1be8284866b190c26c83348667190c19985cd0ccd2b2e3fc8aca95a717142a74ad18c2a1daa567c59b0df92b3616987ac9597002400980110e312b261948a94958f18ac32185c912152b162448a8e9587001c0654ac18aea11f43194abf8b9218943324abd881a13ea55dc4fb0bca19aa55cc5910a12149a55bc421094210f219ac3350cd1158e1c985630a652ad648d85ee8c8b19142d686608c37186c1c64a8190ba2a0253cc00914f125fe0ce897e95671c343b2828510ce115c332850515630e8c2e2854c955f0cb419785f6955b141c2ad85269557104c34687009553190c1948996954f067c2934aa58136039a551c8f1153d2a864a785ee953f11c405884ab08792a7612881de9537190c4cb4a998a22158429a4a97875a14ca54ac64315192a4e2a6855104a6176a485c6651216115a4cbc627132d2a4623e8a8f8ad618ca546c6250b92199a545c5f70dea0e9a544c40d0be92a1e26984d912552a16211843c95071a0433a886c9503004c00880090e9929fe207892a94fb1d943334a7b87520f0a53cc01300221d1253bc6810cfe218a53ac14f014203a2539c31700be08b2538c6190895174e2e985170b19294e13f8273057926c614d81ab03960b0c15f80d9068e01e4026827f03ed269e19c831106ea23a406c8a6e92ef09f41ba494d8416297c00948fb8546294c00848898832025a24ec64f0939221e15182a107b5220e08b864f14512206089834905c521f614d834b10f3192c17248758c962532438c31104ea0a0c42c486f90021664402485992be01e408982e290230a8417547f58c42113a3ebc7cf03461f823dcc62105421e361bf844e837308c411685ab0b66004c00481b88f172174107800910ba082c10780110e990fe64bb83f8892f0c5c24b477d862e269a3bbc63d11f500563d180148ea71e643a947518f4e1d423a7c7750e9d1d363c4874c8eb71e44438474b8f2a1d2a3a3c7a10e8d1d163bb87448e6f1e7439b47238f521c8a38cc77b0e311c5e3be87168eab101c4d843e18f1a0f821c0c03f0701140612a85008757101c1d546e78f1a1b9a1d3c3ff074d0e961ff83a4874f0de41d343a586f20e921f0c78b07c1004e00983e0801300241f0401180220f8200ac88300291d4e43c80148ea3221c00a474f8f7200523a6c85900291d2e43a80148e8f220400a47458fae005239bc87d00291c8e44480148e331fd400a471790220052373c86f00290f6e1ed801487030e0400a4383870600521e8c3d100290dfe1bf8014870b0e1400a40018dce0002367c6e70d9d1ade38c86b68d4b1c6435246fb8e9e1c5a35fc74f0d7d1bd63a786f48ddf1d5437d468f8eaa1a3a350c7550d4101a63a980688dc31d4c37046c98dde1b2230ac7510c291a563ad86948e271c8c38946ab8e8e1d12353c7470e6d18563a686148d2b1d2c30a40698d4e01a22fbc6ab00d1000634a80008a0319bc2c185f70bb50fe61fc8500892f0f6c24b49a78536269a4c1c48f130527d61be89f492930fe44a44a6f85360b020e2c62d0389034e0b380d294530ce451449078ff2241a4d8c3811361268614d89a082ff024c0bf41c7806a071a068c03301a1104e1fe8412871f0ddc1c745d1880617421c6c37707190e9e01b83a6874b00dc1d24a678696299a02ac03900a9106e202841a81cf00ec07340e9807603a20f0c03d03c1077e01e81de8bb3102c2ec41dd807a07720f1c03d03c5138e20484e2886b0e0c21a45d78816175a2edc40b0bb5177620585dc89cb102427244e1881213821d5c38107551b8e09786e294db1724283854094d727c432c4a6987521532533c64b0ce50ba633385ef04ba19942f7814704d20ba419b4a658a462732347c68f0001266e02281f68ecf01344cd46df8dde1b7a36ec7670db92556048895494c7184429348ff84fe01e2142c76711fd09de142827700f1298610582e494bf) (ReplayFast.packedGroup 6 0x9ec472804116e22dbc5bc86b30f821f343da87cb09aa0584504c637095e0b5a359cb7902be02bc07a86b311ee28225bcc30d060621aa504c2d310da21ac2c4c6371411028e14f82bf04aa19bc16180a316ea16242ed49d9853e27625bbc29d05360dac1c08843036201b41464b758c3e145c15f866f0bb52dce28881b5035a0e042a84b718f560b4c3ea4b6f8f860b4c4314a798072074c2b68a3f1606154430b861f0a320b0c15f84fb02aa095402280788fb31f6453c4b39967213d25b6c6470c9e2b72126c24d04a206425b5c9f10ca92da62e4854096cf0a1c13c8a3700f22d9606c82c49273035449c4b6381ba11e448f49f993f225ca1c6c68b0de20e325b0c0d902112d0e0858149020d13f611c84fd09ee020c0a385f6904b05d40b4807881db03b441282cd16852d7e23b863296bb10a423b844a8b2f18e42cb865696b7156455a4b598b3226ba5abc72b135d2d4e23884a909ed24c6334893109ed2ad654685c915692d0e5a98b430fdd2d563b28af896a716044a287b296a31d945464b4d8aee18ca5a5c56d0c652d260b880c302092d0e07682cb10492cf62b086328e231c4427a44d189ae13444954b278b322d52523c5a10cbd27fe3048654924702a408548538aba172c2f948478b0225c2422c41f0f0712a44ff43e7883e02cc4f942d79246196210ac61f057d03b61f387b305aa1fbc2c082d7108a20f433d88550d0e212c1f387b31676214c3c1868510a2114c523821505aa1fbc593876911e21dbc389872101da25c44234b278c4e2cec429863714362be419385c50b920afc427861f0ada153a420c577036607e210acb3b10a6211441e867b10aa18dc343884b0d0a21443c183e70f660b5c16a87ef0396073c0e9884f0b922be43b4876f11e223dc389872101da211c10a8599109a15dc4b842159676214c31b86550cae127c1778a4f0616203413e8b27042a21042168b2b8906112a10ac1b100c608d4116858704292c9e05f80c710812c0e2b68552908719bc12a83548f070f9c3d9878310a21a145a947839092211441e867b10aa11f431985571676214c31b82b10f06210c5608b010ad621343f7884f0b32141c2e4862516061c9439487650e860ba2580c47d12cd21161f38b2a8923262c4d743e789221a1c341848d107a0f9c4284491891e18cc24888451679119606e89d708ca1884576c6710581211606e8685108a2142248c633092215ac42747598caa1d6427a4491909218cc59d8853169e2144248830515d9124642886330aae212c59d88531602182431b88550cf620f42ba8581109a1fbc2cc8b2709211c46388845696032144319884b0aae2cec4298aed0aea160442687ef0b32195c48e849094db0d8427b42d788d20b5c5a7885093cf1184161825102b20d5241fc5590c4a17244f346eb8ab229b216bc2d710962c0423483e787ce18ca30dc1a30a590f9e59d8853158a15d42c0884f109a1fbc2cc86ea85af177c59d885316020c141ad82d70f6611a441f884309ce1a2431985571686211c5a488490aea16042b5884d0fde213c2cc850709221d0439388f70a4a149c32b865f07ce007c31c863b0c352d2606e842908c22cbc33882c1053e0a744204b438aae2cec4298305095215d42c0856b109a1fbc42785990a0e197c5a4875c966f19c42304b01907a1a1442882d70f6611a43198aed907a15ac4278aed16862cda16bc4691676214c5a8885105ae0c1441e867b0d0e2154425863708de21245608633109a155c2c0856b0b321fbc4278b010a0e18942e484e916950b5e5a8885108d22cec42982d70b3224ec42642d788d218cc59d8853169a197c3ae87290aae0b5c425846f10922b042c0856b109a1fbc4278b558a0e2c0a16bc687107a160416b4b4d969a2d4e169883c969b19ec343884b08de13a45a6884896a311a45a7c57b0c652d362348b3b10a6215431b8ac10c6621342ab856b0af6160442788510fde189428385990b922d2e58189150cc91bae28382670aae1bac5a4c72916052d1e2e48afe8dd71d0c2f785c90cf22152248c2670a0e2c0c39287290e1a17d43158783107e210c375875d060a197c32b84eb092213c4279860b08b224b40a18366968b12a432f4b4385622cec429862b0aea21342cc85070b021fbc2ab8783108620f458187250e521d943a18b430cf621525a1c5c90c6e0ba2576cb3b10a6155c42288490c5616042ba87ef109a141c2cc86870cf6215452385c90c6e19943b4876d0e4e1a9c576484589022cec42988450d0e19ec4258a1510aa0ed42c081090fde05c458084af0fa52aee38689090e361dac55d4a1588ca118c50a862102b2039259dcb3b0d022cf659e883c967718cc3408b3b10792d0638284f6921b0afc1618327019e24343354b3f88fa0eaa59ec58105a21fba59dc48f16552ce6382843a865f17244da8af9065e18fc4954b318c7e2cc2567c41f08ad16462c88ace966f03744244b3588521122599c5c9151a19ac31f8a86966319044954b2f818a11340138106965b19043324a7f882229fa556c1a315592cae16987b2965316742f74b278e821c9c58147318e6214fa592c60b15f12c8e20f843d08ae2c86478870e85af0b5c3f743f187e214e258fcab515f12c760d781b707b92c6e288855096331884225465b8cb624742f84b178212041c0b780cc962b))) (q (ReplayFast.packedGroup 6 0x26d43b686a716761f142dc8538964b166431b8b24974318943754b7d81c21a0c3e186770d0a19f43e687b50f960d7c1b18b7d171f2c043e04b7d93862d5642387be81c303842c0825903fe012c0fc854316aa2e0c5be867714012df65be88de970719ec34288de96ab160412c81ff0c660ef40708671009607e42a18b8305a62e3c2c0863309122e744238b9b0cc62c045cf8b8510c22bce31b8af30b1e17fc1f385c516aa1c0a5cfc03d0d0a228416688370396073c5068014973b218c34288c89263189c31b84d50952265c498876901e623c45774b8f971e21aa5cdc85f17331a144594b838d0219f4169886881c3160407082590a8607e40ff8b830c660ee42ef8663170a211c025803d16e22e040e581cf03a601e45bf80df053e0b041938349160203b45c98b978c4e190c169829510be219c53b841f136a2e5c3b485370a0a1a525c2cb850c652e5e31382d3052a217c4328867083e141c5688a8c972b12243194b9385a62182070cb830ce2160412c81ff009607e42a180e1171f1a045bd4b8b912a22345c6889096f700f445282cd1072072c0e78751141b0a7c5bd40e18d0e211c2c0825903fe012c0fc8543141a03845808b8f0e960a7c5c54b8f971e0a7c3ad8b8d0ea5283642381bd039607345068b9197162e3e166882d171a20c25c5c2cd105d28364238ac1059a18dc4168831106a20cc25486250b92166459d8a0d0ca9038634385df108e012c01e858101c20e043ad875306fe0f445c6841b0e9611f41e040e18d0e211c5c38b8b0c6e06f4166882d106212a45c6882f08fa2b04070883303a2166441a8b258caa078e3128b2481c310c401e81e300f203844ba4b8d8c6e0f9c57987030bc62d525c5c2cd10552e1e3438847007a16040e781d316f6225444e888d170e0b045808327067222444e18b8985f603b25c3c5c90c6e038c4488af90ed218cc478848307ce22325bdca3716f52e0e2c0825903fe012c0fc803d0a862e0c4548a01059a20ec0e581cf146e1c8c03c829f12692e1624486889707160412c81ff009607e42a1867b16fb2df45c0c2d310b92df65b881cf007a2df403c4b7185a62dc25bec1cb16fa0a7c5bfc2d30e992df60e582d312f2037c3a64b7b926a01e25bbc2cd106d2dd6257815f05ad2dc653e8826964b17243ab86a316751ce626a85c916761ce439a87130ed62c9422c4b4f8d0229dc23788609227244c59dc5070ab2150259bcb3708da22b423788aa88db11c423688b8966f1efc3e1846b0f8129f616687b4933b1a1c342841a804f0f3c2028407004e0f0249ac0df05811bee3d888270d0e20c42388847105919c623489668c0f16042e3c05303fd150e2c084f180a207fa274c14f01cd12b60618473890a114222ac45506b611a434086870cf61a145608935100e1ffc404880110de18dc3198a910aae200c31285c908e6195427484f1160d128e31284738ebe1aac3ab87650ab217244d184ed0cc911960828023021111562348b4f08d218cc23487f116462b343038807158221bc40283051002037416984530ef21fcc3fb877b0ff2155c2b588030a0e1cbc404867908ca1ffc1d183b50212041c0ad80a908aa28d40d4899d037a150c2e385cb08e6197c3b1875f0ec21bb435c86ab0e4226cc2518461099e19c427c82c1081e179414e829f06ce0e0402d80c10f9d128e06e81090c4210c421482c102962c5c128800703bd11ce25184a9095a1bf437d84728a87150c39986a311ee1cfc32f84f10bd9267616182c50c422cda397c6370c4a17244d78aff0eae0d7c53e46079582200406e877b0ff219fc33e86750c662a4450a88051012200c1d183b50b9220fc08487350ed62b2459d829b05860b040a58327068e19ac0ef84cf001e001c5b8445588aa2d3c31985570aea200443789c10cae1cbc306899c88ab2a3c3ab87630eba1a8c3b286d90e520abc50e82910c0e183430880ed08aa202433b86330aae15d4400886f0a4d1156401877b0ff22c8c566845501ba0b0c1608327068e0d2450d81df00f2133c0078007009e2dc62308429162d115659187fd169e20142e48a8d139e199422a854894c71ca453182ae959b2dbc56687f096df0b4416a87b496472c0c3f882c90fd92c0e16882cb104d009e01383a094d71b5c476869d0eba29aa54bc5110aa2153c2808a96946710641e549bb853a0e024d5c7c305aa1ffa47fc06d00de15442a98b750d0a210a2fcc06d00d617e4051892901ce0a6c162836b10851ace2a885530bf22dd222ec03f058611741d9892903f607f4002800f04fe06ea2a5c1d30ada18cc2348a910d6623942a582bf058a187c148829d053615441c080ed07460ecc2478847158a07ec0fe89ab01ce064c0d885f900da0a34340867b137623fc3ee87ab0fbe1f6c3f487e70c4e135405984a9164523fe47f82f9015e0abc36b88ed0d3a1d7450588b5118212ac52040af816e02bc3df48ff8f86206446588c5119202bc2ce87768a9715b431988e503a609542a58551007e0ecc24781fb03fa24a42fc8b768a97074c2b6854b16ea29e42fc81fc91cb074c2b6854f1466187c24789288d6715b431981d3147e0014005800f053e0b0c15f81550d662c0c2a783b30a2207ec0fe81bb048e23fa359c1d3053e0afc16180d502aa033c0058a910ada18cc2348a3f0cde028c34186850cfa) (q (ReplayFast.packedGroup 6 0x22ac40a8af90b42124235bc59916ae244a088c2591262172431b8847032604443bb8a1d0b321b4447687650eba2be44fe84a9066f22bc56088aa8223064c39c82591262211c1588581174e03b414d82bf058206f40f681cf019e044419b894312a611a423e8b8a866f18943ed84a916a62c943ee8ac10fc104462e486250c6e057c257830d0cb21d5c3b187650db21ae45468665055e048411c814709a60a6408883370d6e1b92498c637108e16045d38193112a22b4059873912621ddc076829b057e06f40e789430fbe12cc1868659164a1d74462870715822bbc45c4943862620941ba49318b42166440c81b311891ce631b832706722a340768b7d0ee11c2612c86cb0d0e177c38a87090d9a231a38ac8470d9a22c2384c637032602cc23884a9171a1b3c076829b06720afc160818503a622f456080e3119e1d1c2cc81b1103a0c2c4f787058c262ed2367ca1d05f629aa365c6870cf6177c42388b7119a1b2c36688da8d9712a423880b303261b2c1f388c3158223542cc89130e562daa365c1930e121c1c479875d122623540d988230616291a2e7c2d30b9e2a0c435867b11c1173e1698847176202cc2ef8581174e064c365886b0c662c0453b8b4f17261354313841f0d9a219c59f85c90d9e07f44c481bd0b9e1d343828327136a1da43b788f10e261c844a1866d070e03c455e83c48e0b0a7c20f862709aa02cc16080cf0cda1c5438789090db223c43b58a9f15f21f5430686350c860abc07682ef0d511b862e4862716761ce439a80cf0ed60b0419389b48b9f064c0da81b110ca173c40746cf8c4e00940f6890d053a0a7c3a646cd8b0218cc0e981fd0766154c0518a788d97211c5d88581174e1a0434388a5175a1b2c46c81d303fa00940288a37057e0a7414f87508d9722940598581174e064c31285c90d96168c1938339146e03b40288295152a07f43b8876d037a1b6435382af16760bdc46981b310411b2e2e486250a76160414e829f053618cc580875101da2cfc460802f009606d40d88643078a13544698821081a15642ce8b068b4717243128193057e0b040de81850b461d440da81b111a620842e7cb3b0b3a1ccc3938aba8b47033c23880e30142230426a841f0cda1c3c48488f10ed62a7c57c87e70c6a190c51480ec80ff0b4c1de807f0b2b1654342868111b91656434867d10d50ef65c1886d0cee21a203fc84705a62e6c1388b9d08e209641de815d0c4a01fc1378ac1036a06b45c88baf12622d4c14f89e0877b16045d381d303fa28fc0128051077a21a451b82bf053a0a7c5d743bd8b02074c0fe884717362d2c1388b9d08e211f41de8af3172109c6341868710d109be432868511a1057646b815b8d0a219a03fc84705a62e6c5ce84a908e218dc05982b1032616040f286250e0a056c0ae807f04de100426985cf0e061c1c3ae86550cb216942ca85a3054a09c456a86ce8b9f189425484710c6e02cc1bd8aeb0886184c1c48aab176a0bec18582710d9a1b2c37786e10b9e199c11c8336976b29ac1574aab8ee21da436c88f7055e195418585950d9e09c2137c625095218dc12c8bb506f62adc221838904de1da43b788f70e42195457184f50b2a2aaa137c62515ae199411d85cf04de1b3e36783cc976b18dc38187070eca1d7438f86651436195432c84f50b8a0c9c2c782ef081a17fc1ba886896a711c426a83e716432c843364705908e0b4c5cd8b9d08e22c045c884d507ce1c145a94b9190c21a1445f4b7796022e4a37dc36516e219ec507868516ee1a1c34082d3059a1bec41c8967090611f45c84bb386ea095c412499d8b020f1c1e0805113392ec642f868111692ebe3a6868500292eb653b88ca97570b344164ba9859a20c25d3c039007a07f25d2c0ed16fb1b6450e4b5585a6217a551caa30e1d0d961b287cd16aa19d43e54b5586ca1f345aa86770f912d561b287cd0f7a1dd407082590b022d543e3867b0f6a0b2413287b10f5e074c0d881ab03fa1d3c028829f145e0afa5aac0e106ca1f3442387bf16aa19ec3da4b5583260d8c16482650f621ebc0d981b103561f143a7859912261ca43ae86570cbe18d431e84b301da1eac1a583170d510d961b28b549227166455d436586ca1ec44898ba50f952aee28385590a4d244e34085ea86cb244c1b287c49227038442387bf0b0218cc0d98b7d0f5e1f2c340867d0f6a09943e44365908e1efc0708581174e1f2c340867d0cfe18cc58087b50f921f0c23487c106be0d941328627083e135455d87af08b206c40d580cf0e9e0a7c16181bd03a61f1c2e4891313692e9e42387bf174b16043198b7d88d2122423e87c30f8212a42f187c90d0a1ed41af8363138517ae16487b4856b189c26a870d0eca19b415a89968bcb27cc15586588bc718dc26a85e281c303845be87c90ce22c043e08967090612243df87c30bd619ec34087cd0f9618dc26a84a90bc72e9457c85e50bc61d625d2c7690ede23dc39086550bd213d22f5c0e112ce12243e184830f7e160412c81ff07722c043e08b7d0ce207e40de87b506be0d8c1b285eb0f8e074c16487b0974718f442245eb8f921ed413287af0c562e8c33a87cb095217ac3e285990cbe1d5c3b086a30e422cec2f2892e8bd712a429b85390a0a163c32f87570ec21a8c390892f0bd617942a04ba38c561f245c287cd0b92) (ReplayFast.packedGroup 6 0x206413e8841039e250a153c2d310c61a0446582a70b9202e42ac829b17121242153c2d31739080e2c08b94817318942e485990ab21c242f783270e7e0afc35181bd167502261698864803f160400f8b950f85007e3de877509ce080c3e6801f0f8a02e43e482a7108e1efc16b86370c861f2c076829b16021f0459b80e10f8e074c2a586cd05860afc494831b12aa091c0aa809b014204cc044807885af1f243e282d70f8e074c42387bf09ce1ef43ba8581160218cc36687c1166e135420f832f0b8a153c47285530c3e117416182bf01be091c03c432f8c4e2434485861f13b50b5e42387bf09ce189428385c916021f0459b841f15f203843b482910d290ad62cc84a90bde247432a42a78f620b2453e82030f9a139c58087c10d021f2c42382b50f7e2cdc3818757083e1792152c5590b922c7a068c6950ed22be205cc0b90cfa1f2a05cc0b90d0a1ed205cc671108e1efc25482030f9a18dc18286590ec21c845c784a909aa29b44e1401f84061f342738ac10f82135405c82a50f62211c3df8b3701a2007c3e486850cfa0a043da87cb0f5e0c2c25482d6803f160415287b1065e080c3e680b9108e1efc0688ac10f82107c2738b370c66135415381d30f8e172457c87710ed21dbc3b686ed0db223c447b87210d56179400f87ca865f187c14e829f0e9e0e6c4db42a78c4e243415f85c9152e1f1a068c4e71582211c59b87bf0b0218cc31a86370c8619043e580ed0d0219f414d80d103a62a5c15f40d18f921ed414d87c1083e135431387b70eea1dcc3dd87c70756172448681eb03e209140e582a7064214e41c3839b0e9e034421d8b390e0610442078765065e0cb44da43218b7214bc146809507890a9e3de86230a6e14d41c9839b0b5a1d3c2198010854b02e456082c914fa0a2413e87c90f5e263410187cd0b420c2c4d782b50ead02e62c088ff04061f3456087c109aa189c28e84e70f6e1eec42387bf166e107c19086d10dd21c0c38d873f0eae17943e586810cfa1ed43e482c9087e1ec436687c70b92007c31a86430c7e1904076868d05361bc448681cf03961d3c068843d087602e41c740d1893e12ac3d5831b022a198432282eb0b72084a00fc5810cfa1f2410187cd0b921a043da82c90f622b043e084d5108e1efc2738b37087e107c31986270a3a1edc3b987bb00fe2be43b4876f0ed61c4c33680cf01a212ac25087ab054e260c1c38297003e0a9434a82af0a0a0c0429b81b30f5d0a9624f8291052a0a9416080ed064e191c18d83670cc213cc2c785f0852f0e3c378868d0a1a185414c82970d150a9e05c80ad054e27d434a40d1887a10ec09d80b9015a0e3c35880d08bcb18dc25485e48643139c5608847166e1efc2c088ff04061f343e084d50c4e1c343b282b50cda1ec406783210f96286c19382c112b20a7c3a7432195821f04340867d0f6a1f243668aa90f8e03b44da829b13bd0ad61648a7d0f82080c3e684e7108e1a043df8b370f9618dc15a42038b02211c3df86770f9219ec33a87b50f960c1416484a90f62080c394875d0cbe1c742d0859912621ebc3e2839b036625ca101c67b0f6a0b243d888470f7e19d43e584a9060a19dc3e484e70f6e1dcc03f8581064217e428e8ac10f822cdc20f88ff12e6064c0d981ad0f5e1d3c2d08099053e197c3b1875d0d921c1c10e821b087a10ec00d83e9040202dc1c787ab0de21a2c10180ed0c960d2c08a82ec92e71ef43ba858103f2150c0e581cf00f21d3c14f80df12f123fe02581b503fd17e6190867b0f6a0b243d888470f7e19d43e586770f92139c3e285990bf22c043668b370f8e1c2c55d43218cf61ed416487b1108e1efc33a87cb09520c1433b87c909ce160438e87570ec61d7436487070bf2248419045f9908e1efc20f8b8e864319ec3da82c90f6219d43e587c9108e1efc03f8581087a10ec05480b7055a0a9c1c387ab06421f1448987c703a623fc30f829d053e153c2ea8b010c661d3c2fc828d076606c40fd48ff83a61ef43ba82bf069628bc47f845d0c650c862c087c90f9624c43da83050f7a1dd44b981b3036a06b40f587af0e9e087414f805705860afc050834b12aa0c84099497395821f043ba85810a7214dc282861f0a220eac3e3862b050a18f4076834b057e07c41e2809512af0fbc20d49318b1e16842cc87af149a1f1238ec7bd0eea16044fe865f0cb203b42c785a10b3218d414d834b0f5e1f1415f82c114a606cc29c81cb01be0e6c27d43b3876607c42a8470b89520aa4156865f135227ca384c6370b322d6a37dc46b0952135431b875d0e3e1dac32a84f50bc22be2372c8b9115a2eb43ef841f01e11b2e31386ca8d9f156424846cb89aa03ba248c59915fd03ce05884b30e1610f2078c0b1096627b2077c41f01de03cc0788b2113e50b5e4e1836105ad0d96183897281df11bc25484f70e361c7438688f10cda03bc57742ab87e60e82070c41f01c1044641086751045038631584d50dc217240de890c80ff1bec423836501c2064c12c82d300fe173c088885f01660aac436867910c611c425486cf01da0a6c1a582bf03a6219c2488865158206cc5c9880f07ce0c2c4ab44918b32244c39687290d3a1d745b542ab8ca6177c2c086631709044612c807f0b9e0b4c42381930d0e1b2c31b87090b9224c408880b305561adc4578ac10366)))) (q (q (ReplayFast.packedGroup 6 0x74c3598a9708b9039e5c982d30f12139c23682d7075626d41e28769070e23c44e640df85a610fc2ca40a38536139c23682c1019e028433682e70e1e0c6c4788a9f0fa9022614d84e708da0ce434082c10f4e229446080cf029e13543368aa30fcd005e00f80a3002e2dc41668089160220ba044c2cd108e2eac020807f8d0220e2020c46f0d95005e03f801f0146005c4238b55008211c45c0858105a61e24073886b0b2a2c04319867d1726135420f80df01da0a6c078808901c2219c0e9832f057e17141a483470aa6117403c40f19726107c26a862705a61e2423880f105ae0eac2e48af9121a1da40e781eb03e223c44e683870a6e0c8429c40df908e2d540738b011726107c26a862705a616542388581052a037c43280f105ae17245638af90ed21db447886950d562734282853d070e17bc2c7853281e3074c2888ad3065d037e14a884716aa01040738b011726107c26a82d30b2a1e2442d878710ae02cc2388b810b0204fc407827304fe01e40cc8703139a0e2c07a80f1053e037c43381d30585066631382850a0a141c5588866827f0a5426a862705ee069c2ce82af054a2acc36840f585a6216c3c38857108e2d5423885810b2a2c043198b9309aa107c078886703a623942e2832e81e3107c31380b308e2172457c87690ed623c434a89cd027e2adc283829681cf211c0738b54808311c407880ed008203d20a4c70513d903d614d8581174e2e0416985950b9e07e42a181ff039e072c03c804b0e9a0d2449a40f181ce2c045c985810c662e9c5c0884705a621ac2ca867d0b9e1b340fc854303fe073c0e5807900960ee43a68b97053e037c4ef40e788e201063658b76802f028c00f807f0082039c00b86810d0a066407882fb01e903c634285810d02128407881f881eb1604340868503322e9c23884a90d96196407a875d0e0e02cc0a4844303260e1c0fc854303962e7c5c3874b07020f4423e899c8333160402581ff032603c40b1c2fb029311c414a81a481e3173c46e40178d0a1a041ad827d06d603c400b82fb05ee2082078c279050e11c42c0868109ce03c436580f5057e0b0401e81cb03e205240718891141905261c083d106fe106c1e240f5853a0a7c580874a81e31e9c4528b7b141a0afc14e8750802f11c442385810006012c00b88dd10420a540598b011182107c07882bf03a607ac1c783ab073614e41e285370b0a0fbc2e040f189aa187c07882af0da21d945588af90b922362078c61f0326069c34d88d2802f11c42c086cb002e2e4449f8ac1052a06940d3826e802f11c425486590ec21c8457187570eca1a8c365804b02c6005c31285c9066a0ccc14a80b3034a27b40c9860f03f606f42a480370d5d005e0258017095219643b0872102c611c4571875d0e0e0dec3ab8765052a02cc0d289ed0326181421181fb066a0ccc0e9879f103a17dc0cc869081cf1604340835b108e22d45cd82fb01ce0a7414f8b010c661d6c45580f104fa20542d089af0eae1d9457c85c50b92239445840f1908e0d6c5cd85810d0222d4342871511fe172436788ae81cf1a04423835b173622343c888b50d0a039c193836b146e1c542a180b9151a22bc3b481b311ee20542d089ae81cf1a04423888d0f2222d427382bf03a6073c45880b90b9222bc5608b371156052457c88250ed223dc4d785a1102a09f418e83748083160449080ed05360ce415f86850b021a041ad88470146007c03f804108fa2b0407280f101ce22d438a8b9b017222ba078c1cf050e07c44a982bc81cf039c14d8339057e073c01e80f5054e02e4450814f00f203c43f242a785360ce415f81cf03a600f444e814f00f203c43f140f585360ce415f81cf007a22640a780790fc203c62a1830d01e2064c30981a481cf0a6c19c82bf039e074c01e8681114a237446c80790b460a1c2a1404185360ce416080cf057e074c01e81bd0d0a1604340835b108e028c00f807f0756039c177836f06260c440a48041076623fc250404189521b2c32c8b91117a205c3ee8763016617242d0815f0d3e23f432d80f5070e103402083c4829322d445587db09aa2dd2073c29b06720b0405082bf0396073c0e9803d037a1a141ad8847003e01fc171873b042609f41ba814901ce0014250843d054e10cc49b44a18d0a1a0446e8b7b087f173c2a1443d8d962e4444888bd017201e445d84338366150a050c0a109d10e3e1c788b5116622bc05c88b0871f0e3c46e88c111a6038446c438f85f602cc1c743b391ba230446986e111b10e3e42288bf117602e445e42a7915622cc45786e11161069605984a91769028e1538847003e16040d28b9501450b5e1698866814716043cc8895118e0b4c2a58863029e1a0407688cb0c662e7442388ad08fa22e420f862708d2074c2c085df05ae231428886cd0a9e0ecc0518b7303f50b5e14a82fb016616644d787770eae1d74142870714c90a9e00f8ba90d0e2dc20d2c01f00fe160410188ad0f3221dc44a88930f2e0b4c05988630d02232c15388c515821a1459b88b91192107c16b86e5029e03b40d2881904fa21040d988ff039e072c2a18a0d0ea5069605989ed094a12c431285a1135e1ddc3ae81a50e0e0a5c4e6414f85360ce418982c1057e073c0e5894304fa0a1c03c8859029e1cec10942d7912a1e6418682a905f60c2c3ef873901da) (q (ReplayFast.packedGroup 6 0x1ec21e6c4bb0a050ec604784ac859f0c5c24185f90542082c30c82e504561114006835705d6054422382310b1e1e5c0c2861d108e001c38087910e7210742de87b9081a0fbc009858307620f1c2aa8557095a0f343aa832714ea2644167833f03310b3e0c98811059e154c46588dd1182236426a85c908d90b3e41d82cf0f99154e31b8845117e20bc45d88bd122618a414985070aa521164228ba90f85211631b89970ed21db439386ab108a268c55688d0908b0b2c41a48118ffe1ff440388051012200c26a8b08895b257c4ab877d097612b40cc47db90022014404870910050ec61d8854f0755111e2418955048e111a3dcc3cb078615ac1d54797862e120c2fc861d0542082c30c82e504560bac0a88357001a08b41268955088f01e4046809512e215ac1d583c3088b111c22281388f2306bc12a82328eab21f419c86888e730a84105831705ca0bac0a8822b001a001c38082770e7206e239dc2d50fe11cc631b899686af10a423b85f884ab16bc398422b841600340038701062e0a84032805f0026257c4cf851b0d9a19340a8877d06ae093412a822b0b191ce6105800d000e1c0418b82a10356288c53980650026146c366824d02a201e22dec00d000e1c0418b8647098619842d8c5bd0b62004a1dcc20b062e0a84006800f11020ee41a3818514e601e20dcc2310b6e06e2398c5bb002517e600680070e020a842fc80130a361934311471d860a1ada387c2470e1d1c5638a871d119e1574468471d8ab6157c46b4715900220142ac88028e1f21c41ab47058b3214b22fcc391098211220ebc1850316075c53985f88e0721b433c88628e030c5c08b864f110e2662378c26904ba1a2a376c33f10f11b9619d82e28dc3172455046698cd2090c33246cd8c9a2042365c20904591ace327811705cd161e2c38a5e8d6310c452146af8906238a328c8d5065620ca2bdc4fb07ba0f6c32841a18af625c20cac1a1032a1a4234fc2a10a3206ac51045f7862e0b9a299c5b70b562b7224ec1170939117630e85328827013408040e188d603821f2c37908b90e9e00689b080d312a431b86590eae1d9457c846b0e1a107c31384d508ae1d74383843b0ec21c844cb82430cda050c201803309ee13d404085f70dea0e9c1f280690e02172420942e995ae0ba227ecad91259129e25384fc8d1b0ff453f44d188021342345c401150d0fe64a983f888bb100422e46718016283232dc46b108919162ae8b26871b0ddc1c645f9862621622f8c2a11299052e078814a85ff0bfc50545eb84ba214a2f3c2a30f71119e13f8466804f009c4a945e5860a2c522b1c5110ac5051618e81448bc309c45ce45b58b6216d22e9c6490ba5173e3268b6c8b7300fc59f45ad807e1d521d5c03f0755168e18b8139026a018c08a8722844b22a40048224879b017c44440018842108c00083cc8b0b062c0ef43cd8dee0f341d28ae08acb026c0844553850a1c922a4cb4301d1150e05489268a7b083c17542cf859e2022297c397089905fe029810b079205fc08344f38e5619721fdc06d009a03a408442259152004c008872284470174002802f004a088c10f822505ce025c1fd812b023113a614384f089430ce414d82be88db2c1433544678362266a22ec4d509a62c4a221c579137110fe2b28b1a887b16741f3894f13450ee6078892885530a6c0e78347057d03be05082c080830ee421980eb159a0b5407788030ad61a0440389710ff6010454887fc81df0b540758acd0c4a0aa44008ac10aea18cc3fe868108d2120c26a880701de1fea154c5c90c4a0b540758acd05521a8c3b28b3b107e06f41d1897d0b92189431b82a715f22a3426787fd064e11f415f862108bd0aa628e82d501d62b342ef87250eae1a04403886f0552244a219c0eb002d0f9e0d3859d15750ee607583b3802e0dea154c2a9135d0e3e2cc88330b1e168454c81b310150dee16682d50fd90dbe40082cb10650cbe4c58a94864310c4071846682ab0b0c0aa82be857b2e043de419996e20662153c6370cc90a5e2ce81a711ea2aea13cc03b007a0b12137c30b034e0aba0f8c7dd063a205a0f5c6010cad069639885ec833317ac3d8413f889a112c1c3849f0a4a03d6395865e81e7002c001800d16fd03c601d803d0585039e0e78351057d037e2cc8afb122502260fc802503f9011613f8045036207fa03fc29d1395007e04d82c0802f007c00b807f0d0219d4500407f802e007c169807f0112028e50086871199022633c867b10c501fe2c0863300fe211c00f82d3002e11a423e8089140222dc46188e107ce1c1c38f875d0e061a8c20f84a901661ea445483bd13fa03b414d814f06720afc3f4854b037a0c340af80f311b62114497862b0c1217842f38540811311f4234801f05a601fc423867b0cee2d544358b9301660f9c25480a30e0e1d744fe80ed0c960a6c15f82c103a6028416b82e70c560bbc0778845099e0222051c2d3068a0d2c5aa80ed162a02cc5d140898c6a18f433980ed05360afc16081d3039e02842ec858b05d901fe00b801f16e219ec5074017802e18dc00f82d3059a01fc4238bb10112258c3438681119501fe00b8637003e01fc5b84089803e005c31b864301da2c04169860b0c6a18042c0829b01122e044358789172618cc26a859501460c9c1a4834700f2014406f809501ce) (ReplayFast.packedGroup 6 0x224423e8026855717ec450428f94c20936342885c832314540c8424796022242119c847111908ae164883283c30b2441a41cd859220e20dcc59d07ce15645504191835a24620c4cb01118105de02088e081f715ac5344091839a10d418b820b031221f4006822b02ee22040f083d50bae091c12680070e021e441e681b9001a082c18b80070e0208ac3c8818910fa22041e6817703c2093416783d50bae091c0c88327130e185c150800f032608cc14782ab07ea0fbc04680910272032c53780dd01f61ee20dcc2590ca60d5c16881b884ef1b8455d41b990ca219c43681b910d1093618b800d041608ac0bb8189110207840c88327054208b40c282be83c309dc2db823083230c5c115820b031222041e6887d02ee0f5421a800d000e1c043c885d7048e194c18b81e106ae06442c7823104b20b44432886710da1c2443441e1862e064c11681e105a2188a0c8c7150ca60d5c1688190848f0ce4123419190ce0dec434418982ee0f5421a8317001a001c380820b04561e44150818910e21bb45118231045a163c2db81930bae091c1938191106e1874419419185960642123c20b062e08ac0068871045a06145d941918e2a202440088030fda201431b86250a0e172455d87250d461d942a082b30ccd06260bb8435062e00340038701041608ac3c88b03048e06244aa8b2303560f3411981130a0106261058a23046208b43f885b703120642123cb0302ee10d43298317001a001c380820b04561e444c382e30c96044c1e687f10fda202419581e1046208b42db819306ad078612c82770fb506e62cc85bc82ef0c5c00680070e02082c11580130be2146c366864d022605dc118858d10e209dc12381e103720cfc2ee41b982ee082c18b800d000e1c0400986cd022606e422241e184160c5c00680070e02004c3668113045605dc118827710e20f3428d85f1086a1e440f087f082ef0c5c115820b001a001c38080130d9a044c1e685f1064e10d43c882a1049a176c22388010fe221c43768177045a202440181930bf1111e18b822b04160034003870100261b3408983cd0b5609342ed866f0f22188c223466f862e00340038701041608ac3c887150abe05dc4324623862e064c116887103462192223c5db049a163c18b800d000e1c042f88327086a082c11587910c46073422388668c47176c00680070e02004c18b822b04161b3408983cd0be20c9c21a879105421bb40bb833906de0b2c30ec835107617e6489863716a21c922edc24d001a001c38080130b560c5c115820b0d9a044c1e685f110d2201419c85d3859620da2d8c2d11009093600680070e02004c2d583170456082c3668113079a17c428d8791086a0b440f0c1cd03230d6c329820b0322064c1ab887d16450646193820b054208b40c8824d04b2078443e87da898b068c467444786f60cfe43e8b02851f08b40c88245051d07360dc8177039a2c8a124c6d511da23cc3ae89c0837314641678317001a001c380820b0542003c44081d9037209dc12441b9862e00340038701041607640e6822b037221f421a8653088d0ad60ec82be83af20dc165880482ef05dc006820b062e08ac438823103ae146419f837482ef0c5c00680070e02082c43881cd045606e43c882cf03ae0a84376843502ee05c4412833b04ae261c2f885c50c6a0f8c26289ab056a20241dcc0410f590ad611681930462163c16a87730f8a1f343df87b70abe12a415a86550eae1d743b2872915720ee437886030cc913162568804888f12842b58b84888b082c1158317046200340038701002617c42e9870e886b08ac105800d000e1c0418b8435088a08cc11881ab04ee1ce4440864710720b2c4034435862e00340038701041608ac22385b1086a288c1168807030a131425085cf859620e2262c00d000e1c0422385b1062e08ac21a8a23098916f62af86e11559154e2468502886b001c18b800d0e02082c11584470b620a844388435100e0f3408982e305d625542e7850187ea04da223c317001a082c1158233046206ac4388447098b201c21ac2d110d509262b5854f0aa209241d484350c46193432585da895b0b543e44447862e191c330831704160034115823110e2191c11981ab05420b94123828f012a02340c482cf000e1c043c8800f098a0e84009858d0cde1774311843508fa29ea222c5b10a6508ae00680070e020c5c032822b0be107360e6869e879b0034511827f13290ee6118822d0b1e064c29343b194a220121bdca030c6e2a3455a876904ce1c9c489886486af200440388051012200c38e87f0859f0c5c150820b090617e430c82eb0c3a0b943cb8185045600341ab8151088e08c419f82cf06da0dec4cf834b02de06621bdc00d054216f41058317090617e430c82e50e7218741158797030a0d5c1758151088e08c419f82cf06da1a240b983b903310cfe2b585010a9d0b3e167820b05420c5c24185f90c320b94006837b133e0cfc1a5804f03310dee00680070e020a842de8357090617e430c820b062e0b9439c82eb02a208ac3c888470f2e064c2238231088a0b3c1d8832709ca0f341bd87ff0ffa200440388051012200c398891512250dee241800d000e1c0415085bd06ae17e430c820b062e0b9439c82eb02a208ac42384470462111416783b109ca0f34344833912be0dec027846d8596))) (q (ReplayFast.packedGroup 6 0x1c3e060804302151c1602787048e13013c03c470582de042a381cafd0cad1c064a28acc8dff284c312862910691be650886290c4e20ba35fc6bf01661be437f848112cd1bfe05986f908fa02cc5a585548df3170c36a86ed891e2d2a373c0bb0e991b8616888028dab1f3431387c08d9b003c003804f162d1afe35f86cd0c4a2812366c80305a2219a35fca910d7e189c50246bf8ffa0b4443043d994320f62357cac10b87170c3128627117915563e686250f8d153e2aa85ad0a9d0c1e183830305e21f4a2a8c8c105f62122044c61f03a61544044866e8d3f0d2c14d82c6887f074c337843e8ce3073c03c466f853e26ea316c0090022004c3a5439d873e0e74311c3e10c3b0044009837e878b180c1e245ff8536264a2fec39908a117ee17887ee8bf3160440445f18bb61c0a2e1c5c311b502ce21980b28bb71a1c33d88cc8b8718ac46145bd8b7a277447045bd8cea19e446540b381d602cc33d8acc8b6f0b543fd40b3816627522d5c3870f7115ce2b985aa8b6b218431588668b67200c31587fc8ae718b42b945ab906a18bc45e45738c5620ba27cca3512fe1faa22ec49f09f102461cb845d0d5d009e01380908ad3009c4a84255804e0952299c02716cd14c601386708a57009c50a4501804e2092266c0270df109ee013827a88f7009c5724009804e0022008c027002111ce01388fa888f009c4744445804e294a1d3c027074d10d601388708027009c009440b804e269a204c027146d101e0138a2e880b009c4c2414b804e052a1fbc02712010f66013877c87af009c4af4079804e01e21e7c823061623821e6c1330272126408e43c583461664293438f80ca08b41fb802b02710dee4c0886b0616203a1b2c0ed0bca0bc4435433f96f21f9c18287d486431bfc47043078faa0be4076414f889200b422540b38c52053c0598321107102ce314814f060e189c4178477105a02cc23d883105aa1fb4312883508d21814300833e86430c840a7c30708d20b54313862506ca200c45e847708f622c446380b3029e0dec46c414f804e18943028601095227b4182830d05f6219c3f180ed053603c40a7437b8c4a0d9434082d686cb0c1c2448433004e0d94183846905aa189c30286010ffa1ffc40384770ff602cc25489ed05de0c1418682fb06161fc43e787ef0fd60a6c250833901e2076c4128ae486cb194c1b282d30b290d9634082d30082218a19fc4a915d627b438383050eba209c32a8685071e20da190c0eb0d020662183c62505aa0c1c2198802860f0c1c16a8320812b023c04a81fc864303ac5a588050d0a2b32183c0eb16960c1c3438acc860f2d2c16a80410ffd0b3e5a688ce857b0db416042ab8abe149a147c8bd16ba22c2140c6470cc1098614d82c2836b15b44924027804e005c0138581091e06d2123c72707cd08ce35f8aae842712045a64027804e1fe20cac59f032908062d0865680ef05c41ba40278426009c16a87bc804f123c01388a90cf608ca013c027048e2292013c077004e0804177830505f62174076817106720504250829b06ea035412c893b113202e444e81d90dce093606080490215080631985751132068c01386b70ad6227203bc02707ae0f641e787d9048e2294186820110ba1a1c33d8895099622a4257863714961d5c3b1875d0eca1b6439482d505961ef4415824d11222be42e4889d00ee22640d1826100d2157c38280a9111a0e1c2394261804e166432d888d090e18cc2ab89fb055d09362038409090229620cac1950df9091e340823385a22172109c2cb105501de2b08260804f228412688a107ae0f641e780270afa2982013c35b0426226401388a107ae0f6420283cf081617fc33e8677114a22a415e8a6105920a04415881300ee16940d38365113a1d7428387290a560e1c4a3421391420f5c1ec83cf0d0a217453088a10816101401385710d0a217433e88a50bfe0a0440983070cee22a43418895002e18cc243821280ef074c03b418781aa0b0a013c027030e2282109c481111a01a4448420183ca0f5c1ec83cf14c1061e0f283d707b20f3c1474027804e163c45083d70ff2061c2d985b50a6622643418677112a22a410082ef048e01a41194201850215f4342885d0cee22a43418895080e102418289af0eba1ca410982c91056074c0e5889d055608b40ff802104021b9a155c507080e10140c981ed0a560e1c1e24213850215f433b88a90d0a217418289af0eae1d943418895059e101c20481f9011206ac37383210425061e0c387f8836b014c4a94187830e22840da867d114906d634281b510b90986203840b099906d61ec83cf0ca6170c40983070afa17f43418895036a07fc13082c91056072c3738047002d098616786771152101c20482018642224403481a1111906d6203840503da14c41e241879026163c45083d9079e061c45285c30d0a21741838201035a06d437386830cee225445489af0eae1d94164882b13b2084e14f8891057e0c9c398420187b20f3c2e185730bfa07e20c3c67d1141009e450867d004d01de2b48a3e804f22841ec83cf114a009c2e183d900ee084c35081870d0a08042b8881310ba0c1c2c785fd0cee22a415587630d9209840fc87f884c309840ce821a859f0b2441542ab861626ba013c8a105561a140d0885d0b66229444686830cee2254454830500d2) (q (ReplayFast.packedGroup 6 0x85c1928173025a138c08582d10a7a1c640ec85028a7b1234021807903b6140e40186830c6620142ab81318b422d1a096c173065203b414d83270582036406a80dd057e12341af8663018204b40988503003f1a0c03f8b4d03a6005400f80b981721d1a281c27905a20a6c38c818b03aa0bb403c864d0c9e0e1653084e5082e140a13bc35b0709067e0cf859d04ed138e13c8405009a05ec08544bf8cc60d6c1d7401f864e194400f8736848309042a044b78ada074c0fc445d8c1a0aba1d7c0d1070b005c56643678aea14e429a839b07090d565a688c4869317240dc40d1891e259c06842eb8b32157c32a872b0c350466172811905d50d1e353854682a3064c55d40ad815a2a12018c049006104660a88118863f0a8c08a853d00210c6e34685f2860f252401783c681a30344591430381821b9a145c2090b09034624780d1051607942fc863285170344502428181521ab2130c27b051603640a58b60847b15f44bd4205805a2522068c48f12ce0342081c57d0205068614f875283070e5c2bc83c6820709ec0fe40e1807600f4038807304f209841aa40d18aaa204424786330ad6060c24780d10206218426a86330aae19f432985950fe2219c2ba88650346141c070883d0c860a5455f87710ed21b64393869515760f9c294841d0b1e203c1c3844d063e02a418382ae81c3219c28387f103460a6c32383470e4a2aec1f385290b1e203c1c3831913421ce433085dd069212dc25f8a810f160bac2c686e31615034624786330306217c070883d0c860a542b5848f0ca6165431988670b9215d443285070342218420f80d08343141c06e852b074620fc39987350d2a1dac20e8a25157d03860c1848f0c6615ac14d885f0ca616543198867075e2184070857510c9060e3f7818303421a220c1c7ef124a15ac3f7867d05a2201424781030ffa1de43f989250aae0ac440185750b922004283828101da17ec3218329052a2a6c3b887690eda1b7c39386950d4e0b6c1f38427167608f40c181c70d7a1b04347820503522ae2140c803124a19f424781030aea200428387fd09aa20142ab829b0c8e0c6c1a387cf0dd21c6c392873f02c20c0c1f387eb0632268439c832706920d9c38082811346149420685aa8503163c2f4845d05010d1e2e486a30eca2cec4e789b486370a6c078864701860c6c4d287050e720d1c03c431f81860c7a081c0dd0852040c59780bd09c61f6a3f7c7ef1023123c50347f9801e296a3f7c48f0c660b442b5867d100a1fec31988030fde1ff420f85751002141c0708291053603b43218ad115911fbe401867d100a18cc1d7852b01da0e8c56485750eda2004353883e8a570374295414382861162384c1130e111f6e06e84290fa6279c16044e38c8e0a6c06e842904c203c427d818f1221130e283855b154d0ebe14d80dd01e21d5413082c1001e001c0ea834900f21c0458b408b81ba041c082808b02950c7e261831f14e21982081c0dd0205053632780088207247c21484610896113424983af09c6053408147d989a62b6a3e9c6210cde275a3dec1ab03ee09cc13f80788f6f237c1f388228f2f0c0c3ee4791839e07da3c6c0c101761d4a3c1c04701821dcc080816700f11df61c1878c8ee701340b781008c5f059c317467184f219c416247558536098454e82c08e730a6c17282bf0e3b092c2c2470982ce04ca380c0390e111bfe0058115148a01e236ac3cd02a204ca366c4ab016e2902357c4d5159d116e1ff8a8a806700cc01b845b0f2518ae031875a8887030c22145c3860a201a2b9c7fd00d21fea2aac7ff05a2218a27cc0bb01821d2a221c0bb01821d6a21fc1d3088610fa1e2c1d30a650af60e9853303f905fe0bc816b00f105762cc855f15f6149a059c17f06b602cc33d8681078a15542e186ff0d5e15cc15e8b830c4a057215ec4810d0e19ec06e852b007e16cc07686850c662c041da8109020e05e40b5837106da0af41b980a900f20b14337824b005200ac11684f88ae7238431288d8878b02cc0bf867b078a2a442b943c5878a05fa27cc4f90eee289c2cc881a878b2a441e24601859620222d9c0dd02810f161ad83c51706189c5c843c58cf61b34340862b0b6618043198b4b0aae1b5431388d510120f1437cc59915f51b5646187fd11760f142cc8b568d9b19ec340862b01661b5437c82fb061603b4250829b007a13340bc840b079e189c40b462b91c2189c46045b3816619ec5608b3d0ae7123c36a417f82fe16cc3158b010ae51afe0c985250c0e0e1c12c8a89128d18ae0bf85b30c5615b44e981988c5715b405989450c5518be0b780788c571ec431787c08b6705fc591449d8cee19e44644497892e127222ac4b907390f66325831707b105fe35f8455160219e42d980b30c56123c0bf45b581e2101c202417f8b6619dc059862b0b022d341d5892500a627dc1e48949005a0e540bf8705083516ce376801688ab1afc33c86bf0cc602cc30087010b6611543da87f110ce037433a85ff10d60d9456088650346037c1de44558e3a19d42d98acd01ba17fc1b285b50902181430086cd0c4218cc4eb83b505a2115408388070ff602a43c146cd8b6a037424089c501e20b041a884070d9a077a2dac0dd090210a45b18b2f08c219bc57645b38b660b442da462b8f8218ac3e347018ad61c0238ec2d10ffd) (ReplayFast.packedGroup 6 0x157c23d84b11572065c10e850315ea00642e682d900fa081c36186c50d221a94055805886070d941bd802706060c5c0138139026a018c08a874c873f014c2b781fa8043165c1cf80210df910be059842f08be137426f80d089e702cc14a8643050910c621880d708c50c3e257830e8987130c2d284f28a931cc4186876911ee16222a3c48712cd151618685888a5b0e641c8861c843b169c10e83e90a59150624089c50c42275a0e0c5cb0382151a1abc67f0cea18cc2bb83570fe114f63218ae686af0d5c5b7452981ba17fa293c5bb0b5e2a02281c83d0c7a194c1b281a305aa1ed406f84fb90ce123c54743618cea0d820a7c71f029d09c613888690cee0d82278c72b098509ee0af827a89cb178403483bc89c709a412e892a861f1684187865e897f009c3d744b18abe1c0a239c02700ca017c03183d70efa179c3598472894b0f5c2c3449b841e10d41184491862e140410486e48917006c35a447b8c6e16644f5824914c61d7222dc67508b511762cc80df0492117222dc67f01a1115623b8b34887b19943358239166108ce0e582328843006c340880e88331524083441781aa041220ac17b02fe0342209c44d08aa112a1fbc599115d0f860d380de87b727fc29343d18caa182415543c3881a17b21d7c34b057d093e2c5824f0bb10c7e1f08011063d054e24d8152873f12c42d4865e804318ec010438595ae18dc4514379804e1d1a090c00b00061d3a086c10d0241053e237890e811f009c0764025890615d40124055829e11241c88622804b0e5c1e383c1011e0154012802316190d8e252842113d9080e0d38202839b0a6c0e682c086c302cc1d741cd81420732182c30508950d7e0638138860b11240a780bf06fd006e169801a840716944fc412d818a17f207bc39f018a1142017c02f06fd006e00d80f70166198c1ad812f01a103de00d8203003604b4059866306b6034433f80f6825b04b400d82038166198c1ad820301a104b609682d1100104b600d812d05a2200c059866306b62b14068412d803602cc331835b01a21a0c29d830501661c5409685b086bb12341abc0b301a1006e16887ad12ce02cc00d84830f7d0cb605f80c70e9d0cae26084b903310ca62ad85070a521cac32c4037806e00d42a24325918203743e5431f8012004c27d42b58e020f0a000c41f0001088e1e98222829b098c0a6428b88d61b32122c46b048900063028000844701b4111427b861a282213cc27908f509ae18b86fe84cf009c2d142658ab210f212fc0030f05091631386ae846700343de422b806e116a0ccc317033102462ba809083c305e42094181809a07da096c5c90922099c2ac85c90b3218dc4d786b7003e2bdc3ab826b04be0ff435187650dd6199c01a8181065604b20e6c29b057e1ce4171864d05161a820e3c64f0d51067e56b891b15b1066618f864d002105362ae819e825f122449d412d8466071a03dc57f04f601ec0e781f880f715fc13d84f100f1006e16984bf00f6006c097848d169604b200dc07b097e1a0c02d801b03c1016e16488368037006c03d812d029a12fc2468b4d097e08ac02d867f0399053603d812f86b60662070c04d021502e61328b2880f704b413b84bf00f612345a5407b825a09dc25f84370cc60d6c0708b01075601ec246858100a627dc18389490c0e07ec0168245017104b625f8ac50dc212fc13b848d0cfe03dc00d893b05a22004341805b100903de16888068173122c1fb810502160364380407b891a2d3202dc5590b3218dc39783631569015e1bc837d0a7d00862528658803712fc195801b004219fc41c402180360ca407683270536008425f848d05820afc33f80dd01aa0b44403807f09c6074c3a883ab005a27da010c4bf0cfe1f2a00dc35d06be0cac25f835b003606645918683091a20dc5a68633106615b441a801f8b921b3a00dc277065203b414d832704f2194c1af84bf0cc60d6c246801b05820afc0c980d5030a007c015802509c6042c1fb817300ae076c19281b705a21a0c1ab401f891a0f741e883db14c21a0c5a681d3002a02e439b401b864e09e41ae835f065212fc33180ed091a0a6c16082bf01ba035406c801b003e138c02b810b05a2016c08f80210e3207640ea873900f21934327808f120e13942a94021823e0a6c160848d09c609e415f80d500ae042c06c80210a7a04e43f58a55120d016e19389bf04961c0202bc3f702e6092c4df401f865203b414d83270582036406a82bf091a09e41af8663086e0b4402b80cd003e0a6c16080f701b2035406e82bf04f21c6415a818b03aa1ce417180790c9a193c097838480af03e407b848d0ca60304014802d137e092c03c80570d062d3401886a104fe08d451584170b7d015e12585850ad628ca018c3df0c9a1aea00dc32901da0a6c19382c101b2035406e82bf097e123413c863706ba0d841968503025a138c16887eb0ef21fdc3fe8317083e1f3c25980b70cb21d8c3ae86b90e0e048c2208057070e006c1f4805b00f601e40ea80310e3104b6193832901da0a6c16080d901aa037425f848d04f218dc329835d06c210dc1ad80a901f204b419280cd005a0b440a684450c0d05363e784b30cb21d8c3dc86b9082a10640908079021a0824176864d0299140e19480ed05360c9c16080d901aa0afc25f848d04f2194c1ae835f06b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3a6801b001a000c00587230cea00ee03887a700e61e2417d80c90f2a1e0401e800d000600ec00580cf0c420b141a287a901e203cc3ad80690d0e1e62079c7890f0200ec01e82c5068a1ea4193807105f618f4006800300161a1c3a989970ed223dc32c849f165503c63c48781007600f416283450f520c9c03882fb052a18f401c800d0006002c05486870ea6265c07887710ed2048436c86df11ee287416d865705aa01040c982190ef624fc0fb40f1801a000c00580690a92110c3a240cf81e21e02039c00d00e604841ad80f280e71e9c03882f506b618f4039806b007a00e400680030016006c39182d10ef61bb433b80310f46033c3ce857703fa07ec0d9828c819f00f401c80df032624f2064c781007e00f40068003001603243a682d3019d03263c0803f007a0324067c5410ee903263c0803d001a000c01d800b058a0d1434286870f521e8c020875280e31e04039807100d600f400680030076002c3c2829b0d3e1ea4163833900361d32043c63d040100c601888c70d0e19e41af403185ae00c427380b3010e20d416482cb10ce200c029848f0a8e027433d88b111b205f446d810b0c6e02a4067865b160222f2055c05301ba04bc4ae817e810f123c04389671005021e48b8086813327ec12482ae810f02cc273809d11b20b444338031093e056c46b879f0c6619ec2ba88db119e131431b82eb0b3219541c387630eba1b6439482ab032e184404387e309920c3421b82af015202d4055844d071a10ac1f184ca810f0b4443381e50562030c064407d86720a6c17240678ec21cb41e8403185ae01f4458803100ce219a018c07d116200c4243844b083a1884147819509ce02cc33d809d11b62364108808701321d5c2c482b10fc5026626a870d0eca11644f08730810f00c403e88b1090e2494228890516ba0eec20c407d80fa072446c407d80fa065401887a1095208441518835031e200c24782b10fc602dc04380990532108c5da81930e1613142c7836685631e840b8870502160414204804901aa03643a38079053a067212bc4a102820ce414d840b06221c7406a8171137d063e1518835006201f4108818f04ad0a8e018807d042212a40ca82930596200c15187e3016e2ed40c982b1103a09f430342b18952056c46b8195052600c403e821105461f8c05b8bb514d60b2c40185a104de1c2c467841f042622f2151c03100fa084416588030322095e45e8069054508463d082ef061a0bec18587e3109e20740b88a19026a0f5c089844706e907862548964839302cc273809c80fb219c168807c832b00c423481950f8e0724458846b117a078443382d10592200c41a805313c907860e488b108d606543e384690062139c45e8b010c6619ec40182cb106a037429581d5876a041a0e4c1950f8e11a401887a108a204b45ae844b120a18841c185470c66200c1dd82d102161064433817f06da06760ea82be832b00c4238846f051d06460b8805308fe042a0c7c7a101ba07844b5895d02fe14c408080470e8d04be23f8a2c824b0494248403180620b5c24780c90b02014c58083ab078e00b45a68948819322c405984e7013a236406784a90152200c064884f052a18f44fe865b0ec622f436c812e8193200c05984e7013a236406788b1095202a40ad88d7031e032440e85a1033a197c3b186d9055e183414982d10cb620d443385b31179063e40188b10166139c04e88d9019e063c3fc8190831f01a446d82d1031d064640188bd059620d406e8754831f19ec433412f825e0aba043c4a902b6235c44d887f0f3e021c32d89ed117a184c5da812f95821312043c087095218343058639176a065438540cf85f60c2c186884f103a1f8c064c0bb01820de2043c63b06c500c616b8031109e02a427380b301861f8c04e88d905fe1d8c36c8847143a021c2628802813b1a0409740878aea25c2033c2d10a8e200a018c2d7018a02f43a382a10186019c05484e70f4200c441a808710060b444338339090e1284160871d031e26f430c864f0c9a14b42244087854202cc0e583af09420342018c7470fc620740ad88d70f420ac416482930596219c401867b090e021c018831511b20c3c3b186d904de0b3a018c2a1103a1f8c184815b11ae1e8401882870d02236418787630db209bc15788cf032614542bb81910a6e12941f985c080630a841ba817f02d6072410880310bae095a043c48706760f5c0bf8b0107f5019e059845b0fc611ec04e87470192082c25888d9061a121c1d3883505920a4c165886710060c4433d827d0356288c46d8067010e02142c4876712ee04243ab81bd064e033c34982b6874f082c15083a710060b44433831102820ce44df44b18166081a23dc0c505af1f1c0ad88d705ae0104151c67b11b5027605e87c705ae02f43e3809d05460c4443a88db02b6010446b445b818e02fc1bc415b88b6056a195c32b0269117e189833900ed08c628084910412049c118445b803619dc46d410d821a0bb2100c2fd0401053e383814e86bf236c00d886683030a740e581810b690b6606a829f0ee616d210ec06306bd086e18b8491026d081e340845a825f19d4068407d900616044a2801710050166247805316850066436886b0c6e09c40f280b30f0e215c0ce82630616168432b86c7159a1d8c3ae80d10d921ca410d812f10ca) (q (ReplayFast.packedGroup 6 0x68403a88310592218c4d68af106ea0b7433d835901a21e340b3825100b201e20b3c419013e1f7c24b81a100ea20c416489ad042e218c578837505ba212c17d85f1108223141598073142d034620c809f0fbe125c0d0807510620b244d6821710c62bc41ba82dd10960bec2f881ab01a207e4420807305662312068c4970356106404f87df034201d441882c9135a085c4318af106ea0b7442582fb064e111c0c5822f0b1e0cea03ac1a1013e1f7c24b80b300ea059c068807f0ea606c430340d1813e1f7c24b80b30302034403a816706a20de402682330ea6097c15d84668303027c3ef8497016601d40b381a1042e2bc40b8845f06ea13241c6875303961d9a0b3c0d501761dcc16c80790ce20d0406840758342027c3ef84970166085c03a816701b2097c0c087530f1a0b640688af1131d060606c81ab12b206041a180d08343027c3ef8497016609fc13e82730432218c06882c910620de406c85b500fe097c0d0409f892e005c1aa80b303da03440f7847b013e1d4c0e58181053a055410c409f892e005c1aa81ef013e0364303821984fe09cc03c409f83da005c1aa80b301a207bc24b821904fe09cc03c85b5013e016210cc0b3002e07b406883550bfe212c14a84190c7a011c0f7867711920c3408f821903fe15dc462850713d609ec3ab88ad050a121c20e8b2e88f7125c059801703da03441aa81ef0cee232420c830d023e086414f85b504fe01340ff85570aee2314283827b0b3222b4243842d017a04fa0f7c0b3002e07b40688355092e06ac0d881b30ea6231414f80d50b6a0b0c13f81ef124a22b413d844683db0d5400b849704fa07b40bf80fd12ba06ac0d880d50ea507b61aa8017092e11ec0d581b10ea60a7c06a82c303da123c084447b892e09f4303801681fb05fc0e780fd12b90d564188017092e0b24431827d06aa06d4456833d118a178413dc419002e09ec2cc84cb06890d5624b88310592218c13e801706aa2314220c1b30c0d0d5616488630cf6106418688cd0567106431b82b284f70d54456854704f50d5620c830d08d2047c21b84b3016e2c0459b8447088211ec2cc8354888322e420f84970ec61d7436c870708820e1c4fb800d043220c4164829310c60abc13e84cb8326181a195c1150655132600280c100c61b52262c0d50bfd12de2bf85c6830f0a7c0c344a580d60afa070c17901c112760bc81d2892f111c13d8497093725044624497903209ec247849710c60b444b387fe892f123c1ad85f1034e106418586b708b701c4319433d891e077219dc5db0c6e26bc3ab8765151a0c5216ec7df06c605d419c8831067a0cec189802700be125c099826b05ba1d4c53981b108b5125e3ef8027067220c43c682cd0f8512461d383b50442044c10d447b861a12cc32f4473801a27da224c2fb11d50ace20c844713d61d5c3518765059217c454682b31741027e224809f0ea60a74418848f0c660b2c2c087fe88b70b2c3ff44498c3e02a420c80c5018200b445687df061a12cc22488c50aea14da224c2910832123c31985570b02111c3ff859903461a6415744478bc2127400d88cc886303cc218443f874614fa21ac38d06d910ae1b182e68847097c06c807885f30be415744198b7a006c5d64247848e1cca13dc7c305aa005c3ff41978242065c51d82be84170bec13d88508233003c1058027023109ee186830b0fca009c40f40ab89aa09ea001c0030155095e0018256824b000c0924231800608c210dc0030435105600184148817000c24d440980061242203c00308e51016001862e805f000c017430580060c1203dc00300f50d9e001836684c3000c13041038006040a167c003059d0f6600183d887f3000c24b417f800605fa15ec00305790fde001856887db000c2bd43e3800614ca1eec0030a010f5e0018b0e87a3000c58e41d38006074a1e2c003110d0ed6001844686ff000c1bf43ab800625821d4c00307b90e0e0018382874f000c21a439f8006102a1c6c00308110de6001840686db000c202436380060f5a03cc00300f10d7e3e980dd08c90b8601c80c90a6d0b7e1fb88b28447000c18b83ed07ea018c089812b088e0e3c11a88e704120b8416f822300f104f626c813d09ed0806342863104010d1625980b7061a0d1415786d711da1a743ae89f10cb90d16306861313dd095e29d8256849f14ec1274031873e00c20e6c53b03990c5637680308613278c01842ff896e00c216bc53b0e710b3e1e28030858f10fc0184089811200c215ec2bd00610ade2a7803081f703ec01841b5836a00c2158c53b0e390a8e524803085332d2c018428f8a761c5210cc54b0061084629d85b884032a4c01841df952200c20eecb3d0061076e558803083b3077401841d3899a00c20e8c5630061072654c8030832f2ba401841958baa00c20c7c975006105f60ed803082b70744018412183b200c2079c3a9006103c628c8030819f074c01840c98ac200c2039c56f006101c62b5803080d714ec0ef403f8a9a00c201ec53b0bb900ee28b803080731444018400d8a760eaa005c5670061000e001800b00e21dec01d806b007e00e42c083f9091e005a005c00d0006002c343874d003619e4391403b807601c43bd403b80760034001800b007a0b243a6403d8afa00f401c893280e30b2c01dc0710d0200ea038c00d0006) (ReplayFast.packedGroup 6 0x22ec42481c7032b065446041c78ab2141c2cc863d0df214920cac67502b502560ad8187008e16d40aa846704661d2a018c0310b5a27da044c1c702b500c60ad81f3012a16d414f829d0e9611cc2da861f0006033c0ca8031011206c4146409588e6033c04a894683e719dc0ad41c789f20b620adc00310c2006c4614047808e01340ad874a82db09cc3c84149849e05220adc29d0b6905263398a670c92271a062c8490fba22ec40b80b70189051631b8148818b0a540e34003818a056c02980030b02211c4a0848f001a0c1a080c29505f103fe03488d281fb211c45b40c581fa03140e7817f00a6181c5b083f6818b0f8c0fb804d071a03141b640fd81fa0e341b5804d020103f607e80d901fe0fdc080c63103fd03f616080c580a603140fb81ff01fa0ae43188108818b19ec1fb816b00a6036408080a916c20f8c0f9827d05120a6c148861f02b605b4062802d0a6e07d4312814483eb237c42a88d51046071e17b8296828b0f8c0de827d05120a6c148815b06b60514428893f1166234432182f7034e141c15786d1050a107c00188be828b0a6c0ad85c9038e213432181450ed212040f48af91175051647b829b0d0205120e3c15b0b920a6c1488b3b0a0e1ccc39383e7101a20543218695083e000c40b416d87c607cc0de828704fa0a2414e829f0c3e056c1eb80150e2e106c29b80b30b921cdc1238b3a82b70b3c17f82cf02b601340fa808903a5056e03982bc828b234c426881b144e112202cc05902da01e209bc42d070504ae0f48a56813b009c04e41178f661eac25f832c810313dc04084f4813f02a4137409783fa07fc0ad819302fe248c157407d85a22a0a03ac65305f60c341e788550fd2008e013802307aa0f7c0cc8723041e018c06883110c9a01f441d81b10c0100ae095840880470c4403a8491013e049401182250c9e045c10d805f00c60f142154023804e019409b811502261c8c015838f004608d410483ef012e01e204fc075004e099c0b88409024e1f3408a809f0e4606c44ea40758622088c204807507ea089424a8493028a0fe41a38132828b01d41fa82251106009c218822e80eb088c2048027062201d40a28363038e0b8c13e8221101204cc21889e880eb088c2048027062201d41b1833900be04cc0158723017608be50787cc8447045c111822480eb0c4403a823106e9088e013811504461c8a0e3c027139208d41178063041e1c8c0e38224856715e44b6414b825e0374159814a8837106c21a443d83d22d32218c0c101761c8a20dc29d053e1c8a1f5c3c907d60f1a20cc2d110bd10561b182e4858b0b1414e806a8797123c03883ca813b110c013813502720454315404f809e0e344e84021813a0082201c09d0b21100604e84e287ff027421e43fd813a23ba0b2c09d02c9000604e800084db027413643f1813a2cca1d3c09d16210e1604e86ee86c3027434b4185830a01aa1acc2d50f810d5626a8abe868f017c1b1433b85a6203a033c59900cd080633d820084070c2c10141c18aba070216ec47f08610aee314853c856701bc20a412d890a04b2153c4e70d110a0e27384c684f7139c20d417b89ce138202cc17b00b105b60b6805884bf12d402c424589fe016210fc4bd00b107be25d805882e705cc02c41ed8d0601620f4c48d00b1069633f8058834319e402c419f87ea0fc20c5c48900b1027604e87f703160b543dd418b8316067c44f8677114e006c342885a833f02743fb80b3033e216c4a088970b32157c0d0840108060ff431b8b06833f027416887f6813b02740c5c1811145027604e80b3033e1eec0c5805903d2222c23881a483d301cc4b841a58316016432982d30952216c571867b0e36229c3b28384833f027403980b303dd027620183ff07fa02cc04e88970a0e067c42d801b114e060445186770349060633f8180833f067c0d0c67b114d067e04e889707fe02cc342889f107e1cd43b5840108060a9c10f418d8d0e016204ec09d0f760b5400b87f6813b02cc0cf885b00360b4445387f70cf22d3404e818d1145067e20183ff016607b43fb8685113e157434088a30cf6229c31b81a1033e1db40f4834683db02cc109888f03da087e34088a283df063431941ed8802100c1ff86870cf6016445382a70ede1c4c2a382451115069644f85990ab206920d0c6530709063620083ff07fa11a42438481091a222c44780590952107c388418b8cf21a1c453801b10b50606340836082cf045c2fb40d186220e9c116409f862205a41ee83b50d9501d610f83a680b301643ff82d110c61a1402c87ff059620c4168886305aa1f0c24b88c900ea05fc04f88ad0be2059c42584a104ae05f204fc41900b21ffc16a87c305a201d44d687df061a232425980b701a223140d185990abe026203ac8c900ea01643ff82cb10620b4443182d50f86125c10b8419073e212c33d88cd013e0dd45788167115a240c05b87630db228740d1849a82cf01643ff82d50f86249424d841905f601643ff81a30d6e01c2068c0590ffe0b544a087c2813f01643ff88c905aa1f0c24d80590ffe0b4443182cb10620d0c1a0841905aa1f0c24b839f1096068c2cc877701521c04247810a80eb01643ff82cb10620b4443182d50f86125c1da828304ea05ac06c83430a620b14160818d0ea6123c2324059802e027c3ef8497042e))) (q (ReplayFast.packedGroup 6 0x18208cc11900c1089619580608447095c030421d843a0182110c40b00c1087e29380608437101c03041b38366018210cc26b00c1083e10b837a804f009c030420d84aa0182105c3d100c1082613c806083ff25dc03041fd876a01820fdc39f00c107de52a806083eb2684030405f80be01820f9c22900c107ae113806083cf09d403041e3841a0182031c06300c1076e13e806080cb019403041cb8b7601820d8c1b100c106ae0d58060836f06dc03041c3863a01820e0c31700c106fe4688637095206544028a270caa13c403841bb86720b5a0d9c51b14b9023e0478060832b10cc4b487c8817b003405e40d78006005a02ec1710176120406b810480b721a405b818d00ba20dc1498595032a0c343b1875d0db21c1c16582af00b620140c988d104de24fc303405d90d2063402e88d100b61c1c3ae81958b2a15145c1405d90d2000c402818d016e068c2ca8b83061a16240348763117e1b642d9805c80b7016c2ca805b061a139456088be80b70d6c0ca85b105a61f240d0828b000a016a0d7c247174106b6104806082db12ac26a816c82af08b403040758ca601d419040158416005204dc1090136042a093c2cb0f59049633a86810f9a006c3da40318062055a08ac46d0f5903462fa823b0bd900be2ae85c90822103c26a84d9074e143434583e5038100ae013802b02ea0f7420481250412045409380d1005e1fd42278619082906662c984010635065646f801b04e1061e46a817b803621920bbc17306ca0c0c013825f043e06643a64013835e0182008c013001200441c0416785a61f12016c453001a059c342818d005a005c070c581091e27dc0298393079209ec0bc83fb0aca0382016c58102ee005c2478053005a0f241f5827a82ef059c2298017017b120c2c089f700a60e441e4827b02f20fec05e80e082db2d04145416780061f2c1ad867b031a05dc2ca41658a0e2b4455f413184c604c20adc1b300c1029e2cc80a682b308fc16d4157858e0c220a1c4d70285055628781bf16d100fe2c1803e82a712a432a414982ae05ea049c121057d00b61e48949078e024c016411f83ca05242ac85070b3218f41ad818d01660a5422481530eae1d743af819b03521a8c3b28ad5050a1ca435580370a4a000407e8559023d054e31e82fb01bd052617e863d07c1000628383890001047e3128507006e0cd432185c9066620fc0838af901060e9437a840282371edc46a41118ffa1eb45b187fa820f134c59641038486090204ac1ad01290156241805481e31efc00b85b681cf13ac2f640838bde020c2f640cf88fe2792039c701025d00c606780730061031617485ef0bda08e4041c08304d902ae22482e8812b1454159408189a619043ec8669010204f40b240878906116a03dc1c30c8a1b6c5d04061812a19ec411807b103e01840208086814f18dc2f182a4812b0cec043c0610f5e025405580c5101e19ec41186370f5e029c40a84a900f6207c04387eb0b32157c32a87570eba1d7c24786a30e521aac22d85c91742244c0f385ee818b0d6c06287ae814f1ebc05388230cf60316407808705a21faa053c07b103e02ac043801b014e203a05cc63713d61d5c3b286a30b921894283801f15f20cd413483a6814f063431b87eb018a029c3928645103615d449240a78166198c3b280a701710316038892481730b2c40540ab9042108408840a79046172403f8af9102d021e2c0808700c20c544108095014e203c0558971102902ae33d882301561a1440f40ab895218dc2cc8b250caa06f4029875d03f61ca40a840a79042025418a850700c2006c4118677124a207c40a85990ab212a44c0865f0eba1d7c39486ab0d7e2aea04ac9411035022620f846b09aa076a030c1a1031a0182043c6750842208a03fc0dd08f22d8c2148b2f08c219bc4e889c5029609440ac870080f719dc34280619046006c407405d820203b2026c1e316b1011e23780aa808b0cbc043403186860e341fb8a1e805b00b408540218b3a2aec4a780b8800b2c040018861000a0c040ad800310c2001417888490bfe036401084c50e960a6c2da864b06960bbc40b8a55088a01740d88797046a13e40b383d907ea18b2010c00502b6000c430829d03960ebc04a884905e6205a002c15b128200c4002800f053a072c02383af02aa212401083871176040c45f81c700990086002829d0396056c1d7815500fe000c0788843056d0016018815b000a061c023802f12790016018815b000a011c1bf802d00420ae424781068043056c2da806d006200141bf802f128222ec0678507037a01141c38873073201ec45588bf0ab2167429287250e521a8c3ae8195004207ac37a8ade809b19d44604005819e011410b80311282056c14f80d5098a02242da8979009a047c1e9811b000a0184455807b018a22fa030c0bd014d00164a08005008a085c0dd4045806225040ad8003102e011414f84c5011216d4073804d04fe047c1ea83f300c223e433a8322823f001449c83a0808b205c018815b008e00bc1bf804503ee119c10c837916c9011640b815b008e00c4016816d023e1f74202842302160edc022411f928222ec40b815b008e08f445f80cf0ab2141c0188387023e07cc0a483191182166429287290eba197c25781a08293192c1a5829b05ca0b9c0a9814883e7033c01883871282) (q (ReplayFast.packedGroup 6 0xae00d85e08013194c00e81ed054e002401580ed008a000c019833d0aee084c09d80e08067006c5cd8003105a07943c781ed0c6e22bc16f80330eae1d743af86a30eca1ca435582990b9215642838abf07ce071426c8082808b007432981ed054e002400d8b9b005603b43fd845b008a250445782df006501163ab875d0eca1ca40308645066d00ce31b89eb0a8a1954177830b0016127c0b8809c8057002432981ed054e00ac00e801b17360a6400e8003105a0cc408f8045006622ba015c0090ff600ac4a088ae80570bec00e801b00122e6c3c7855f017205f2004c65303da0a9c00e8637013e0244004851d0056089c043850700ea03b417d8a4b0eae1d8c1d884f30db22874194841d0a8501d6043850703da089c2ad809f003a080c03a8223106d01d60f682cb044d00ae004801d00ea021a004c65303da0a9c04f801d00122d7c03889410c4a01fc1b740098ca607b4153809f003a00ac004806392822342004c0910012018a048c097012212bc0054091818605c408583bb1249018e00e863700c61952004c01d0c6e168405180630a8a196400582ef0011018e053801c80131684051858f018605c45a48091098212e405e8063001204cc11086d2817b02f40138225026e0ea42098736817b03b44fe80a78eae1d9403080868147127c257800b018605c45a481c30123087458c894b14e204d405181190da500ae31b865300362e443fe88bb03ba029c55f876911ee02f42c785a10a8a002c5a4802b1496127c04840bd8c6e02f432a40a783ba15742e486250f2621cc31b80a7017a19543ab875f0d461aac01785ec817b0e5c04b40a78f2621cc32985a10b3e164c37880a70a8a002c0618b49005607c40b88a4b093e04d409c894b04361b4a015c0c305de1544013802b03f60894074874b00c61c22053c55d0b9218943ab875f0d461aac01785f2813f2c040da800303da02f203ac5c90c4a18dc2cc85070ab201d429287250e521d943ae87430cca039c32a40758ab2141c2cc85c90c4a18dc1c38377012e195459287570ebe1d8425180350d461d943558721014e04f429f8665151a041c2f684fd074a13bc37a84a6803b0074165880900ea03f204bc49f095e1144046c0c3001501d603a818111c101d600e82cd0f9a023406b84a903da01d400e82cd0f9a0b2c40482c910da237c14985990bf2197c24780530ec61d7436c8729012e0dcc0ed809f0215025e02985c702a2025a06bc01d059217c2051c137060901660e1800a803b007402c807d83da089a02cc18100b201f42ef82a680fb007441d80d7101101660d288e101461f3400e8809107610f446a804303da089c0028453001a01d402c8855038e0e1c4fb4059803a202441d843d00860014229800d0552016403e40998ab2117203ec1e90b02211c02989f7040a04aa021c1e905310076168801c80470824077401d80fa20ec4f48a8311c207b446f801d0b32023200ec00b1506238443680430be2008c03b88b7095200740764077838605c40618487020a035406c81fd079a01dc02f838c803b17c445b801d011b250446a401d8c7a01d40f688df0abe068c17580df02ba026421c81df0039010e54188e103da237c2d0807510da07942f8808d0cbe112432b84a901da18d445b83130376030c2438042811b07b43ae87291282123c08d845a80fb07b446f807d11c20c3404688d50abe068c1688599012622dc2f884af0cbe1d7439480ad8c8a021a049c30d096602dc04c408d85aa25043e640618c6e0d52019c1db00c1002e01980ad0015020632284a901e9002e005817d0119002e0f687e50fd218dc09087e1012602043eb87cf01be01ec177800b149e038c3e840ad810202b43e740e389420ce414d81410562073407189be82770844319412192820232056c67b05a21f52049c7d501020b443e7408d8f56020416a87ce807f00e40ee8201007e0722040c43312d21eaa019c1810fcd007617d81e10ec21c843ae87070eae1d9438684a90a161424283837d0c1e180c308863d0ca607b4153835b13da00cc21d851f0a42148c00e8389011a230c16a8345015a02041fe408d85f607843b087210ebe1aac3ab870d0dba12a431e84e5011a1044049825d0e06090c0ac409389a22b3c22c813b045502364b7875901a209a4268408583f60a6c24e40438cf60634329844901da0a6c250814103a6048406c80d502f2042c0fd8043010a0c3c3a2408582e2074c0468043010a117c1e683ed06d2024a0bec48f08b5002e186830b149e01d43e884a103f6002c0be817e8017002c3f281e500f6088c3e841ed8bbe08c433b848b001719dc00585710471002e2ef82330bbe0ef433b800b0afa0d6c11a400b801619dc2ef868504e2006c300400b83da19dc117800b04731a1411ac35d0c6508be342823501da08bc33b85df04e2061c00d8507107620242be80050cfa249447088b7083e08b211ac22f0cee177c3428271003620ec404829b0afa00141ae892508a60034029830704c212da119c01b04631a14138422f8bbe1a14168827081ff03fc46a422d85e20a54059863d09521d22114c00f053e1292113c1951009078e28d81e30b19053e0a78aee80030e2c00042178aea1a6a0b3c16710c90836106853480c31104030402b805601820bbc17700c1046e10b811a8047008c030409d813a) (ReplayFast.packedGroup 6 0x12a403387130b3203bc3da848f0abe02cc42b878702a60bac3ae875f070e0e2439486ab07960f1c1558ab9081a0e8c079860f0bea0344430826909a211ac22b40458086194c0f680c4808703bc3da80e70fe2068c138855f030217c443586370b32024c0228043014e027424f82450caa0bac3ae83870e522ab402483ca808703bc3da80e70fe209c42af818110d616640d18093008a17c431b81e901661adc1248b5902ba1d5c59186110eca03041578071015202b4021408b8116042c082800d077e0eec06a80d9056a1d3405d819c81830124060810a81df039c39d40e9830221aa053c20f014d039e4b48016801704cc00540e382d2002a02fc05f00150306060800a818f031c00540e182ea002a06dc16f0015035e0b8800a81a70c4c00540bf817e002a032c0650015033e260800a819b04a400540c98226002a062c663054d0076339801c81870d3400e40bd869e007205dc351003902e61a9801c816f0d2c00e40b58c960072056c29d032d00be312802e814f05dc19f40218ab20082051c55d0261027e235816c813b0c0c19f403f819200fa009c0130419026e17a81c6812f13942ca409185420462002c529000901be0378bb0811f2e6403a408583da065203fc94104ed01de0e0800a80eb10643fd843312d21efa037c35b05a61efc20c89690ff501b60d0801c80c719d400e406190ca059c16889691001017633d801c80a71acc005404f8272002a01ec0b30c7a0a5430a40338f8a157c3e4402d8972002a015c1ed0f91009e33d80048033089c4038913100100563318004801310a423a852e800b00740f6801b001200b428e8005044e065443483b10d02237431b85e1095200ac00a830b098605f200ac01b03da21a402d800b02e2089c0e1801503fa00641ba4015891e07b400d886900b6002c34088dd0bc212a40b880d3004e036c45f8069049a0052013c01b03da21a40b8810508ca02a400a8baf1496009c5d2876280570074004802d000a00ac036806f003607b4434805b00161a0446e8171032a123c387803309ca2e4403981d6806707b400a82fb01760864076402b80da01bc0f6801b10d2016c005868111ba1784254863702e2089c28e8437037e0c2c27284c31722123c079824d0e02252200cc38d0ba500160c0802d0012007400d80b3000a006431b859902a61d5c3ae875f0d461d9439486ab02fa141c2ac85c907ce191401b8abf151a268c2f784d902061044136402986be022a00cc01d005a00640be85c9035e05340dc81bd100e09642c08a16803325a44a28807003a006c435801901da00ac403801b10d6088c2e74019803a002401680050c62201c00d886b016610dc321829500e20b2c41c8019083e13540b2401981d623041928019053e1f4c1af804902fe05c41b88373019e256c1258a3d0052055a00cc04f0295001600e801b0066063400e802d003207a400d8787007a2d643ab875d0ebe1ca43558053104e00143f8864508b5010e20b874c800b1d940168599003a18dc05980090036010c00285070ab2172455f8a8d083e13cc26d80c480a700b400e8b590ec61b640f4800900360a4c16587f10b02014c02e8193035606c415783ab016e011404d405d83d2181c12c801f053100f619f8173049a05da00cc02d003a00f418581a70d6e006c0c6801900861fc2022c173001500f600e801b00670634435402d891e00b44a08186805b063400e8009006610dc4a0868111a600f445d802d001615143ab87630eca1b6403084cf0d62011402980491002033416588330fa6022a022c6b100161a0446980b3001201740b580450296037451c4045861a02dc4198293055e0dbc0c9804480bb10dc097810b021228f406d836f008b0fdc303402d8066250434088d30c6e02cc21b81ed00ba05c4126873700c601d43ab875d0ebe1a8c3b287070d560184016812f021220cc06d80450b922a3415d832701da0c4c1ba83f705962002022c07101e62522016c4d9099e21ec3cd805301f2200402284ed054617241478107005a268a03ac4a902a627f42d0808e80c705c4082819101ba0dba030c637157e116a022c109020a014c05489f3083a183c0c784630b920a3c21f403d91a602cc00e841f08d6135407f86fb061a1c1c484800b13e619b40b88280806707b4031402d8bd6167c0cc402b8596021441c4009805a121c004802b00661a044a088d28067007400d886b06ae061a015c02d010e002400e801b0b2a172400e801b001200ac1658033016600f4103886a807b14740f6802b03ca0a3c0d180b3005a002400e8681110a20e403f818d1182053426a822301da01dc321829500162be40b287710ed21db421284270db21c9c3538101155a2ae40aa80b50b360ff2019c7a50d021e1a016c009003a006c5d8402b8012007400d8bb10012007400d802b096221aa015c6810012201c0da8009005a0622004c48f0ca6007400d81ed001200ac019885f00c207bc0618173120a0c0c225845112962c645388387008a061c07b839d169a04dc3f88019043e082c0d981e30392094c01e40458c6e16645ac87570eba1d7c35187650e521aac022855f0c35018600e801b0c6e194c19f894110ca16645ac87570eba1d7c35187650e521aac0568045803602cc3c387f1036a17242838559157e2a341f38103028e020a019c0090319)))) (q (q (ReplayFast.packedGroup 6 0x1aac390813d010500ce4238806805f00040318033005e00f4000804100f900ce16a802f8066014401387cb00421efc01788470f5900be000802b0b9200f431b80030346191406f872505f61d9457c802e80a3021c010804582fa1efa019c027024900be00086370032008400187bf00561f0408b847708522d74226849f070e0baa010c03d0042011416a80010036001c34080210053009c3e5402180ca0b540018065034607b401e84a9000218dc00d8051005200ac019859905d6054c01083870eae1d743a087290c8a0aac038850501121f0423e80fb01e617141e183c08053000400d800700ca035c1658029105200ba014c0010036001c00180650032068c0f6803d095207ec07682fb13fa01a43b186d9143a02a403388bf090200a2033c00300ca00640d180010036001c0fd80ed05f618dc06f817c805f000c03281a3000200f4254863700f21dfc2cc855f004205f439987410ed2268c0178abe80cb005401e4055826e0152031c01b000d0056000801500c60ee403e4063802a005a022c07d002a016c02287ca802b0054000406180821f2a02dc00100361a040034057802e0ee201bc14f11810066000801b000e063400c8001006e18dc0018057034e0c2c06f808680af006400080370006015c0a6817d0032000c2af8263000205342ce830b04062bfc16a80f10a0a171403480fb0f81015e01b8019000218dc00181a70616037c02b804100b5015e0be8016808b01040004037806e00f6000801b031a001a01bc03d0002006c003802701660064001808704ca1724283855906920f9c208840f04b61c9438686a30eca00dc41f8057020e0fc403083a509aa2be41ff860b028611bc022403d800200640208045007a05f400181a70166000400c859d04ca17242838abb06921044207872504b61c343518765107e00dc02b810707e201841d284d515f20ffc305814308d601ba030c6f30dee0e141b0863f09b22afa01ec03d008b06043e5403d800600642ac817c8033000400d827100fa009c00c403b859601e2010c8f70e4e0f6a00ec0e300f500660f684ac801f003c561400180ba039c0318000800b07b446e400180020b4c003400180c2001c2e1806d100e1eb4000800303da21bc00284af0cbe1d743948925003a03b400c81a7100e07b4437807d0b8612bc32f875f0d56155c4d9875d0e521d8c35c81610ef21fcc001801900e206a40cd82ad0136048c1f4810e803b01b440385c303da21bc257865f0ec60b243f689250eba1ca435c8161016a02dc14d82bf003201c415682b102190016030880703da21bc000807d0f5a121c00385c300da000c0468045000a069c5918925010e155c01d85070042037c229813f0b8a18f40768621003a05240334005800201843d68487011a011440381ed10de001c2e18003164624942ab800501da11243ae80710a0e00f420e813e80771eb424384370ffa044406e81d4803307b400c8070800b01dc04680b7053607dc01d80651595000603a807300c21fc43d68b23100e1de43f9806d0006170c0f6807d10de2d143ab875d0d461c1c394817d07ce000400280ec8003000c283828f1226026c116819b0001001614d800500760a2c3fe403b81b600ea03cc1ed106d01ce03a806d1646001c03088070f5a07b443785c3091e2d143ae872900e61ff4235841f0e1601e2039c0dd08ca1f4c4e88081017601ca03cc01908b5016e0be87ac80a3014402d802a80a3068c2af8599012500ee03b8051007601e2040c0b901c90186168800680070244045808100c2006c43280030f8a0104042406180ba0182045c80105a20b54045409190660b24166808b90ca009c3e2408180da06340bd4065819e0194027407b81c201e2033c0b70581014605a80bd00a100ee05a80c30075014603b80c905cd00ee0d682e4800f001c01d4045805a252a003c0450f6a001c4a08864808b001c432804501d62d34566400781ce001a024c3c70782014413d400784e2060443585990ab202cc3c387f1155a1c9439487650eba1d0c003863700f61724055400784e2060443585990fe22ab4394875d034601140038075089220f405a8b03053602dc31982d7057e17c417782b10cbe0264176849f095e2b3405480cd025a022a022c007090601d200ec0b5016e0072003c0e7000e21944a08acc808706dc10b4007800e00ee07784fb0f69001e003804301ce1fc4138818110d61664040400781ce1fc4138800700761914074403b800e010c07387f104e21ca43ae8b0301d20bbc2cc815300761792003c00701de1ed424782ef0086039c3f881a304e20604435820f06ca12a40228067016a1a7402482eb0c1610ec235886101e60b7421780910e99012607787b503020d944358045016a083c17780e70fe20e1c05382cb104e0a6c0fa80b714621c02003c0e905de010c07387f104e2194c254859906ca001c32287290eba2c0c32a803b8c6a18dc05b82d6800f09c407387f10346010c25480670d3a03bc3da8049091e001c038809d0c16029c1c38395087611ac43080f3000a10bc0ec803b1501029e13880e70fe2068c2cc809d0c120aac39487430c72182c0228071008612a4033871301de1ed4247855f01661e1c1e583c7081a0e8c07985ed0bea034443085d104d211ac22b873d09ae0d8204ec07104e2039c3f881a30086) (q (ReplayFast.packedGroup 4 0x1040c6805d0006021c0be8031002200bc002830b00d20d642b94011800e010401f8193006205f40c6805d004e014c00880ed009a00160308004809b0bec0b1803980d21f02008c05900e218cc01c8339009a07dc008820080a705f4017403f80e200fa020c00702fa0634003805d007700ec02087b1002e049a022c01700a500fe022803f075a18ca029c3b3022900be04380f0805700ac031802e809b0a6c19c80d300a500f60268282804f00a401e401f803e009a01dc03b00f9001e032800680032504000404380860002032c07f000100fe01f8000801300240004063836e000202dc15b0001004e009800080a30254000404d833e000201cc039000101161708000807b07440004025804a000201ac367000100ce0c1800080632b04000402f8a6e0002015c39b000100a60e58000804f14e400040218a26000200fc3930001006e1cb8000803315e400040158aea0002001c0310003008400c806f0036000c0108019007a00540d18001011e007c017401b8042006401e801505aa011200cc00100c61a040008063004e021c00180190346006c0008063005e000c0158029003f0c3435b401b85aa006600c80010166006c017803d000601f404385c90ab2016c0198637095e0c342a2801f009a16643ab875f0ec200d411b84a30eca) (ReplayFast.packedGroup 3 0xc40098339071a0d041a1805f0016003c552806b0586187c14f802b0195002e001800b009e1264050811d014a00f40c282c28027000c018805906ea079c1148013003a002c00780cb00d60854021401d80060dd40f3802301420b12009c1eb03e600d2008c05700f9002600a81ed0036120c0048025003e0122004c0030036005400684550012033c01680c7017e004400983808033016400c81db00b607e427481cf071a00740ff401f80b60064014801e8023185c30f8021063d000e0038681000e01c4319846900ba062c001808702fa00c401f80af032600bc25580110f9623040af809e80230c340a24003800e))) (q (ReplayFast.packedGroup 2 0x25c2001c015128a063402e8005000600241ad830b00620034005800f0146005c2b9400b802a07b400d8483004a00cc024805100960f4c1ea80cf00a90026002800900b2002c0708031008a00641c68003039a03b417d857301e20bec16a8038801f07b40478097117d002e001800900b2005400881e50076) (q (ReplayFast.packedGroup 1 0xc00487cb000a22d405884ab02be00c401b805c8013000c002800900620d6402e830d008e01a43df4009800600141868031002e15cc02e4005802a) (ReplayFast.packedGroup 0 0x1c340818d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h26 h28 h58 h64 h90 h100 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1221,(R u124 Z2259 124),(R u128 (R u124 Z3303 124) 128)⟩,⟨(R Z593 u92 92),(R u26 Z1511 26),(R u128 Z2481 128),Z3689⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R u124 (R u100 Z2693 100) 124),Z3906⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1105,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4125,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),Z2330,Z3373⟩,⟨Z675,(R Z1548 u90 90),Z2547,Z3762⟩,⟨(R u26 Z878 26),Z1763,Z2768,Z3930⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,(R u7 Z1146 7),(R Z2142 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z477,Z4145,Z477,Z477⟩,(R (R Z1390 u92 92) u123 123),Z2373,Z3519⟩,⟨(R u7 Z719 7),Z1584,Z2616,Z3827⟩,⟨Z924,(R u100 Z1865 100),Z2803,Z3952⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,Z1193,(R Z2219 u123 123),(R Z3209 u122 122)⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1493,Z2430,Z3606⟩,⟨Z774,(R u28 Z1612 28),(R u124 Z2675 124),Z3878⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),Z2862,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z363 71),Z4102,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1226,(R u124 (R u100 Z2266 100) 124),(R u128 Z3314 128)⟩,⟨(R Z597 u92 92),(R u26 Z1517 26),(R u57 Z2493 57),Z3712⟩,⟨(R u65 Z847 65),Z1729,(R u101 Z2740 101),Z3910⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1118,(R u121 Z2093 121),(R u57 Z3012 57)⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R u28 (R u26 Z1299 26) 28),Z2341,Z3384⟩,⟨Z681,Z1557,(R Z2565 u58 58),Z3778⟩,⟨(R u26 Z884 26),(R u100 Z1799 100),Z2773,Z3938⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4057,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R Z487 u90 90),Z4149,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u28 (R u26 Z1395 26) 28),Z2378,Z3534⟩,⟨(R u71 Z736 71),Z1591,Z2620,Z3833⟩,⟨Z944,(R u100 Z1869 100),Z2811,Z3956⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4075,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1201,Z2223,(R Z3234 u64 64)⟩,⟨Z545,Z1497,Z2436,Z3614⟩,⟨Z787,(R u128 Z1636 128),Z2680,Z3882⟩,⟨(R u28 Z975 28),(R u37 Z1912 37),Z2875,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1060,Z2031,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),Z4117,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,(R u37 Z2284 37),Z3321⟩,⟨(R Z625 u5 5),Z1528,(R u121 Z2516 121),Z3719⟩,⟨Z859,(R u100 Z1749 100),Z2754,Z3922⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z1126,(R u121 Z2106 121),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z453,Z4135,Z453,Z453⟩,Z1341,Z2346,Z3422⟩,⟨Z697,Z1566,Z2586,Z3784⟩,⟨Z902,(R u100 Z1850 100),Z2788,Z3943⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4061,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3155⟩,⟨⟨Z514,Z4154,Z514,Z514⟩,(R u28 (R u26 Z1405 26) 28),Z2383,Z3563⟩,⟨(R u71 Z745 71),Z1597,(R Z2644 u123 123),Z3861⟩,⟨Z950,(R u101 Z1890 101),Z2832,Z3963⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1208,Z2236,(R u128 Z3247 128)⟩,⟨(R u28 Z552 28),(R u26 Z1501 26),Z2446,Z3632⟩,⟨Z796,(R u128 Z1648 128),(R u124 Z2684 124),Z3886⟩,⟨Z1002,(R u101 Z1936 101),(R Z2883 u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1083,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨Z387,Z4121,Z387,Z387⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3333⟩,⟨(R Z647 u69 69),Z1535,(R u121 Z2529 121),Z3756⟩,⟨(R u26 Z869 26),(R u100 Z1753 100),Z2764,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4048,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),Z2132,(R u57 Z3110 57)⟩,⟨⟨(R u26 Z460 26),Z4140,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1381,Z2362,Z3458⟩,⟨Z704,Z1580,(R Z2593 u122 122),Z3791⟩,⟨(R Z914 u90 90),(R u100 Z1859 100),Z2797,Z3947⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4066,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2193,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1447,Z2392,Z3570⟩,⟨(R u71 Z751 71),Z1605,Z2648,Z3874⟩,⟨Z958,(R u101 Z1896 101),Z2855,Z3970⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1213,Z2253,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z574,(R u26 Z1506 26),(R Z2459 u64 64),Z3661⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),(R u100 Z2689 100),Z3899⟩,⟨(R Z1018 u92 92),(R u101 Z1941 101),(R u128 Z2894 128),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z344 7),Z4096,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,(R u124 (R u100 Z2263 100) 124),(R u128 (R u124 Z3307 124) 128)⟩,⟨Z594,(R u26 Z1512 26),Z2483,Z3707⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),(R u101 Z2729 101),Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1107,(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z428 65),Z4128,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1280 121),Z2332,Z3375⟩,⟨Z678,(R Z1549 u90 90),Z2551,Z3763⟩,⟨(R u26 Z879 26),Z1765,Z2770,Z3932⟩⟩,⟨⟨⟨Z178,Z4054,Z178,Z178⟩,(R u7 Z1149 7),(R Z2143 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,(R (R Z1391 u92 92) u123 123),Z2374,Z3521⟩,⟨(R u7 Z722 7),Z1585,Z2617,Z3828⟩,⟨Z926,(R u100 Z1866 100),Z2804,Z3953⟩⟩,⟨⟨⟨Z290,Z4072,Z290,Z290⟩,Z1195,(R Z2220 u123 123),Z3211⟩,⟨Z535,Z1494,Z2432,Z3610⟩,⟨Z776,(R u28 Z1617 28),(R u100 Z2676 100),Z3879⟩,⟨Z969,Z1905,Z2863,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1227,(R u100 Z2267 100),Z3317⟩,⟨(R Z598 u92 92),(R u26 Z1518 26),(R u57 Z2497 57),Z3713⟩,⟨(R u65 Z849 65),Z1732,(R u101 Z2742 101),Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,(R u121 Z2096 121),(R u57 Z3013 57)⟩,⟨⟨(R u26 Z446 26),Z4132,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u28 (R u26 Z1300 26) 28),Z2342,Z3385⟩,⟨Z682,Z1560,(R Z2566 u58 58),Z3780⟩,⟨Z891,Z1817,Z2783,Z3939⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4058,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R Z490 u90 90),Z4151,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u28 (R u26 Z1396 26) 28),Z2379,Z3545⟩,⟨(R u71 Z739 71),Z1592,Z2632,Z3835⟩,⟨Z945,(R u100 Z1870 100),Z2813,Z3958⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4077,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1202,Z2224,(R Z3235 u64 64)⟩,⟨Z546,Z1498,Z2437,Z3616⟩,⟨Z790,(R u128 Z1641 128),(R u124 (R u100 Z2681 100) 124),Z3883⟩,⟨Z997,(R u101 Z1932 101),Z2878,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1072 u69 69),(R Z2034 u36 36),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),Z4118,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),Z3322⟩,⟨Z628,Z1529,(R u121 Z2519 121),Z3722⟩,⟨Z864,(R u100 Z1750 100),Z2755,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1127,(R u121 Z2109 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u26 Z456 26),Z4136,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u28 Z1346 28),Z2348,Z3433⟩,⟨Z699,Z1568,(R Z2588 u122 122),Z3786⟩,⟨Z903,(R u100 Z1853 100),Z2792,Z3944⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4063,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1174 71),Z2170,Z3158⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,(R u28 (R u26 Z1406 26) 28),Z2385,Z3566⟩,⟨(R u71 Z746 71),Z1598,(R Z2645 u123 123),Z3866⟩,⟨Z952,(R u101 Z1891 101),Z2843,Z3964⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1209,(R (R Z2247 u36 36) u60 60),(R Z3263 u123 123)⟩,⟨(R u28 Z558 28),Z1502,Z2450,Z3644⟩,⟨Z797,(R u128 Z1652 128),Z2686,Z3895⟩,⟨Z1003,(R u101 Z1937 101),(R Z2884 u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4011,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1098,Z2061,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3335⟩,⟨(R Z649 u69 69),Z1536,(R u121 Z2532 121),Z3758⟩,⟨(R u26 Z873 26),(R u100 Z1754 100),Z2765,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R Z2138 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z467,Z4141,Z467,Z467⟩,Z1384,Z2368,Z3469⟩,⟨(R u7 Z710 7),Z1581,Z2594,Z3823⟩,⟨(R Z915 u90 90),(R u100 Z1860 100),Z2798,Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4068,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1186,Z2194,(R Z3182 u64 64)⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,Z1469,Z2401,Z3572⟩,⟨Z758,Z1606,Z2651,Z3875⟩,⟨Z961,(R u101 Z1898 101),Z2856,Z3971⟩⟩,⟨⟨⟨Z334,Z4091,Z334,Z334⟩,Z1215,(R u124 Z2255 124),(R u128 (R u124 Z3297 124) 128)⟩,⟨Z576,(R u26 Z1507 26),(R Z2460 u64 64),Z3663⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),(R u124 (R u100 Z2690 100) 124),Z3900⟩,⟨(R Z1020 u92 92),Z1957,(R u128 Z2896 128),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z361 71),Z4099,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1224,(R u100 Z2264 100),(R u128 (R u124 Z3308 124) 128)⟩,⟨(R Z595 u92 92),(R u26 Z1513 26),Z2488,Z3708⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),(R u101 Z2732 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1109,(R u57 Z2076 57),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z430 65),Z4129,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u28 (R u26 Z1289 26) 28),Z2335,Z3378⟩,⟨Z679,(R Z1552 u90 90),(R Z2562 u58 58),Z3775⟩,⟨(R u26 Z881 26),(R Z1787 u36 36),Z2771,Z3935⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,(R u71 Z1161 71),Z2148,(R u121 Z3136 121)⟩,⟨⟨Z481,Z4147,Z481,Z481⟩,(R (R Z1392 u92 92) u123 123),Z2375,Z3524⟩,⟨(R u7 Z723 7),Z1586,Z2618,Z3829⟩,⟨Z935,(R u100 Z1867 100),Z2806,Z3954⟩⟩,⟨⟨⟨Z293,Z4073,Z293,Z293⟩,Z1197,(R Z2221 u123 123),(R Z3232 u64 64)⟩,⟨Z538,Z1495,Z2434,Z3611⟩,⟨Z779,(R u28 Z1623 28),Z2677,Z3880⟩,⟨Z970,(R u37 Z1906 37),Z2869,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1232,(R u124 Z2268 124),Z3318⟩,⟨Z599,(R u26 Z1519 26),(R u57 Z2499 57),Z3716⟩,⟨(R u65 Z851 65),(R Z1734 u36 36),Z2748,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1123,(R u121 Z2100 121),(R u57 Z3014 57)⟩,⟨⟨(R u26 Z450 26),Z4133,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u28 (R u26 Z1302 26) 28),Z2343,Z3386⟩,⟨Z684,Z1562,(R Z2567 u58 58),Z3782⟩,⟨Z894,(R u100 Z1846 100),Z2784,Z3940⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,(R u71 Z1169 71),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R Z491 u90 90),Z4152,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u28 (R u26 Z1397 26) 28),Z2381,Z3546⟩,⟨(R u71 Z740 71),Z1594,(R Z2641 u123 123),Z3837⟩,⟨Z947,(R u37 (R Z1888 u5 5) 37),Z2815,Z3959⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1203,Z2227,(R Z3236 u64 64)⟩,⟨Z547,Z1499,Z2440,Z3619⟩,⟨Z791,(R u128 Z1642 128),(R u124 Z2682 124),Z3884⟩,⟨Z999,(R u101 Z1933 101),(R Z2880 u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),(R u100 Z2048 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4119,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2307 101),Z3327⟩,⟨Z631,Z1530,(R u121 Z2523 121),Z3724⟩,⟨(R u26 Z866 26),(R u100 Z1751 100),Z2758,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1128,Z2112,Z3105⟩,⟨⟨(R u26 Z457 26),Z4138,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u28 Z1347 28),Z2359,Z3439⟩,⟨Z701,Z1569,(R Z2589 u122 122),Z3787⟩,⟨Z906,(R u100 Z1854 100),Z2794,Z3945⟩⟩,⟨⟨⟨Z188,Z4064,Z188,Z188⟩,(R u71 Z1175 71),Z2175,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,(R u28 (R u26 Z1408 26) 28),Z2388,Z3568⟩,⟨(R u71 Z748 71),Z1603,(R Z2646 u123 123),Z3868⟩,⟨Z954,(R u101 Z1892 101),Z2850,Z3965⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,(R u100 Z2251 100),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z568,Z1504,(R Z2456 u64 64),Z3645⟩,⟨Z798,(R Z1653 u92 92),(R u124 (R u100 Z2687 100) 124),Z3896⟩,⟨Z1012,(R u101 Z1939 101),(R Z2885 u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1102,Z2064,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),Z4123,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1276 121),Z2325,Z3337⟩,⟨(R Z651 u69 69),Z1540,Z2541,Z3759⟩,⟨(R u26 Z875 26),Z1755,Z2766,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4050,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),(R Z2140 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z470,Z4142,Z470,Z470⟩,(R Z1388 u92 92),Z2370,Z3500⟩,⟨(R u7 Z713 7),Z1582,Z2597,Z3825⟩,⟨Z917,(R u100 Z1862 100),Z2799,Z3950⟩⟩,⟨⟨⟨Z285,Z4069,Z285,Z285⟩,Z1189,Z2205,(R Z3183 u58 58)⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,Z1487,Z2409,Z3589⟩,⟨Z765,(R u28 Z1607 28),Z2654,Z3876⟩,⟨Z964,(R u101 Z1899 101),Z2857,Z3972⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4092,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1219,(R u124 (R u100 Z2257 100) 124),(R u128 (R u124 Z3301 124) 128)⟩,⟨Z577,Z1509,(R Z2461 u64 64),Z3665⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),(R u124 Z2691 124),Z3902⟩,⟨(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),(R u128 Z2900 128),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z362 71),Z4100,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1225,(R u124 Z2265 124),(R u128 (R u124 Z3309 124) 128)⟩,⟨(R Z596 u92 92),Z1515,(R u57 Z2490 57),Z3710⟩,⟨(R u65 Z843 65),Z1712,(R u101 Z2736 101),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1114,(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z436,Z4130,Z436,Z436⟩,(R u28 (R u26 Z1291 26) 28),Z2340,Z3382⟩,⟨Z680,Z1553,(R Z2563 u58 58),Z3776⟩,⟨(R u26 Z882 26),(R Z1788 u36 36),Z2772,Z3936⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,(R u71 Z1163 71),Z2152,(R u121 Z3138 121)⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,(R Z1393 u123 123),Z2376,Z3531⟩,⟨(R u7 Z725 7),Z1590,Z2619,Z3830⟩,⟨Z938,(R u100 Z1868 100),Z2807,Z3955⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4074,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1200,(R Z2222 u123 123),(R Z3233 u64 64)⟩,⟨Z541,Z1496,Z2435,Z3613⟩,⟨Z785,(R Z1630 u64 64),(R u124 Z2678 124),Z3881⟩,⟨Z971,(R u37 Z1910 37),Z2871,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,Z2025,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1233,(R u124 (R u100 Z2269 100) 124),Z3319⟩,⟨Z605,Z1520,(R u57 Z2503 57),Z3718⟩,⟨(R u65 Z853 65),(R Z1735 u36 36),Z2753,Z3921⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1124,(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨⟨(R u26 Z452 26),Z4134,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R u26 Z1313 26) u58 58),Z2345,Z3390⟩,⟨Z685,Z1563,Z2573,Z3783⟩,⟨Z897,(R u100 Z1848 100),Z2786,Z3941⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4060,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u71 Z1171 71),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z493,Z4153,Z493,Z493⟩,(R u28 Z1402 28),Z2382,Z3551⟩,⟨(R u71 Z742 71),Z1595,(R Z2642 u123 123),Z3854⟩,⟨Z948,(R u101 Z1889 101),Z2817,Z3960⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1207,Z2230,(R u128 Z3246 128)⟩,⟨(R u28 Z549 28),Z1500,Z2444,Z3620⟩,⟨Z795,(R u128 Z1647 128),(R u100 Z2683 100),Z3885⟩,⟨Z1000,(R u101 Z1934 101),(R Z2881 u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z1076,Z2052,(R u121 Z2939 121)⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2310 101),Z3328⟩,⟨Z635,Z1534,(R u121 Z2525 121),Z3727⟩,⟨Z868,(R u100 Z1752 100),Z2762,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2117,(R u57 Z3106 57)⟩,⟨⟨(R u26 Z459 26),Z4139,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1367,Z2361,Z3447⟩,⟨Z702,Z1574,(R Z2591 u122 122),Z3789⟩,⟨Z909,(R u100 Z1858 100),Z2795,Z3946⟩⟩,⟨⟨⟨Z247,Z4065,Z247,Z247⟩,Z1177,Z2191,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z523,Z4158,Z523,Z523⟩,(R u28 Z1411 28),Z2389,Z3569⟩,⟨(R u71 Z749 71),Z1604,Z2647,Z3873⟩,⟨Z956,(R u101 Z1895 101),Z2853,Z3967⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1212,(R u124 Z2252 124),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z573,(R u26 Z1505 26),(R Z2458 u64 64),Z3651⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R u124 Z2688 124),Z3898⟩,⟨(R Z1017 u92 92),(R u101 Z1940 101),(R u128 Z2887 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1103,(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z421 65),Z4124,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1277 121),Z2329,Z3339⟩,⟨Z652,Z1546,Z2544,Z3760⟩,⟨Z877,Z1758,Z2767,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4051,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),(R Z2141 u58 58),(R u57 Z3116 57)⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,(R (R Z1389 u92 92) u123 123),Z2372,Z3501⟩,⟨(R u7 Z714 7),Z1583,Z2615,Z3826⟩,⟨Z921,(R u100 Z1863 100),Z2800,Z3951⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,Z1191,(R Z2217 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,Z1490,Z2420,Z3596⟩,⟨Z771,(R u28 Z1611 28),Z2660,Z3877⟩,⟨Z966,(R u101 Z1901 101),Z2859,Z3973⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4093,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1220,(R u100 Z2258 100),(R u128 (R u124 Z3302 124) 128)⟩,⟨Z581,Z1510,(R u128 Z2475 128),Z3670⟩,⟨Z808,(R u101 (R u65 Z1692 65) 101),(R u100 Z2692 100),Z3905⟩,⟨(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),Z2908,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
