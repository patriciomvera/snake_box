import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 125358017413317) (lf 2089087) (lf 1161964988953313284)) (node (lf 10404369013426501148690) (lf 1531270608053633044) (lf 3449251) (lf 10404369013426501148690)) (node (lf 15772016811) (lf 140202833862815) (lf 138550545711156) (lf 15772016811)) (node (lf 68723839311925) (lf 17114718383) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1433759) (lf 972891882211819716) (lf 17249050849) (lf 1433759)) (node (lf 10805829787) (lf 122610110881991) (lf 85772107743256) (lf 10805829787)) (node (lf 1450033) (lf 9445746396616225063072) (lf 117660629778496) (lf 1450033)) (node (lf 139101174472877) (lf 2056437) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 46731190542357) (lf 14832771277) (lf 3522861) (lf 46731190542357)) (node (lf 106113677893785) (lf 1008925627905638600) (lf 98966515908636) (lf 106113677893785)) (node (lf 11363464594523139899412) (lf 7449927751) (lf 15034081376) (lf 11363464594523139899412)) (node (lf 17114341567) (lf 2089207) (lf 17114341567) (lf 17114341567))) (node (node (lf 2214797335) (lf 12396576851988690042896) (lf 3391829) (lf 2214797335)) (node (lf 1876133) (lf 139103322218709) (lf 13892943916) (lf 1876133)) (node (lf 1531963) (lf 16980484331) (lf 126458870415456) (lf 1531963)) (node (lf 106115691421857) (lf 16846250171) (lf 106115691421857) (lf 106115691421857)))) (node (node (node (lf 10268844169) (lf 56630687899719) (lf 1720444884026638398) (lf 10268844169)) (node (lf 102265185861787) (lf 121510330785941) (lf 3391869) (lf 102265185861787)) (node (lf 130304812884133) (lf 1585320401457348688) (lf 116560715481146) (lf 130304812884133)) (node (lf 68723570810925) (lf 16040960209) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1187857) (lf 972891882211803272) (lf 3195139) (lf 1187857)) (node (lf 10671579287) (lf 9076798002144061571222) (lf 105563317338136) (lf 10671579287)) (node (lf 1450159) (lf 15772475619) (lf 138551351017536) (lf 1450159)) (node (lf 139100905971869) (lf 2023651) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 117108525703317) (lf 15906611405) (lf 3522869) (lf 117108525703317)) (node (lf 123705863905425) (lf 14967070931) (lf 13892812828) (lf 123705863905425)) (node (lf 134153036538004) (lf 135255434215622) (lf 17047347326) (lf 134153036538004)) (node (lf 12819325087) (lf 8523849851) (lf 12819325087) (lf 12819325087))) (node (node (lf 84122774184073) (lf 14027399313) (lf 3359063) (lf 84122774184073)) (node (lf 15369412773) (lf 139103053717661) (lf 125355869110316) (lf 15369412773)) (node (lf 1126004373065261210) (lf 16980484301) (lf 138553766936676) (lf 1126004373065261210)) (node (lf 869299194305052832) (lf 1711436586065690684) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 24740957921293) (lf 126458200178887) (lf 9445881521099197104318) (lf 24740957921293)) (node (lf 85837127663781805736230924) (lf 9003002018649834406084) (lf 3539325) (lf 85837127663781805736230924)) (node (lf 7449485359) (lf 123710025212113) (lf 126456320278586) (lf 7449485359)) (node (lf 103916399665325) (lf 140753462198480) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 10805715081) (lf 1925325) (lf 3162383) (lf 10805715081)) (node (lf 53328528777241) (lf 123709622509781) (lf 116558433779736) (lf 53328528777241)) (node (lf 1450157) (lf 130307497435301) (lf 116561655005256) (lf 1450157)) (node (lf 9298023808193998979228) (lf 1126035163149254866) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 116558702772373) (lf 663631) (lf 3547567) (lf 116558702772373)) (node (lf 8264866511433774596240) (lf 53332555767837) (lf 125354795368476) (lf 8264866511433774596240)) (node (lf 2015422) (lf 843849) (lf 126458065109076) (lf 2015422)) (node (lf 9371810785588751483038) (lf 8523833403) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 119307280507017) (lf 5839167571) (lf 3211615) (lf 119307280507017)) (node (lf 1441956) (lf 69825498701911) (lf 105565196386356) (lf 1441956)) (node (lf 35738222026797) (lf 9298226494919463764140) (lf 35738222026797) (lf 35738222026797)) (node (lf 565315) (lf 141304224522429) (lf 565315) (lf 565315)))) (node (node (node (lf 94568470151309) (lf 5436416069) (lf 141304359002337) (lf 94568470151309)) (node (lf 4228128799) (lf 1761367) (lf 3441023) (lf 4228128799)) (node (lf 16040468655) (lf 8302034753247350751392) (lf 109964048269376) (lf 16040468655)) (node (lf 106115557138605) (lf 140753461969072) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 14027071633) (lf 5436448837) (lf 3195163) (lf 14027071633)) (node (lf 123705863954589) (lf 123709622493385) (lf 126454038577176) (lf 123705863954589)) (node (lf 1450129) (lf 1099004218327990436) (lf 139651399532616) (lf 1450129)) (node (lf 69823350956063) (lf 16443547861) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 14429708439) (lf 1695943) (lf 3178833) (lf 14429708439)) (node (lf 1351717) (lf 123709890977949) (lf 98967589650476) (lf 1351717)) (node (lf 16510337174) (lf 9224444023324234498218) (lf 126458199326806) (lf 16510337174)) (node (lf 4362592289) (lf 16980598971) (lf 4362592289) (lf 4362592289))) (node (node (lf 972865490711134344) (lf 14698602707) (lf 3440993) (lf 972865490711134344)) (node (lf 11812503688) (lf 140202833862875) (lf 117659824472116) (lf 11812503688)) (node (lf 68723570860085) (lf 17114718443) (lf 68723570860085) (lf 68723570860085)) (node (lf 117111747322053) (lf 9445872513900345131196) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 4630618117) (lf 125358554284229) (lf 1720444884832075870) (lf 4630618117)) (node (lf 102815008792731) (lf 1531274456545656852) (lf 3187075) (lf 102815008792731)) (node (lf 1053944579064430763) (lf 9371954918371161129118) (lf 139650057355316) (lf 1053944579064430763)) (node (lf 35738221912093) (lf 140203773485287) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1695903) (lf 936859236700815496) (lf 17249050817) (lf 1695903)) (node (lf 10805829783) (lf 119311441649815) (lf 94568200896536) (lf 10805829783)) (node (lf 1369121227842879504) (lf 15504023779) (lf 123158187999296) (lf 1369121227842879504)) (node (lf 139101174472861) (lf 2007267) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46732801155093) (lf 15906513101) (lf 3309873) (lf 46732801155093)) (node (lf 123705863938201) (lf 977398781112287384) (lf 102265050841116) (lf 123705863938201)) (node (lf 103915996881045) (lf 1108016365720846534) (lf 15302516836) (lf 103915996881045)) (node (lf 140200686117039) (lf 16577781975) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 2214797333) (lf 14027432137) (lf 3424597) (lf 2214797333)) (node (lf 15369412773) (lf 139103322218701) (lf 116559775957036) (lf 15369412773)) (node (lf 105016045559979) (lf 139104127639781) (lf 138553498501216) (lf 105016045559979)) (node (lf 141300197744817) (lf 16846119099) (lf 141300197744817) (lf 141300197744817)))) (node (node (node (lf 13490069641) (lf 127008023060679) (lf 9445881521099734106334) (lf 13490069641)) (node (lf 119857371906203) (lf 121510599237829) (lf 3416479) (lf 119857371906203)) (node (lf 6936768500368374268044) (lf 1585320401457348640) (lf 117660227125306) (lf 6936768500368374268044)) (node (lf 68723570745373) (lf 17248936113) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 5435957261) (lf 12175328519692063703106) (lf 3449251) (lf 5435957261)) (node (lf 12819095707) (lf 9076770979996205891734) (lf 109961363914776) (lf 12819095707)) (node (lf 12953460911) (lf 1892579) (lf 139650862661696) (lf 12953460911)) (node (lf 7084401006900703232156) (lf 2023635) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 117110136316053) (lf 14832738445) (lf 3350935) (lf 117110136316053)) (node (lf 123708011454617) (lf 9224371956933029675162) (lf 116558702215196) (lf 123708011454617)) (node (lf 134152566636692) (lf 135255904018630) (lf 117661971955796) (lf 134152566636692)) (node (lf 17114325179) (lf 8389615723) (lf 17114325179) (lf 17114325179))) (node (node (lf 119307280507029) (lf 15101206673) (lf 3408215) (lf 119307280507029)) (node (lf 125906229502117) (lf 139103053652125) (lf 138550008840236) (lf 125906229502117)) (node (lf 1126003273486385306) (lf 16980484269) (lf 139653278580836) (lf 1126003273486385306)) (node (lf 1153027620231151792) (lf 1711436586065559612) (lf 1153027620231151792) (lf 1153027620231151792)))) (node (node (node (lf 24740957888517) (lf 1646665) (lf 9445881518900173848766) (lf 24740957888517)) (node (lf 103914654638235) (lf 9003002018649834406036) (lf 3359103) (lf 103914654638235)) (node (lf 7449600047) (lf 123710025179297) (lf 138550948364346) (lf 7449600047)) (node (lf 103916399665309) (lf 140753462198448) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 11879456905) (lf 1794255) (lf 3211535) (lf 11879456905)) (node (lf 53330676293661) (lf 119311441764553) (lf 117657945423896) (lf 53330676293661)) (node (lf 11879686289) (lf 1099008066820260036) (lf 123158724870216) (lf 11879686289)) (node (lf 1564735) (lf 16980549861) (lf 1564735) (lf 1564735))) (node (node (lf 1237015) (lf 778319) (lf 3227973) (lf 1237015)) (node (lf 1400997) (lf 68725987057693) (lf 126454307012636) (lf 1400997)) (node (lf 16510337174) (lf 827465) (lf 138552693194836) (lf 16510337174)) (node (lf 1581121) (lf 17114833147) (lf 1581121) (lf 1581121))) (node (node (lf 720660063086346376) (lf 5704933395) (lf 3318163) (lf 720660063086346376)) (node (lf 11812503688) (lf 69825498701855) (lf 109963242962996) (lf 11812503688)) (node (lf 68723839311931) (lf 1957999) (lf 68723839311931) (lf 68723839311931)) (node (lf 1613893) (lf 139104664395965) (lf 1613893) (lf 1613893)))) (node (node (node (lf 9961593105864873607174) (lf 119310502125765) (lf 141304359002305) (lf 9961593105864873607174)) (node (lf 6375612447) (lf 1540282755446358086) (lf 3506559) (lf 6375612447)) (node (lf 12819226795) (lf 9445746397716005191840) (lf 12885549120) (lf 12819226795)) (node (lf 106115557138589) (lf 140753327751344) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14027202705) (lf 6241787981) (lf 3326235) (lf 14027202705)) (node (lf 106113677910169) (lf 123709622493337) (lf 138548666662936) (lf 106113677910169)) (node (lf 12953460881) (lf 9003074083391570215076) (lf 14228774996) (lf 12953460881)) (node (lf 12953575611) (lf 16443547829) (lf 12953575611) (lf 12953575611))) (node (node (lf 117658348617879) (lf 1827023) (lf 3211601) (lf 117658348617879)) (node (lf 55528894341157) (lf 139103053766869) (lf 102266124582956) (lf 55528894341157)) (node (lf 532533) (lf 1941613) (lf 138552827412566) (lf 532533)) (node (lf 4362575905) (lf 17114816747) (lf 4362575905) (lf 4362575905))) (node (node (lf 972865490711117960) (lf 1744981) (lf 3490145) (lf 972865490711117960)) (node (lf 1400875) (lf 123710025195679) (lf 123157382692916) (lf 1400875)) (node (lf 33539064438813) (lf 16040943791) (lf 33539064438813) (lf 33539064438813)) (node (lf 125908377215173) (lf 9445872513900345000124) (lf 125908377215173) (lf 125908377215173))))) (node (node (node (node (lf 188423) (lf 125358554316997) (lf 1720444884832075838) (lf 188423)) (node (lf 120409073885339) (lf 121510599237843) (lf 3219847) (lf 120409073885339)) (node (lf 1417261) (lf 9371950412022486253726) (lf 105565599039546) (lf 1417261)) (node (lf 68723839311917) (lf 140203773485231) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1695919) (lf 972888033719779464) (lf 17248821441) (lf 1695919)) (node (lf 12819112095) (lf 9076798002144061571270) (lf 98966247473176) (lf 12819112095)) (node (lf 11879702701) (lf 15772459235) (lf 125357211287616) (lf 11879702701)) (node (lf 103915996946589) (lf 2007251) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 46732801187861) (lf 14832738501) (lf 3424565) (lf 46732801187861)) (node (lf 123705863938193) (lf 6107586587) (lf 105563585773596) (lf 123705863938193)) (node (lf 103366241058964) (lf 135255904018658) (lf 15436734566) (lf 103366241058964)) (node (lf 140200686117023) (lf 2023655) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 10330320810210796666888) (lf 15101206733) (lf 3490133) (lf 10330320810210796666888)) (node (lf 12148121765) (lf 123709890863261) (lf 117659287601196) (lf 12148121765)) (node (lf 855787295844155546) (lf 16980484325) (lf 139653010145376) (lf 855787295844155546)) (node (lf 106115557105825) (lf 2072701) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 13490135177) (lf 117661570236615) (lf 9445881521099734106302) (lf 13490135177)) (node (lf 1286173) (lf 121510599237781) (lf 3441021) (lf 1286173)) (node (lf 8707709976289488486540) (lf 1585320401323032608) (lf 123157785346106) (lf 8707709976289488486540)) (node (lf 106115557187765) (lf 17248919729) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 5436088337) (lf 1695949) (lf 3514795) (lf 5436088337)) (node (lf 12819095703) (lf 9076798002144061472918) (lf 10201194520) (lf 12819095703)) (node (lf 12953460909) (lf 1925347) (lf 15033172035) (lf 12953460909)) (node (lf 9298023808194401697964) (lf 2056419) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 117110136348821) (lf 15906480269) (lf 3375425) (lf 117110136348821)) (node (lf 123708011454609) (lf 68725718605909) (lf 117658213859356) (lf 123708011454609)) (node (lf 16577454231) (lf 843877) (lf 123159530176596) (lf 16577454231)) (node (lf 17114325167) (lf 8389615707) (lf 17114325167) (lf 17114325167))) (node (node (lf 88520954929289) (lf 8265082710607389065360) (lf 3424599) (lf 88520954929289)) (node (lf 11879620745) (lf 9298154428528259072156) (lf 139649520484396) (lf 11879620745)) (node (lf 1126004372998013082) (lf 139104127590605) (lf 138553901154406) (lf 1126004372998013082)) (node (lf 1153027620231053472) (lf 14020088513050138345532) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 95118293082253) (lf 44535120453701) (lf 9408965512754617893054) (lf 95118293082253)) (node (lf 103914654638229) (lf 9002984002601856041108) (lf 3383707) (lf 103914654638229)) (node (lf 11879702699) (lf 123709622460577) (lf 139650460008506) (lf 11879702699)) (node (lf 139100906021045) (lf 130857723101360) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14026940553) (lf 1925327) (lf 3293455) (lf 14026940553)) (node (lf 87046201075363972919787536) (lf 123709622509769) (lf 123155503644696) (lf 87046201075363972919787536)) (node (lf 12953460881) (lf 1099008066820260004) (lf 125357748158536) (lf 12953460881)) (node (lf 69823350956091) (lf 16980549845) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 10671562903) (lf 909391) (lf 3195211) (lf 10671562903)) (node (lf 1859749) (lf 68725718556701) (lf 138548935098396) (lf 1859749)) (node (lf 2015382) (lf 16040960235) (lf 139652204838996) (lf 2015382)) (node (lf 4362592317) (lf 16980599019) (lf 4362592317) (lf 4362592317))) (node (node (lf 972865490711134356) (lf 14430150867) (lf 3375457) (lf 972865490711134356)) (node (lf 1343624) (lf 105785658223678075989245982) (lf 13893009460) (lf 1343624)) (node (lf 33539064504365) (lf 69826438291503) (lf 33539064504365) (lf 33539064504365)) (node (lf 55531042054213) (lf 139104127525053) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 1302673) (lf 119310502125705) (lf 17249067233) (lf 1302673)) (node (lf 6375596059) (lf 1540282755446358038) (lf 10200743943) (lf 6375596059)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 13893107776) (lf 16040583343)) (node (lf 139101174472885) (lf 1007699) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1812127763) (lf 5436448781) (lf 3522845) (lf 1812127763)) (node (lf 123705863954585) (lf 119311307448473) (lf 139648178307096) (lf 123705863954585)) (node (lf 3959857203) (lf 1099008066820014244) (lf 14362992726) (lf 3959857203)) (node (lf 12953575599) (lf 16443416757) (lf 12953575599) (lf 12953575599))) (node (node (lf 1253401) (lf 1958095) (lf 3244369) (lf 1253401)) (node (lf 1417381) (lf 139103053766813) (lf 105564659515436) (lf 1417381)) (node (lf 434201) (lf 68726792429613) (lf 139652339056726) (lf 434201)) (node (lf 11806208975238779502624) (lf 17114816731) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 32437673631771) (lf 1531274456545771588) (lf 3514795) (lf 32437673631771)) (node (lf 102816082665643) (lf 140202833862871) (lf 125356405981236) (lf 102816082665643)) (node (lf 68723570860077) (lf 17114718439) (lf 68723570860077) (lf 68723570860077)) (node (lf 125908377247941) (lf 9445872513899808129212) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1122313) (lf 1630279) (lf 1720444884831944766) (lf 1122313)) (node (lf 120409073901723) (lf 121510330785989) (lf 3375485) (lf 120409073901723)) (node (lf 90673421238059478307651620) (lf 1843297) (lf 13893058618) (lf 90673421238059478307651620)) (node (lf 68723839311901) (lf 9372022478413690945710) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 113261375897744) (lf 972891882211819656) (lf 1157564759124213952) (lf 113261375897744)) (node (lf 14966595743) (lf 8191327264458147414166) (lf 102264782405656) (lf 14966595743)) (node (lf 12953460911) (lf 1876195) (lf 126456722931776) (lf 12953460911)) (node (lf 139100905971885) (lf 2056439) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 99516339658901) (lf 15906480325) (lf 3506485) (lf 99516339658901)) (node (lf 106113677861009) (lf 14967087323) (lf 109961632350236) (lf 106113677861009)) (node (lf 134153036538020) (lf 130857387704518) (lf 16913129596) (lf 134153036538020)) (node (lf 12819325103) (lf 2023639) (lf 12819325103) (lf 12819325103))) (node (node (lf 88520954929301) (lf 15101206729) (lf 3539285) (lf 88520954929301)) (node (lf 15369347237) (lf 139103053717709) (lf 123156845821996) (lf 15369347237)) (node (lf 1126004373065261226) (lf 15906676909) (lf 126459138850916) (lf 1126004373065261226)) (node (lf 141300197728433) (lf 1711436586065690716) (lf 141300197728433) (lf 141300197728433)))) (node (node (node (lf 109961364504713) (lf 126457663258823) (lf 9445881521099733975230) (lf 109961364504713)) (node (lf 85837127663781805736280084) (lf 121510330671253) (lf 3506557) (lf 85837127663781805736280084)) (node (lf 8707709976289488437388) (lf 123710025212121) (lf 125356808634426) (lf 8707709976289488437388)) (node (lf 139101174472891) (lf 15906513073) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 5436219409) (lf 1794253) (lf 3547567) (lf 5436219409)) (node (lf 14966841503) (lf 9076798001593970114710) (lf 13892780056) (lf 14966841503)) (node (lf 11879686289) (lf 1876069) (lf 13893173320) (lf 11879686289)) (node (lf 9298023808194401632412) (lf 2056403) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 98966516727957) (lf 8707854109071898083468) (lf 3522881) (lf 98966516727957)) (node (lf 7084274890716363292816) (lf 68725987057749) (lf 123155772080156) (lf 7084274890716363292816)) (node (lf 1556630) (lf 6913040457) (lf 125358553464916) (lf 1556630)) (node (lf 17114325151) (lf 8389615675) (lf 17114325151) (lf 17114325151))) (node (node (lf 119307817394327) (lf 1728595) (lf 3490135) (lf 119307817394327)) (node (lf 11812503688) (lf 1826911) (lf 102266661453876) (lf 11812503688)) (node (lf 1548349) (lf 139104127393965) (lf 139653412798566) (lf 1548349)) (node (lf 1153027620096835744) (lf 141304224653533) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 112711552966797) (lf 44535120453641) (lf 17249067261) (lf 112711552966797)) (node (lf 8117414157133615890572) (lf 9003002017000365523092) (lf 3408255) (lf 8117414157133615890572)) (node (lf 12819243183) (lf 9445746397716005191888) (lf 12885450816) (lf 12819243183)) (node (lf 103916399599773) (lf 1153052362329948336) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 11879587985) (lf 128657491869900) (lf 3408153) (lf 11879587985)) (node (lf 88521357631641) (lf 123709622509721) (lf 125354526933016) (lf 88521357631641)) (node (lf 1581233) (lf 1062975421309026468) (lf 126457259802696) (lf 1581233)) (node (lf 69823350956079) (lf 16980549813) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 14429659287) (lf 1712335) (lf 3342667) (lf 14429659287)) (node (lf 15167996068) (lf 139103322218715) (lf 139648446742556) (lf 15167996068)) (node (lf 16510337174) (lf 15906726059) (lf 125358687682646) (lf 16510337174)) (node (lf 4362592305) (lf 16980599003) (lf 4362592305) (lf 4362592305))) (node (node (lf 972861642219094152) (lf 14698586323) (lf 3408225) (lf 972861642219094152)) (node (lf 1441928) (lf 123710025195735) (lf 116560312827956) (lf 1441928)) (node (lf 33539064504349) (lf 16040943847) (lf 33539064504349) (lf 33539064504349)) (node (lf 97926681079912863791333380) (lf 9445872513900345131228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)))) (node (node (node (lf 1433745) (lf 114912455598217) (lf 17249067201) (lf 1433745)) (node (lf 4228112407) (lf 1540278906820018198) (lf 15033171975) (lf 4228112407)) (node (lf 1071961176731410602) (lf 9445746397715736690848) (lf 116561118134336) (lf 1071961176731410602)) (node (lf 106115557073053) (lf 2023669) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1220629) (lf 14027432133) (lf 3178785) (lf 1220629)) (node (lf 123708011454623) (lf 123709622395033) (lf 94568469331996) (lf 123708011454623)) (node (lf 1482805) (lf 1892455) (lf 15033172047) (lf 1482805)) (node (lf 12953575583) (lf 17114783975) (lf 12953575583) (lf 12953575583))) (node (node (lf 1677910037) (lf 1712209) (lf 3375445) (lf 1677910037)) (node (lf 1482917) (lf 123709890928845) (lf 109962706092076) (lf 1482917)) (node (lf 532505) (lf 15906726117) (lf 125359358771296) (lf 532505)) (node (lf 106115691421873) (lf 17114816699) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 32437539397651) (lf 1531274456545771540) (lf 3252619) (lf 32437539397651)) (node (lf 12550774955) (lf 123710025162911) (lf 126455917625396) (lf 12550774955)) (node (lf 68723570860061) (lf 16040911023) (lf 68723570860061) (lf 68723570860061)) (node (lf 116561924391109) (lf 9445872510601273245884) (lf 116561924391109) (lf 116561924391109))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5cc0c042eb80820b54175817e8ae704e42dd44ef81ca06440a34385870a10320c0c16f03020614277857309b5100e17884028b0b010416a858502fd067e273819f099d18d6260819f09b118ce2bc83ea8b0b12342318282879f1234231827c82ff0f3c0bf85848c630f142fec32b068917960e085e48bef066c0cc84be8be30edc2fe459b877615a2242c365090915ee1b4834a890b150c2f8447d833a06a42624175882e05d211dc23b04720a0a04dc1a7035212fa04cc0990136101a239c1b5080d11be0d483fa88ab0f440da85e088a30f442f0444b86d60ff21a5c51d046d020e04181c902c90d1e1a383a9069503f60cb80fc88830f3c2bd421184b20842106c2590419083e12c820e8877112c21d401b88e6006a21ac48508a90bd6228844082f711f4237401b886a006a000c17b0001098620b85f684a300342cd41f784a209820f8c1f103ed094e12982f4882b072c20a460184b61802136c25704d90c1612d8304870f09741c3462b84b6095c315462f87fe0faa04bc3c7012d18b61e1820b068510561e083df082918ae18c85408b8300242e045bd806e16f2314c32701ad189e0ae84a882670024077412582660492312c055029d054e1e3805902a5188e25983c702a118861c083968c3f09c430ec2eb07d5186e1a885188c33015c15345e9801a01ea241c3c502a110fe0a881c70bd110c6218801a842b0c2410a829a886310c4241843e866f0d9c0738336855b0e0c20642a7854e0eac156461787920faa176c22d04660bb230ac34d0a4d184e138827e8c2306f40a8460f878605b2306c1b306e61012305c1bf037a009a304c609004d104e0e681cf004d104620983a70821182602a8156867b097412b8398866f0cf41d183368c0f09c414f45dd83820f040a8410b81ba03fc08545ab873e0e8c1bf83448b2704e400580f68b1f0e7c1d1834888ff0f24203445388fe114a28ac3a7073e0c0e1b483f685570aac15682790605119606f8464892b0eac0ac4465876e052a22bc2d307d508ae22b822a85d30ba41494459829610ce1cf8150885b0b3c13f43ff873a09fa1d0c3bb0b250bae240827e812b025402742818866006a131c06b02a90936130801b08b2120c21841f5822a040a022c3d3049a14ac0fa8539008a0f641d3815f097a037c006815502a203bc02a811703a10936022819d074215c20fac3d30a9217741a9856b06da01141d683a10b1d06860fa85aa812f015c0a9404587a6140c1e98045012e15720bac4210ac9025e1e983a702ba1252022c04507a6108c0bb404587a615242ee83d502ea00fc022804309ae12f4175809702ef056c2954097834603041fe824d012d05d61e985490bba0da41e98175034215aa0bac3d307b2145409e83a107aa15242ee817504e20eb40bb81f30502119421684470282036419a41a187a60f6428a813d07420f542a485dd02ea056c295815d097a09c41d382630502119421684470282036406d84ed034204b40aa81ef06df01b4077426387a615242ee815b0a5607d429c8263067704dc1cd4177875a0e84070833a82eb15240b7817702ea135c27682eb06de0ffa222c3b3075a0c9422283f68c0b03840784495897a05b602b815481170ec40b682770152022a234c49508d105a60dd81688c07031c09a81ec8c03029c2ffc037004d17f60ce83fa8bf70f0420745f987660d941fb45f786f217d61b083908be70cac1a445cb86fa0d122dbc3d30b9504ee09d85b68be30da411b43e987920fa22bdc13d02f205042bd83e88bdf09c414e4481891a118e240846287fb0ff41d083fe81fb03f40138083039205a22f6c3270669115622a822a8bd70e7c0aa40fd81fa071c0b345e98392009a0b8c1710a25179e1db81a90ae117961e081528bc704dc0f7416b81fe05aa2f0c2f1080d049609280268bbf0f040e581528bbb0f541eb82368bb70ed417481a307f5176613382bf0641175e2498486838b070c0e280268bab06ec0a945d386ca0cd22e8c3c1039e054a2e7c247048a0fda2e6c3d307ed172e1be840c8b9304a407b45c7877a012c00945c587920d741f445c381ca03d22e0c12d01ba03ba2dfc1bf029d16f608b80a5004d16ee0948026887b06f40a7433987720ce2217c42f087916e61db859e8b2f0ee40fd85968b6f049c01345b5876e15c22d9c0e101e90ce60fd832701c20ce22d8c12701ed16be13b82928b5b089c112823f040916ae13882808b53037c26c45a7857a01e221cc4850871169606f80f48b47039427445a184ce089a2cfc19d0ae116761db83bd0aa5166e07480f48b33124c23a4597864e0ce22cac32d0761122e0a88155015a016a23dc47d08f512261858489091611da2c9c0e3028d164616880b30615124e24a84928b1f03a419a458d85e20c2a2c5c49908db1204236458981560b2a224c42f0891161e1dd804b064e07fe19c81ff0669161616a83ea83ff091c0ff4583826e02ec0f6458185a60c2a2bfc1390afb002407b457b88561232087c42d08c9043608780d3021915e62458488885303a40a5407f84d60c7203ec1390012037c077401381be052a000c091011e004c03f807d0002006c21484850865113e217844e88c3122c230433383fe0cca222c2d705c608da215c42b088915de1e783e88aeb0f04205457381ca051a175c2dd05d608da2b8c0df028d) (ReplayFast.packedGroup 6 0x2dc288807308aa0d0c26940b78aa210fc08584d307c215b2011c00d0cb6008c178834d0b66155a011c00d057a0d340c18073016e008c1db8341066a09442a74335866a0d0e2cc859086830944268433584e20c2c22a82ab0a1e00fc21440b7888a142c1a1847480e7011c03980b70682053a0c1c43f0306042c011c0230aa6132c1e48334804709c422683c9059e008c002444d89aa15a415580e9077600fc0a5444788fe075400241838a961334222855705a211dc2e180e9077615e427281470306065430b855a888b152c2c884cc887f17ac0314415871a104e32d85c705810e361c6827d0a4e10540388412882b0e3413e8527082a147c15e861a882b0e3413e852704f6196c160800d08270d342d98524871b0e3420982bd0811104e13e840388060e2a204c15b09ed100e0ad83e386a213ca1a1c49306850f860c3800487a301541cac00d04b90e3613e838b071a0e4600685b302b60d3427e434183a2045c07b429b88ea11a4249829b068210221c6c27b067a0b021c5c15b09fd0d0e1e88472867b015c32d411d823a0d1219ac0b3030e0b4a198c519041a0d4c2dd85248617133422a84c2848f0bc4228858b0bdd05ee1788455092e126c2bc817b0bde154c27182470a9d09f61e28155028209f2184c32b01be044a176c0550ba10ab61ed82ac824f049c07b42e780120852153c00900f10a5e06380bb004d09f6038825d846603da01dc39100760e4a12dc1e702a1081e103865284370a4c10d829684b3105c1fd425785ce08b20fec1fd045909561b0857a84930e04013424385ce0d2a11cc37d068d005e00b843e802b005c00a4237802e17fa093c017024d034600b80d0846b005c1534233802e15ca116c017046d085600b860a8413005c2de41e7802e104a0e2c0170389049600b81248277005c09d41ad802e1112013c017004d0486105858e81db173c148408381c210aa01ac035007603da036c209053500b60a88447029d009624083e68047076c0ea8406802f020c12b825d072a005c257815f026e147200bc02304ba095c0418391072a005c212841d004a0afc297802d06a21512012c25904b6009430c853c804b151c2a483c90a3a0c1c1198235045a04c4270818502b613d401284c9024201b401f804b047214ea036c5a501da01b42f5814a824308541de804b029603b403d40258186011c03d80ed028a052c0c983a3073e044a00bc02304ba095c0418391072a096c12e801703ce109c20a8025026206b2012c1e704b204c40d7804701be0e2c0a5854507760d342a1401784b2097401284f50ae20e8c1cf83bb0686005c2a14025826e0922011c25d04ae020c1c883950846105c210851d0046056c12140238a8204840b785490a3a08cc0128023046a08b40ad815f09ea12bc0ca81a90a0e074426481b501660774226849308aa025c29e4197876e0674028814881fb0ef40a44085808e1942041c08506ce020c2a140f580961922042c235045a065c1b880e1046a08b41b880850a3a03f412a84f5077603d40aa814b00d2057c2574255846a08b41b880850493056c28e4085805a151409b808481ff03a4320408584b2095c04280f081fb00b42a2825904ae03fc07e808581d20cc427a8085044600340ae84ae81ff03fc28e839f02b6057c27a84af01d209440a5804b0cbd065e1198235032d090e2da84f4832f1214041c34d0105042e1db865481ff04dc19e40fd871a03c2042c3510a5d020e0168544802f0d342a24015832e03fc00a8083024a042a00ac085002e005411b83e101f905ae1fc824907f502160cb808507c605aa09ec39904860e4a06dc13d01b509361af833484730b5430f421585da18aa089c14102a2035c08d81d080c7011c031409f801201ca016c25904ba0d1a002c2cf07920fac2438493080611a413882f1091a118c13e848f08f608542f081130bde027c12a800506160c240168239049919261dc814a8c6b107c32445d38766174a2fbc5f70c69198616383048cbf0e7c1d481fe8cbb0f142dd465b878e0552223c3c7088d196610683488caf007c00785b08cab06542b8438b868e0e2c078442b806610aa327c0df01e110b609880f08857003c07a414182aa02b40a840db8312036c0a04245848a0a52021c13d00860b3c21542ab81660b44155405f85e2017a031c1930291018602082d50c39017e138805f00c60184327842c891307642444247830a171202fc2cf061611d423b846908c217bc02f8612840b088c12382048ca70dcc1a3465183360522215c42b0281193e31c85ee8c9b06ec0a8464b837607aa324c1c307021032155c2ab0615191e1aa83868c8b002c07c44478152016a215c4470856043c246862e8c870b54309403381e200cc07a460987920b4e169848888af0f2422b44c9899208da237c3b708dd17fe05085fe84c7046c06b4157878a055209ac29704c60a42093c135024e182c30440d1826e0f1407b8593001a182c0f681570146034203bc07b014601da2dbc417077e16da316c36b03550ca61bb83290c59190609b80f08c7f0ddc194834483df03040f74407880e1664185448989120faa31dc0b10b010aae31d8476854f0a9c15580af02a518f616d829282330e6c1c88119070d18ee230827e8c7311842354637814e0c12122c293048a08022e7c5cf040116ee19183488303)) (q (ReplayFast.packedGroup 6 0x1322055c0ab02b102de05b818502e108d607081b684270044258854f02b613dc1a9806b0a61081e1ea822c83f310040e98023003612c20eec0e50859076614881d783f208b207dc0e901f507560d3844a837304a432741b7864a09320dac0bd04b906b60e481c705810696006824483230ad4107418787660edc27e4127878a049a0c0c3c104b505ee1e2848a81db0ed40764179878a0c22021c179008502ce1dd80b282e7002c12140c787a6096204fc0c7013d05b61df82ac82c70da4116412587320e6c1b08386823b057c00840e3846619140134073846603c2036c2e307ed004600d801100da056c03980e309e60afc1a140e38c1e084c0ad820d0cba0d4c27e407380da056c008801b00e60f1c10880e3024a13ca039c06d02b6004407184f302da003400d82bf00e5038e0ad806d06a213fa036c01101c601b408e801b067a14dc108812480db09ec109806d04260cf4106816302cb0f142f9416386a6159a092c2bf001a1682083c3a906b103ee19385d281c700441a880e301d20eec0a582510b0d038e00d833f069a14d413382bf001a089c19e821080e708442d0406d87760c9c201401584e201b2008c15b094a004425c83c502820554039805a8023004425d815b094a006c210834d096e03a41b281ad0ba500460ad84a500220f2400a84b9078a05540a08053046601cc07884b301d2039425b84a3030a171424384690926181c1038404802b056c2528073002a0e7c2454015802a01ce1e3814100d308cc3274015802a0f242598271069a12dc0748147029600fc30e82d50942064c0d2832701c603c406b835f03e900b616683ea80230044016815b036605441e284ff06a20e44279402d82b61292008c0df002206d40d98069036600b422c4069894e12ec0ca81208023037c0d9801108b206cc016c14f00aa01a403940118366004407484b7069a120c25c401183aa0f240da84a7024a00b40c984a105aa0fac2468463092210bc0d98011007e1162008c4ad093a07540ec81b9036e06d4048808f00220a0421c827f058a09cc040402d836a129c0ea81d70366048406c80e9096e17141ae849105ea041c07d802d02c904960da81b302e6058c0928513034e136a092c195024905ce0da817302f606d40d9818109b6039422c814f00aa01a40384181879207540d98191032612fc16a809709ca09c430e803f0866004a0bdc4a70322128a0b9c1b302c7037c090c433028d006e00d840103a6008c089c15f0969038e07185ec81d7057c25d401b8802074c13d801a816706440758146802b061c250818503020054251402f86ce0e6a00dc23502f6008c125801b036607540af84bb000a188a00dc15f0036008c25d83c9059e061400286170966121c1e38493080a0dcc09085710026050c0b18631096e0d3425c401b82be008c25d84a3059e00bc17982f101ca12cc1e3801b016612840d2814707460054089401b859e0f24251849d095a095c25381730c2e121c248848f0926113c23d84050036077212bc4ef02430eec25b834d06a612e409084aa8497057c252410d8496043211ac15f004605ec2528465076e15c40d4805083b7056c313417b82b6008c313412386c208b2088c3b504ee18f200dc30d0222006a05bc4eb02e6136a017c3c9005e0754244402f879211fc203849703b618ca00dc02f0036110c091406385b6095a011c02300c6140c0bd8009001a14e41a880b70add018e0bb80238616171c031833100c6149c011800d0c35008e01180630a4e0cf41088351087e1462031c30b02f600242e38063016f0f1400b830880c705ec1858063001a10541cf83a9001a100a031c02302f60034107823506160d040318561069a157a031c00d001202dc0318551048f0d44298406382a206cc0318155002e014c123851080c709c4178829b06a2164415584c702aa014c03140b782aa01a405b434181d20eec0b1814682f70c2c2e3834102f6008c19e8211087f0cd42d6417b861610fc0bd42ab807e011c15584c6887f0e7c1d48403082b0f442b3841386a614da1e8c34d07a1100e07481fe82f705ec185416382a20c9c089816301ad0f86119805502a905ee0bd815487a30d4429a438d82b6148a185c30b071a0cc61e2860f02160cc21c6c0230a4e0d4428c834387a2003403c814f014a0e52174c3b505d10c2e185811d878a05040a883410012009c195811c86830f14112c14104b907ee00681fb04490ba602482e882170034085815486170c2c0ad834d09fd0c2e201830b066b00342d9430b82b613f2160c027046615f2121c269044d08d602b823483070b6c1214125832213aa011c02304fa15bc092850300d6060a0bdc05502f5060e1a88538824b008c0bb410b80aa0972038c0dd024a03ba011c02302160154038817b81be01ca085c02300d6104a011c0230a46056c27d4073846603ba011c02304fa149c1c6861b00d700342d24023871a09f4011805300ae01ac03982bd00c602dc178810b01be132c0a58145016616740b7860882170bc413885ef08d211b423a84990b22134c185834d088e042c22640638bce02dc03180df029605141dd8193034a05ec284406385e217bc236849908aa111c2b68513069a166c03140b78ab2037c0a583bb069a155a039c2c1077a004a011c38d04fa196c20a82bd001a008c2a8855905e2) (ReplayFast.packedGroup 6 0x16fc03a810f026a008a08fc055023e0d342af81358276181208fc057023e049e0068126823f14cc1068353048a157a089c113055608e2089c05702ad043e0ad85dd0a4504062c98215048102ee31a802680270644009409d83f606b4206402585aa0094124409784d201de05d813a80df06b4205401b803613ec06f801b09f6158c03b805d00de148c1db814b009607e42b2808b87820f84048407780de044c291406f8ac6006c2dc84fa8037158c00d815b0a4601bc1eb82db02ba12d403b855f069a097a03bc523084617e2037c06f00eb057425a4063876a018c0ec406f82b6158c00d806f00ea07f40eb855f06a614ca03ac523029a01bc291810f08460a3c145828700ee0f541da83f900ea069408f809d02020a5a03ac28705160a3c19e8185064a025c1d880750c06022c09a411f850e0a2c14781a5013a0a5c0f081e506f6047a03bc3b506c60d541ab83ef07ea06942f18077052e04ec0de811e821f0f541188523076a043a09ac603026e160c0ba839680df148c09a806f046d05d61bd8026829b108c09b8361041e0e4a037c28100de05340ba827c829b0a341398063076a085404f814d0b290a061398063076a0a5419683b1050206f410a814d052e0a9a140c14f00aa019c09d827d83d20fc40f6427387560a14144827300f6002406a42738756184414b42378a4604d41da8237021f108c08742378a4604d41da8423060504d61da83af074e0f54031813482d3081c0f883b081a3105c1e981fb01a1059e105816481a306b4068401b80360e32068c40d0076079a00dc15d003501b61ec818f0376059c0b485e30c96045411b401b8036158c25a813700da177406842698bc607ac0de829681a30344299835104bf049c173824081a304dc00680d10b6201fc14b80808037158c00d84230a45078e0f181758c4a04ea00dc54d0ac6006c0ba4223844618340a8425585660a92129c195050106c60f881b083870e040e1841080ff0cfc03f401384e6004a11cc2390025049619f8124849717f400942458cba004a121c27d002505e60bc801282f705ec009416d82da004a0b2c1650025049e093801282af055c00942418906004a068c0d10025046619f8118847b0ca4009423b8c7e004a115c5b70025088e3188012843316ac009420b8416004a10bc37f002508461c18012841f0ddc00942078656004a0fdc3bf002507de1e1801283e30f1400941ef868e004a0dac345002506c61a48012835b0df400941918646004a0c2c33f042105ce19f838682670cfc107411b8276077c312410f845a0d841fb40d5842a0542069c3c107a6070420d840e813b0a2c147807a80df0a5c037843c812f0af40fd406d834607ba009c06d0972004c0ae84fe80ff09a400f807e811f164c10a407f8732191c122406d80da149c09b80f700fe0034209407f80da149c2b381370c0901b6009838a80a70f5c103400788c6001a009c0130067037c32040138a4e00cc2b0808f02be12e4009805300ae0642029c527027e004c125815f097200cc2b08053057e104a029c13f0026092c0478181082608440b940138a4e057c25c808f00661584009841907a601b40c2826b003a032403f822d06c20de412640138a4e057c25c8053008e004a029c5270ada02742a8815f0972023c1e080330ac2134c16a80d307be072c2ef809700a6156413880d50486184a06ac45f08d20a74177841d081d034e2b881af0a4e057c25c808f00e3060400e800900e1023e2b78527013a04742a840338a4e0c1c01984010046023a019c56f0302037c019409d877a149c06f814b0096023a03ec07d030102460998180811f057c25c407583c2053403a408b848209b2040c21503d901961ed8384807b103408d8358805b0b541f3848f0082043c141402b85420832003c4790b19000e05882d50082146c28b808b08d610dc23b830d0b02000c2338463085e1234047809102fe115c01683eb013a00ac11e839d079608ac21a843b08b611c40408253007a019410b829e8007010416a828301620ffc1f58491085e0244001808b08ee0c3401581f30492148411d825f086e086428c800702ae149c1a681f703e2114c22e400780a6019400382290546088a045c4610af218ba008c0110961012606f80d501a603740d6825503620c1c278815d0952012401181ab07be177c1e081cb011506c606f80e101aa037412a8523053601240d881b503550aae1ca820c836b0f6417082bb0a4a10841a68527036a03b41d582750cb106d600681b50bb10a6e31384f084ab09540d6c3b50772149406f84f101b2057425480dd035a137212ac2550a56038429280d504e6185212ac0e10a4a037c27880d90802189c01180dd09ba09540d6c03f0a520d7422085050c2a06b4241428187b20fea12ac42105c20ff41fd83d704a909fe1a6852480ff0be416b807e84e70f042e5425b8a4a14a426e850506ba15da05bc0b70a5213740be850480b7028c02d425981920a5c0114257882e173210bc21703ed064617e8190849b08cc1cb412386d2048a125c567077613fa0c3c1870b3614020c8c3a5073e0642124c0410c850916134839a830b0f040f3818483230644157406d86d201b20c8c1910551090e01f801283430d84242408f85a2023a00ac1a10c7200520c2c41d081e10341808248805b0f34016417186c2))) (q (q (ReplayFast.packedGroup 6 0x164c0f1416981d2165c215416182d2041400881d302c205e41a684b70772076c25280e90852051c02681ae82f3058420081d303b605e4252416982d20a2c25b80110052078e1a984aa82d3004404c8169096e077e04685f882d30044159808d04a20d841b4822d04ee0d340b441d583aa002a0dfc367001505261de81470092052202ac15f00a906760bf825a831b0f2405882f105a5008e11d820f03ee008a0c0c15f096d04fe0af84b2824313f41a984f282370b3c1f34117822e1032062c15d00e21282036c42300d9014e029825080ab015425240b98172031207cc34d02f101f613a81bd052501ee025807a8017002c0f185a88017002c03e81bf00e5002e005807d03021362005c12100fa046c120807d026e01f40ce84eb031a136c0ef813f0bee0bac1a8827101f2137c272800b01a9077e0f184d909c6089c12081df09be0d3427482870b2d089e03e81e309b2077c04784de83bf01f41a9835103be13a20f1c18100f9072605a82728387107c0e1829f047101f626e815b00f9052e13a83ab077a037c0a5804b091506de0b3848a80fb137403e84e3036e057c25141b78b8e136203ec4d90512137408e807d09d906060ae811a81db0b6c1eb827701d9055604c80ec823701c42514115816a0a7c0f64109829e016c0f640a5826202d40f581090735026e09681d90471020604d84d480f300340cf822680ab01e402a80e105320974006820d09e60d440b24079829e01e40108157072a020203cc15502ae0f0408180a50392009c004825900f20af41f140a580e207440528081001a169a081c4f7023a140a070c33d01c203be2bf818081c301c4290855d00ba03bc27c80e10b8e084a070c0710a420eec214804b01c103be038815b0a41038608e854a81030d441a6853500ef03843148605022a08cc09880550282053c1cf81c9036e040a038c25f00e201dc00680e107a101de03b813b01ed01de0df862480e303bc03885e302360202038c07700e103be0f180f0810303bc038800901010ae606480bd004d01160af827b008a0a2c10941ab820a06aa134c3b504d10ade1cf82b583ce103a159c3b50766084a158c239046e05fc16142ad80ea05fc0fe40af845e047c11c80af06090a860cf85e880f7003415e807a8453171c25041eb826e08a405a81ea845302d415641ff8a0601ae03584bd02be00cc29540d5878e03520ccc0b5033103d60bf822880d703d40358538833b0edc0ce40f581ea0d4c2b540f581d207fc07a855483ff09ec07483bb064e0cd40ff4251876a02641fb4247820e1022062c0c5004d044e16e846e820f044c07f81068227044c12381070a3e057c19a84b08227044c2588251020d044e083815f03be147a083c2a10066147c0af84b104261554176811280ff04e403f4065822e0454083806482fb05f42bb42ad842a03342f142ab842e06b40e842a7834a08aa151c15f04250a861a6854e853f02fc0668026853b0a2c2fc42978aa616742cf4251832203a41dd825103fd089e0bf8226833306240cc808084ab039411641d784ea07dc10581d704a901be0fd806e85030bbc0fb827505010a56096822c851f051411c428d823e07f2145c0e1051506760ce814685170eb42e94097812e178a144c4a302be1372143c0e90b4508f6300822a8443082c0d2817f0441077e07483a10482077c07841d782fe01d40fc820b047a075c110428581d206da087c11f021e08aa141c18903890a061058254807308dc01c822a84fb0394136427382fe0e6a136c1d9045909ae014826981320fea12dc19f019607f205bc0b704b500a603a80288387107c0e14259803e0962133c307084d0996183826c80030c7c00042498632000211cc31d000108de18d800084570c5c00041fd86420002064c0c9000103360668000817302e400040bd817a000205fc0bf000107e617b800083d30b6400041d985ae0002065c0cb0001072e1898000837b0ac400041bb856e00020d2c2b50001067e15f800083330c54000418984d600020bfc267000105d61888000828b0bfc000413586020002097c2fb000104b617c8000824f0bf4000411f84ca0002087c2df0001039e172800081cb0b8c00040c381860002062c0c5000103061878000816b1094000409f8576000204cc2e1000102362108000810b1064000407585720002031c20f0be901460e5822a80530ebc1ea83d700c5008e10681ee80370e8c0da40018002006c25a815d02be13ec29180e5025a03c200dc0510036133c0008023020a067c06081e90b820852011c001025e04b40c080228037000400d812d0052157c07380f080e30a5c1b7843c8037006c028c00100e2008a014c029003712d4046800102ba057c27d852301ca066400d4029869a0d4c09385328003000425a802902be148a01fc1f10c9900a603a803309f5006e0a28147077a0142000c001004601d403e84fa800301d427d800100aa01a2000c07509f617942b281d3021e0eec04284cf029e06cc0dd82150a1a00a404f801b00ea13ec1e4805d09ce14fc296849f007e012c2a6815705aa05fc2438491092610bc20283750002026421880b4821f157c06dc34d02ad027e04f8215029d01d6273801b031201d408785650046047c09a855f0b8a0d3424881f1029e11242ea82150a1a027c01f80da826b01d40878023023e) (ReplayFast.packedGroup 6 0x8bc029803f871e08e40978232806f008c046801903b20a741eb8013005609dc04f82ad02a900ae009803d0086023400c81d9053a00a603782130106147a011c08d003207641eb802304660284053822b05960e3c1d283f6804700640ec83d7039608cc10480a10146125416540198046006405d80c68043008406740198246023400c8251075a0264029811f005202ec0fe8239005606c2011c08d02460064029811f073500660468023045a047c1cd80c1004608b413e80c3011a00dc00983fd0352019408f813902520064062824f033e080a01bc08d07fa06a408f839b006e08cc14780ae806f00fc02e80bb006e033c0518156815f00f405d808d018e02bc12040c784120902062c11f047a0a32061c03f012e00fc060803d00860a8c278806f00c7020c0ed40238176018c01140c18176023414e83b306ca0644072809904fa018c19940bb811a02ec14e83b3046a09f205dc03d008600fc04680bb04620d84029834d00dd02ee1e8817f007a02341168369023100a601482508137044406b406f8546149201fc08d007e026414e809b06a20d340d0806f0a69026e0468137029a058c05d403f813605340b1809b029a00fa05dc39b023e08b204dc137011a0d441a681a100de0e6c29a811f013608b2031c08d00c5026e1b08231064a0ecc199406382fe018a037c13704e500fe046822d023e0cea01ec03d007e0da414a809b00de02340e182830189026e01f8369007a09b201fc06f007e02ec0ba80d2807f01bc01f80cb007a023404d825502d100fe03783d3007e023406380c1053e03240e180c3026a04ec0e440c9818e023403780c1053e026c01e8254818f00f413e80bb80de06240e283d3011a095c062839f026a02ea061c1c303fa049c16140c182561882037c3d3011a01bc06180c101ca047c28a828d018e0324300839a81930e0408b8396818f030c03783d3011a00e415b825681870da4060c06f007a0f4c046822d025a076401c80c280df00f4037812d02c6034404683d300de030412b85f907ca0d34292815b030d01be1e9808d00de062406140c587a6103c208839f07121732061c3c1056901be1e9808d0bf603141e9808d00de030c13f40c583ce023401e815f0026032413e8238818700f41e9808d03be05940b0403d87a602341bc803d0ae902760bc8518812f091c28f403d86c20de40468135049a04d41b083d3011a05d40c48257004e0e8c1cf803c812304fc290404d809a002a045c08d076a09ac316825081070cbc021827b05460d4c28c80e1001a0a640418185010b07c41124083801a09ec197834d048616b2040c3530a3101ae061800a800307f4330800080a30914106829901c2020a021c04300d6140c03881768087069c25e400b8016010c268834d02020d4c2634045827a03e2021c00b018a03fc260400b898a056c260800b0996057c114403f810a0942005c00b098a057c250811d01de135a005c08b026e002c26b81ad083e04f40e08050806b0f241b98217080a06cc08a400b808a13541e48137011600fc03881010986128426380f701e2090400781b3006a010c05a800b07360e641ad837302fa175c202404381b2011426a804306a607742604051813a05b41ee84c8808b022c0228081008a022c08e805109ad020601f84c4808b0f940458045012e130423e808102be047425084d703f6081c0da80df0122035c1088110812f03140f04045808a0edc26081e1008a0edc0864045808a13140868045098a108c04b827b032d01160458045023a135c20b806f018e0fe40b582c702e1022e0ea84c5023a135c0f1815f0942022c06f84c083c707540f0c15b0989077607484d083ab0314260834d01fe1342086c0c50981019606e8065076e0fe41ea83d703aa08b403e810c835f07f411c81f90585069e0ae81fe821f0a44100822f023e043c31b81fc831b062c0c6417982be12aa0b2c3b306da03942e6416183b20d2a003c0070c2502960c0852480170294005410d821a002a082c1dd001500be017800a816f041405b4131866e002a059c0b30015044608281f481f304141b84019820a006206ec36b0015035606e800a80fb04c4005404b809601f205ec17f033e023404c804b055a08ac08880bd060902fe00884a880cb069c005403b89560d34080403183f209e41658237017e0222009c013097a05842548137011a00ec0f6808f006100ee00984bd02c212a401d808d00c900c62558013097a05842548031011a035411c81fd01f200ac0b240f9811a00c414e834f096d019609b80cd03c2019206ac137011a062410a806581aa042201dc013097a05840f584a8806309f41b08013097a0584254808d026e09cc01883f303d500c613e83610132039401d834d00620c9425b403b802612f40b084a9029a09f2018c34d066612da009c08d07a6004c13e836106f209841c9803b02ea019401381cf0821004e07c836906c208b40968179011a08ac04d83d300de17e41e08013081e12ac0f38075034a00c40c2820482f30da41b0822d025a0f4c04683890ae903e60b4817f01f105a604683d30b9a0e7c1cd8233026a103c104823881f312ac009c35106a6004c25b4011802210040e981db094a05e40b480f9096d05860e981610016076c0ee84a482c3058425381798022074c0ed84a502d212dc1a681f1002e)) (q (ReplayFast.packedGroup 6 0x1aa005c00b006e0032005c00d000a002c04b806303ae01740bd400b800e00e400683c900120d74002815f00c6002c012802d0a4207cc110400b80c600e400581f1048208940a08017043a006a005c005001a018c0058021001d002e0af800b00b2019a010c06b000a06e4010400f800a001c1f28039001a057c031817f04920bbc0f882410366005c23f85d7016d0036006800f00120d4c01d400f80e2003601c80bf00d600340238039001209ec1518080801b01ac0318039000e0f24004835d000a009c032819f00f200340c580970546082c07a82d50a4207cc138803c800f0014035803900e600cc000400580d6010c0028007006600e404b806d0012062c01c8457091e11ec1a9815f031a14641a6863b05021482003c06b0066001c02e806b000a167401c8073012e14a40a58149032a018c0f88241005208940a0818304660aac02780f103de007c024821b001d001e03580070b7201d2003c03900d60014036802e800b01bc01c827b0546010c00483530a32001c294818b000a0d3401f400780d60edc003857100d5001e01c827b0546002402183530a32013405882d10082001c290806b032a018c1058157048202b400dc01b009d013601c80bf007209ec151800906a6146400680630109010e035803300fe010c04b807b009a01aa03dc06300720f24004816f0b8a121c249807a80ff00e4004804306ba0f241a6811b090e124c01c83c900f707c4111404d809a03f2021c04300df00cc035404380d600e403980430a5101ae035806f00120d340808120808b01141c9406f803213c2035c00906a605741a6806b00de0404255406f80e201ae01c800906a605741a680bf00321464034c1f10215018e1a6800880af13c4018c03100f5011e2e380968087015c2da403980120d3401c403f82ce1482018c03100d100f61e783ec806300fc0a9402780d6011c1504009804e14940048018804f002403184fc8013002401985248013074c01e806f0062054401e81d3014a01bc021803f004e0024018822480f700c4245403d8b8e060201cc039007a092a03ac071097501ce00c82a303a6057c036c5c7017d019e014834a80cb003403d85c90571007603981a50039015602a81ea80c7057403884b680b705440a08263009d000600085288007062c00140178b26005a005c0e7001501660f4800a80af06a400540558336002a023c0470015014e2008266809f10040e8404b880205ca021c1cd008500fe0e78042807b06b4021403983f6010a018c3c10085000e0af8002805f0a5c04b402b80fa00ba014c1f10475008e070824505320832010c0b9001500761e38059028a0aa2008c15f002100660ad8054802b064c005401381d614a2000c001003207ac00a4001802600e401180210586005401e808d003a062406680008033008400c8015042a00a200cc0230026005400c81d9011a04ec0f2812f056100a60108023011a042400a4021802a01b401f801500420e3c00c81d907ae00ac04681990061008601c802b003207e413c81d907ae0b2c04683f7073e00541fe818f004204cc01f81890432009c01480a902b100fe00a808d007200640ec8013004606bc32b829e807300640ec808d02fe00e40fc82a68073008c0468015026e023c084402b802a068c0f54029825e1622011c0710029006e10b81ee80270054046801903b20a74009819d013e03b2009c08d003207641eb80150be2004c2ed83b5003601d402785ae8037023400c81d9053a0f5c00a85f102ba048200ac08d0032076414e803d0086006c151803d0086023400c81d9053a006c037801509e2018c28f401b8036023400c81d9053a01d401180810a49008e00d809f02be004a00dc08d0032076414e801507ae006c02e8023076a09a407685af012a0ab2011c019007a010c04681d9053a006c00a805d05460a6a00dc03d011a00640ec829d0026008c164801b05d200a200dc019004604bc009801b002a00f404681d9053a0f5c015817f00020ae401483b5011616bc0e38067029d00a601480428057010c14e80ed0051008e01e8043011a00640ec829d045605fc076806f0426020200dc01903f209e41e3801b0026015c0dd82a88037005401e8023005600640ec81f907ae09e416583c7011a08dc11582a50172024c0bf8133042e006c1fd4023807a00e41da805d002a076c011403980ba00640ec81f907ae09e41658015007a02341fb83fb01ba06ac043802b046e00e4067402b837a0574011c10309e10056046801903b20f5c089801503f209e416583c7004601640554023876e094c0444021878e0abc02c8088802b00640ec802b00ba0054177803f011a0ac402d829d007a010c06d806e802b00fc046801903b20a7401e8043020e0a8c29083d70056044c005804100de0174011804b0562016c0ab80150a3205fc0ab812500fe0082025c03d003202340ec829d00860edc01f806f054604bc1298023069a0d4c1208519055605fc1cc403f80560174046801903b20f5c1db83fb02260a7401b817f055a01d411585af025e050c067801f01c500de01b815f0a4900de0af808080570edc046801903b20a7401e8013005609dc04f804b017a043a011c08d003207641eb8023006e0edc01f83f6806f00f4046801903b20a74029803700ba0a6c151804280a7023400c81d90046) (q (ReplayFast.packedGroup 3 0xf940298025012e008c00380bf0012009c002800300be051c0488015078e003402d4005800a002c007807d002e0e4c11f804b003e03cc10f8264804b006c05f815f003600ac01285188047006c011402b86a2001200dc1370035001600281f1036e00aa002c0690009008e008829a800b008c002402d81660012015c051000900a603b8004804f0a14002402586720012010c0fb0009006e3028004802f00ac002400f82620012006c3270009002e0df8004801303a4002400787760016002807d01aa03c2002c009000e0d741f280050072002c05a800d03160fa41a68487092604dc01a802900890036002800b00aa) (ReplayFast.packedGroup 2 0x1480010062006400d800103b6015a000c01b004a00440018001079202fc04b802300120014003818b00c200ac1378271013a007404840078036003c0f98585005a1412002c023000e009c0048105028e0054006809b0c9d000e00d80030026008401140038036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 5 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h60 h64 h81 h84 h91 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z1761 u66 66) u97 97),Z3211,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R Z625 u5 5),(R (R Z2141 u44 44) u58 58),Z3861,(R Z625 u5 5)⟩,⟨(R u81 Z1062 81),Z2418,Z4032,(R u81 Z1062 81)⟩,⟨Z1513,(R u120 Z2841 120),Z1513,Z1513⟩⟩,⟨⟨(R u71 Z330 71),(R Z1865 u116 116),(R u120 Z3304 120),(R u71 Z330 71)⟩,⟨(R u71 Z733 71),Z2201,Z3939,(R u71 Z733 71)⟩,⟨Z1182,Z2487,Z4071,Z1182⟩,⟨Z1541,(R u121 Z2931 121),Z1541,Z1541⟩⟩,⟨⟨Z453,(R u101 Z1933 101),Z3534,Z453⟩,⟨Z796,(R Z2270 u124 124),Z3962,Z796⟩,⟨(R Z1313 u58 58),(R u52 Z2600 52),Z4119,(R Z1313 u58 58)⟩,⟨(R u91 Z1586 91),(R u121 (R u91 Z3038 91) 121),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u28 Z552 28),(R Z2034 u56 56),Z3708,(R u28 Z552 28)⟩,⟨(R u84 (R u81 Z894 81) 84),Z2367,Z4007,(R u84 (R u81 Z894 81) 84)⟩,⟨Z1447,(R u120 Z2781 120),Z4148,Z1447⟩,⟨Z1635,(R u121 Z3149 121),Z1635,Z1635⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1773,(R (R Z3236 u59 59) u64 64),(R u84 Z184 84)⟩,⟨(R (R Z646 u69 69) u73 73),Z2150,Z3874,(R (R Z646 u69 69) u73 73)⟩,⟨Z1120,(R (R Z2456 u44 44) u64 64),Z4056,Z1120⟩,⟨Z1518,(R u120 Z2888 120),Z1518,Z1518⟩⟩,⟨⟨Z334,(R Z1870 u116 116),Z3319,Z334⟩,⟨(R u71 Z742 71),Z2219,Z3945,(R u71 Z742 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u121 Z2525 121),Z4077,(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1545,(R u121 Z2936 121),Z1545,Z1545⟩⟩,⟨⟨Z479,(R u101 Z1939 101),Z3570,Z479⟩,⟨Z802,(R u101 Z2313 101),Z3970,Z802⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z2644 u83 83) u116 116),Z4131,(R (R Z1337 u89 89) u92 92)⟩,⟨(R u91 Z1591 91),(R u57 Z3106 57),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨Z574,(R u120 Z2056 120),Z3716,Z574⟩,⟨(R u84 Z905 84),Z2374,Z4011,(R u84 Z905 84)⟩,⟨(R Z1496 u89 89),(R u120 Z2793 120),Z4156,(R Z1496 u89 89)⟩,⟨(R Z1653 u92 92),(R (R Z3180 u58 58) u64 64),(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩,⟨⟨⟨Z261,(R (R Z1817 u67 67) u97 97),Z3261,Z261⟩,⟨Z678,Z2164,Z3879,Z678⟩,⟨(R u7 Z1139 7),Z2463,Z4060,(R u7 Z1139 7)⟩,⟨Z1531,(R u120 (R Z2906 u116 116) 120),Z1531,Z1531⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1892 101),Z3382,(R u71 Z365 71)⟩,⟨Z771,Z2250,Z3951,Z771⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2586,Z4105,(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1552,(R u121 (R Z2945 u89 89) 121),Z1552,Z1552⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u37 (R u7 Z1962 7) 37),Z3620,(R (R Z488 u66 66) u73 73)⟩,⟨Z806,Z2342,Z3974,Z806⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R u60 (R u52 Z2655 52) 60),Z4135,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩,⟨Z1603,(R u57 Z3118 57),Z1603,Z1603⟩⟩,⟨⟨Z581,(R u57 Z2067 57),Z3752,Z581⟩,⟨(R (R (R u84 (R Z1018 u83 83) 84) u92 92) u116 116),Z2388,Z4019,(R (R (R u84 (R Z1018 u83 83) 84) u92 92) u116 116)⟩,⟨Z1502,Z2804,Z1502,Z1502⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3200,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u52 Z1830 52),Z3293,(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z713 7),Z2170,Z3883,(R u7 Z713 7)⟩,⟨(R u71 Z1165 71),Z2483,Z4067,(R u71 Z1165 71)⟩,⟨Z1537,(R u120 (R Z2910 u116 116) 120),Z1537,Z1537⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1906 37),Z3443,(R u71 Z369 71)⟩,⟨Z788,Z2260,Z3955,Z788⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z2591 u116 116),Z4113,(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1563,(R u121 Z2980 121),Z1563,Z1563⟩⟩,⟨⟨(R u91 Z538 91),(R u101 (R u71 Z1997 71) 101),Z3689,(R u91 Z538 91)⟩,⟨Z864,Z2359,Z3999,Z864⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2748,Z4142,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨(R u28 Z1612 28),(R u121 Z3138 121),(R u28 Z1612 28),(R u28 Z1612 28)⟩⟩,⟨⟨(R Z597 u92 92),(R u121 Z2102 121),Z3760,(R Z597 u92 92)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2411,Z4026,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1507,(R u120 Z2834 120),Z1507,Z1507⟩,⟨Z1749,Z3206,Z1749,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z1762 u66 66) u97 97),(R (R Z3232 u59 59) u64 64),(R u1 Z42 1)⟩,⟨Z628,(R (R Z2143 u44 44) u58 58),Z3866,Z628⟩,⟨(R Z1073 u69 69),Z2432,Z4033,(R Z1073 u69 69)⟩,⟨Z1514,Z2843,Z1514,Z1514⟩⟩,⟨⟨(R u71 Z331 71),(R Z1867 u116 116),(R u120 Z3305 120),(R u71 Z331 71)⟩,⟨(R u71 Z736 71),Z2205,Z3941,(R u71 Z736 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2516 121),Z4072,(R (R Z1205 u20 20) u56 56)⟩,⟨Z1542,(R u121 Z2932 121),Z1542,Z1542⟩⟩,⟨⟨Z456,(R u101 Z1934 101),Z3550,Z456⟩,⟨Z797,(R Z2273 u124 124),Z3964,Z797⟩,⟨Z1331,(R Z2641 u116 116),Z4121,Z1331⟩,⟨Z1588,(R u121 Z3039 121),Z1588,Z1588⟩⟩,⟨⟨(R u28 Z558 28),(R u120 Z2049 120),Z3710,(R u28 Z558 28)⟩,⟨(R u81 Z899 81),Z2369,Z4008,(R u81 Z899 81)⟩,⟨Z1475,Z2784,Z4151,Z1475⟩,⟨Z1641,(R u121 Z3150 121),Z1641,Z1641⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1799,Z3258,(R u84 Z186 84)⟩,⟨(R (R Z647 u69 69) u73 73),Z2154,Z3875,(R (R Z647 u69 69) u73 73)⟩,⟨Z1123,(R (R Z2458 u44 44) u64 64),Z4057,Z1123⟩,⟨Z1520,(R u120 Z2894 120),Z1520,Z1520⟩⟩,⟨⟨(R u7 Z338 7),(R u37 (R Z1888 u5 5) 37),Z3333,(R u7 Z338 7)⟩,⟨(R u71 Z745 71),Z2220,Z3948,(R u71 Z745 71)⟩,⟨(R u120 Z1217 120),(R u121 (R u81 Z2529 81) 121),Z4078,(R u120 Z1217 120)⟩,⟨Z1547,(R u121 Z2937 121),Z1547,Z1547⟩⟩,⟨⟨Z482,(R u101 Z1940 101),Z3613,Z482⟩,⟨Z803,Z2325,Z3971,Z803⟩,⟨(R (R Z1338 u89 89) u92 92),(R (R Z2645 u83 83) u116 116),Z4132,(R (R Z1338 u89 89) u92 92)⟩,⟨(R u91 Z1592 91),(R u57 Z3110 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨Z576,(R u120 Z2057 120),Z3718,Z576⟩,⟨Z908,Z2375,Z4015,Z908⟩,⟨(R Z1498 u89 89),(R u120 Z2794 120),Z4157,(R Z1498 u89 89)⟩,⟨(R Z1654 u92 92),(R (R Z3181 u58 58) u64 64),(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩⟩,⟨⟨⟨Z264,Z1818,Z3262,Z264⟩,⟨Z681,Z2166,Z3880,Z681⟩,⟨(R u7 Z1149 7),Z2468,Z4063,(R u7 Z1149 7)⟩,⟨Z1532,(R u120 (R Z2907 u116 116) 120),Z1532,Z1532⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1895 101),Z3384,(R u71 Z366 71)⟩,⟨Z774,Z2251,Z3952,Z774⟩,⟨(R u120 Z1224 120),(R Z2588 u116 116),Z4107,(R u120 Z1224 120)⟩,⟨Z1553,(R u121 Z2977 121),Z1553,Z1553⟩⟩,⟨⟨Z493,(R u37 (R u7 Z1973 7) 37),Z3635,Z493⟩,⟨(R u81 (R u65 Z843 65) 81),Z2345,Z3975,(R u81 (R u65 Z843 65) 81)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u60 (R u52 Z2661 52) 60),Z4138,(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨Z1606,(R u121 Z3132 121),Z1606,Z1606⟩⟩,⟨⟨(R Z593 u92 92),(R u57 Z2074 57),Z3756,(R Z593 u92 92)⟩,⟨(R (R u84 (R Z1019 u83 83) 84) u116 116),Z2392,Z4022,(R (R u84 (R Z1019 u83 83) 84) u116 116)⟩,⟨Z1504,Z2806,Z1504,Z1504⟩,⟨Z1712,Z3203,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z1846,Z3294,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z714 7),(R (R Z2191 u44 44) u59 59),Z3885,(R u7 Z714 7)⟩,⟨(R u71 Z1169 71),Z2484,Z4068,(R u71 Z1169 71)⟩,⟨Z1538,(R u120 (R Z2911 u116 116) 120),Z1538,Z1538⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1907 37),Z3449,(R u71 Z370 71)⟩,⟨Z790,Z2262,Z3958,Z790⟩,⟨(R u120 Z1228 120),Z2592,Z4115,(R u120 Z1228 120)⟩,⟨(R u91 Z1580 91),(R u121 Z2981 121),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R u101 (R u71 Z1999 71) 101),Z3690,(R (R Z541 u67 67) u73 73)⟩,⟨Z882,Z2361,Z4001,Z882⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2753,Z4145,(R u60 (R u28 Z1407 28) 60)⟩,⟨(R u28 Z1618 28),(R u121 Z3142 121),(R u28 Z1618 28),(R u28 Z1618 28)⟩⟩,⟨⟨(R Z598 u92 92),Z2117,Z3762,(R Z598 u92 92)⟩,⟨Z1023,Z2412,Z4027,Z1023⟩,⟨Z1508,(R u120 Z2836 120),Z1508,Z1508⟩,⟨Z1752,Z3207,Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1763 u66 66) u97 97),(R (R Z3233 u59 59) u64 64),(R u7 (R u1 Z99 1) 7)⟩,⟨Z635,Z2144,Z3868,Z635⟩,⟨Z1076,Z2434,Z4050,Z1076⟩,⟨Z1515,Z2847,Z1515,Z1515⟩⟩,⟨⟨(R u71 Z332 71),(R Z1868 u116 116),(R u120 Z3310 120),(R u71 Z332 71)⟩,⟨(R u71 Z739 71),Z2217,Z3942,(R u71 Z739 71)⟩,⟨(R u84 Z1209 84),(R u121 Z2519 121),Z4073,(R u84 Z1209 84)⟩,⟨Z1543,(R u121 Z2933 121),Z1543,Z1543⟩⟩,⟨⟨Z459,(R u101 Z1936 101),Z3566,Z459⟩,⟨Z799,(R u37 Z2294 37),Z3965,Z799⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R Z2642 u83 83) u116 116),Z4123,(R (R Z1335 u89 89) u92 92)⟩,⟨Z1589,(R u121 (R u91 Z3040 91) 121),Z1589,Z1589⟩⟩,⟨⟨(R Z568 u44 44),(R u120 Z2051 120),Z3713,(R Z568 u44 44)⟩,⟨(R u84 Z901 84),Z2370,Z4009,(R u84 Z901 84)⟩,⟨(R Z1494 u89 89),(R u120 Z2790 120),Z4152,(R Z1494 u89 89)⟩,⟨Z1646,Z3158,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z1813 u67 67) u97 97),Z3259,(R u84 Z187 84)⟩,⟨Z652,Z2156,Z3876,Z652⟩,⟨Z1126,(R (R Z2461 u44 44) u64 64),Z4058,Z1126⟩,⟨Z1527,(R u120 Z2900 120),Z1527,Z1527⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1889 101),Z3337,(R u7 Z343 7)⟩,⟨(R u71 Z748 71),Z2221,Z3949,(R u71 Z748 71)⟩,⟨(R u84 Z1219 84),(R u121 (R u81 Z2532 81) 121),Z4089,(R u84 Z1219 84)⟩,⟨Z1548,(R u121 Z2939 121),Z1548,Z1548⟩⟩,⟨⟨Z485,(R u101 Z1941 101),Z3614,Z485⟩,⟨Z804,Z2335,Z3972,Z804⟩,⟨(R u91 Z1386 91),(R u60 (R u52 Z2649 52) 60),Z4133,(R u91 Z1386 91)⟩,⟨(R u91 Z1597 91),(R u57 Z3111 57),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z577,Z2059,Z3719,Z577⟩,⟨(R u84 Z1008 84),Z2380,Z4016,(R u84 Z1008 84)⟩,⟨(R Z1499 u89 89),Z2796,Z4160,(R Z1499 u89 89)⟩,⟨(R Z1657 u92 92),(R Z3183 u58 58),(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨Z287,Z1819,Z3263,Z287⟩,⟨Z690,Z2167,Z3881,Z690⟩,⟨(R u71 Z1158 71),Z2479,Z4064,(R u71 Z1158 71)⟩,⟨Z1533,(R u120 (R Z2908 u116 116) 120),Z1533,Z1533⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1896 101),Z3388,(R u71 Z367 71)⟩,⟨Z783,Z2254,Z3953,Z783⟩,⟨(R u84 Z1225 84),(R Z2589 u116 116),Z4108,(R u84 Z1225 84)⟩,⟨Z1557,(R u121 Z2978 121),Z1557,Z1557⟩⟩,⟨⟨(R u91 Z525 91),(R u37 (R u7 Z1974 7) 37),Z3663,(R u91 Z525 91)⟩,⟨(R u81 (R u65 Z847 65) 81),Z2348,Z3978,(R u81 (R u65 Z847 65) 81)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),(R u101 Z2729 101),Z4139,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩,⟨(R u28 Z1607 28),(R u121 Z3136 121),(R u28 Z1607 28),(R u28 Z1607 28)⟩⟩,⟨⟨(R Z595 u92 92),(R u121 Z2093 121),Z3758,(R Z595 u92 92)⟩,⟨(R (R (R u84 (R Z1020 u83 83) 84) u92 92) u116 116),Z2408,Z4024,(R (R (R u84 (R Z1020 u83 83) 84) u92 92) u116 116)⟩,⟨Z1505,Z2824,Z1505,Z1505⟩,⟨Z1726,Z3204,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z1853,(R u120 Z3298 120),(R u71 Z320 71)⟩,⟨(R u7 Z720 7),(R (R Z2193 u44 44) u59 59),Z3895,(R u7 Z720 7)⟩,⟨(R u71 Z1175 71),Z2485,Z4069,(R u71 Z1175 71)⟩,⟨Z1539,(R u57 Z2924 57),Z1539,Z1539⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1909 37),Z3458,(R u1 Z398 1)⟩,⟨Z791,Z2264,Z3959,Z791⟩,⟨(R u57 Z1242 57),(R Z2593 u116 116),Z4117,(R u57 Z1242 57)⟩,⟨(R u91 Z1584 91),(R u121 Z2982 121),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨Z546,(R u101 (R u71 Z2000 71) 101),Z3691,Z546⟩,⟨(R u84 (R u81 Z891 81) 84),Z2365,Z4002,(R u84 (R u81 Z891 81) 84)⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2771,Z4146,(R u60 (R u28 Z1410 28) 60)⟩,⟨(R Z1630 u64 64),(R u121 Z3143 121),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨Z602,(R (R Z2138 u44 44) u58 58),Z3763,Z602⟩,⟨Z1051,Z2414,Z4028,Z1051⟩,⟨Z1509,(R u120 Z2837 120),Z1509,Z1509⟩,⟨Z1755,Z3208,Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1765,(R (R Z3234 u59 59) u64 64),Z141⟩,⟨Z641,Z2148,Z3873,Z641⟩,⟨Z1098,Z2435,Z4055,Z1098⟩,⟨Z1516,Z2858,Z1516,Z1516⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1869 u116 116),(R Z3313 u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z740 71),Z2218,Z3944,(R u71 Z740 71)⟩,⟨(R u84 Z1213 84),(R u121 (R u81 Z2523 81) 121),Z4074,(R u84 Z1213 84)⟩,⟨Z1544,(R u121 Z2935 121),Z1544,Z1544⟩⟩,⟨⟨Z478,(R u101 Z1937 101),Z3569,Z478⟩,⟨Z801,(R u101 Z2304 101),Z3968,Z801⟩,⟨(R (R Z1336 u89 89) u92 92),(R (R Z2643 u83 83) u116 116),Z4129,(R (R Z1336 u89 89) u92 92)⟩,⟨(R u91 Z1590 91),(R u121 (R u91 Z3041 91) 121),(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨Z573,(R u120 Z2054 120),Z3715,Z573⟩,⟨(R u84 Z903 84),Z2372,Z4010,(R u84 Z903 84)⟩,⟨(R Z1495 u89 89),(R u120 Z2792 120),Z4153,(R Z1495 u89 89)⟩,⟨Z1647,(R (R Z3179 u58 58) u64 64),Z1647,Z1647⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1814 u67 67) u97 97),Z3260,(R (R Z189 u66 66) u67 67)⟩,⟨Z675,Z2161,Z3878,Z675⟩,⟨Z1128,Z2462,Z4059,Z1128⟩,⟨Z1530,(R u120 Z2901 120),Z1530,Z1530⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1891 101),Z3339,(R u7 Z344 7)⟩,⟨(R u71 Z751 71),Z2222,Z3950,(R u71 Z751 71)⟩,⟨(R u84 Z1220 84),Z2541,Z4104,(R u84 Z1220 84)⟩,⟨Z1550,(R u121 Z2940 121),Z1550,Z1550⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z1957,Z3619,(R (R Z487 u66 66) u73 73)⟩,⟨Z805,Z2341,Z3973,Z805⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R u52 Z2650 52),Z4134,(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩,⟨(R u91 Z1598 91),(R u57 Z3112 57),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨Z579,Z2064,Z3722,Z579⟩,⟨(R (R u84 (R Z1017 u83 83) 84) u92 92),Z2382,Z4018,(R (R u84 (R Z1017 u83 83) 84) u92 92)⟩,⟨Z1500,Z2799,Z4161,Z1500⟩,⟨(R Z1658 u92 92),Z3198,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨Z293,Z1825,(R u120 Z3292 120),Z293⟩,⟨Z704,Z2168,Z3882,Z704⟩,⟨(R u71 Z1163 71),Z2482,Z4065,(R u71 Z1163 71)⟩,⟨Z1534,(R u120 Z2909 120),Z1534,Z1534⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3433,(R u71 Z368 71)⟩,⟨Z785,Z2256,Z3954,Z785⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z2590 u116 116),Z4109,(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1562,(R u121 Z2979 121),Z1562,Z1562⟩⟩,⟨⟨(R u91 Z529 91),(R u101 (R u71 Z1988 71) 101),Z3670,(R u91 Z529 91)⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z2358,Z3979,(R (R (R u81 Z859 81) u83 83) u89 89)⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u92 92),(R u101 Z2736 101),Z4141,(R (R u91 (R Z1392 u83 83) 91) u92 92)⟩,⟨(R u28 Z1611 28),(R u121 Z3137 121),(R u28 Z1611 28),(R u28 Z1611 28)⟩⟩,⟨⟨(R Z596 u92 92),(R u121 Z2096 121),Z3759,(R Z596 u92 92)⟩,⟨(R (R (R u84 (R Z1021 u83 83) 84) u92 92) u116 116),Z2409,Z4025,(R (R (R u84 (R Z1021 u83 83) 84) u92 92) u116 116)⟩,⟨Z1506,(R u120 Z2833 120),Z1506,Z1506⟩,⟨Z1735,Z3205,Z1735,Z1735⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z1857,(R u120 Z3299 120),(R u71 Z321 71)⟩,⟨(R u7 Z722 7),(R (R Z2194 u44 44) u59 59),Z3925,(R u7 Z722 7)⟩,⟨(R Z1177 u83 83),Z2486,Z4070,(R Z1177 u83 83)⟩,⟨Z1540,(R u121 Z2930 121),Z1540,Z1540⟩⟩,⟨⟨Z440,(R u101 Z1932 101),Z3469,Z440⟩,⟨Z794,Z2267,Z3961,Z794⟩,⟨Z1288,Z2594,Z4118,Z1288⟩,⟨(R u91 Z1585 91),(R u121 Z3036 121),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R u28 Z549 28),Z2011,Z3707,(R u28 Z549 28)⟩,⟨(R u84 (R u81 Z892 81) 84),Z2366,Z4005,(R u84 (R u81 Z892 81) 84)⟩,⟨(R u60 (R u28 Z1413 28) 60),(R u120 Z2780 120),Z4147,(R u60 (R u28 Z1413 28) 60)⟩,⟨Z1634,(R u121 Z3144 121),Z1634,Z1634⟩⟩,⟨⟨Z605,(R (R Z2140 u44 44) u58 58),Z3854,Z605⟩,⟨(R u81 Z1054 81),Z2415,Z4029,(R u81 Z1054 81)⟩,⟨Z1510,(R u120 Z2839 120),Z1510,Z1510⟩,⟨(R (R Z1760 u66 66) u97 97),Z3210,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478369 ok2478369)
