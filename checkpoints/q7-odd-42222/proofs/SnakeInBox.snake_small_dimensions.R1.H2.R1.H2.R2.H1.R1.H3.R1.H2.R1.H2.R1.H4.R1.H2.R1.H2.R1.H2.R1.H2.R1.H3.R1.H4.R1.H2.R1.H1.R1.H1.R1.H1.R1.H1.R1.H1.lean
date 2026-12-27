import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2487063 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12544200349672429731860) (lf 3326235) (lf 141839281831940)) (node (lf 101715094446217) (lf 69825364418591) (lf 3187075) (lf 101715094446217)) (node (lf 15503515811) (lf 7449960547) (lf 15503515811) (lf 15503515811)) (node (lf 138551150198940) (lf 8389615723) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 13490135177) (lf 8191327264458147414166) (lf 3522871) (lf 13490135177)) (node (lf 120409073885339) (lf 123709958062288) (lf 1523770) (lf 120409073885339)) (node (lf 892965) (lf 15906676941) (lf 892965) (lf 892965)) (node (lf 954875284611965060) (lf 208915598884972) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 46732801155093) (lf 119311441764505) (lf 3424597) (lf 46732801155093)) (node (lf 14966841503) (lf 13134568224772871192612) (lf 14966841503) (lf 14966841503)) (node (lf 12550824083) (lf 140753327947984) (lf 12550824083) (lf 12550824083)) (node (lf 876635) (lf 140203773386943) (lf 876635) (lf 876635))) (node (node (lf 99516339626117) (lf 68725718605909) (lf 3424613) (lf 99516339626117)) (node (lf 1351717) (lf 9076843046387410583718) (lf 1351717) (lf 1351717)) (node (lf 1396180759026647062) (lf 2056371) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 15101206673) (lf 3449251) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 10872832132) (lf 118761551708356) (lf 3309863) (lf 10872832132)) (node (lf 828746454143238280) (lf 140202833862875) (lf 3416479) (lf 828746454143238280)) (node (lf 12416508041) (lf 9224444023324234498218) (lf 12416508041) (lf 12416508041)) (node (lf 1613893) (lf 8523833435) (lf 1613893) (lf 1613893))) (node (node (lf 1204243) (lf 9076798001593970114710) (lf 3522875) (lf 1204243)) (node (lf 103914386186389) (lf 1859683) (lf 139652339056726) (lf 103914386186389)) (node (lf 16040583343) (lf 69826438324327) (lf 16040583343) (lf 16040583343)) (node (lf 56630687899719) (lf 140754468946156) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 83418980732527781374738436) (lf 123709622493385) (lf 3359063) (lf 83418980732527781374738436)) (node (lf 237593) (lf 1044961022799544484) (lf 237593) (lf 237593)) (node (lf 169328347856916) (lf 1007715) (lf 169328347856916) (lf 169328347856916)) (node (lf 15705260236) (lf 9445881521099197104318) (lf 15705260236) (lf 15705260236))) (node (node (lf 5838675991) (lf 68725987057741) (lf 3408231) (lf 5838675991)) (node (lf 6778429477) (lf 15638257893) (lf 6778429477) (lf 6778429477)) (node (lf 12416614552) (lf 1126035161941164210) (lf 12416614552) (lf 12416614552)) (node (lf 6107603027) (lf 3162383) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 4630814725) (lf 118761551593620) (lf 3424565) (lf 4630814725)) (node (lf 972878684850667656) (lf 140202699579551) (lf 3383707) (lf 972878684850667656)) (node (lf 127555698213000) (lf 68726792429645) (lf 127555698213000) (lf 127555698213000)) (node (lf 55531042021381) (lf 16980599003) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 7748434236364146507923) (lf 48934106603545) (lf 3375433) (lf 7748434236364146507923)) (node (lf 253975) (lf 15772459235) (lf 2064508) (lf 253975)) (node (lf 3557187603) (lf 17114718443) (lf 3557187603) (lf 3557187603)) (node (lf 15436792007) (lf 2089087) (lf 15436792007) (lf 15436792007))) (node (node (lf 99516339626131) (lf 1008925627905638600) (lf 3277149) (lf 99516339626131)) (node (lf 1335331) (lf 57731273252903) (lf 1335331) (lf 1335331)) (node (lf 846777897163571364) (lf 811059) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027432133) (lf 17249067233) (lf 14027432133) (lf 14027432133))) (node (node (lf 118207768879251) (lf 68725718491165) (lf 3342703) (lf 118207768879251)) (node (lf 125906229436579) (lf 1908967) (lf 125906229436579) (lf 125906229436579)) (node (lf 9224227824150620029098) (lf 7986798679) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14430150867) (lf 3293455) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 13221666949) (lf 103367511405016791359471638) (lf 3359031) (lf 13221666949)) (node (lf 10404369013426501148690) (lf 6510338137) (lf 3539327) (lf 10404369013426501148690)) (node (lf 128654538793122) (lf 15906726117) (lf 128654538793122) (lf 128654538793122)) (node (lf 117111478853765) (lf 17114816699) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 46732801122323) (lf 53332287332377) (lf 3244363) (lf 46732801122323)) (node (lf 10671579287) (lf 1876069) (lf 10671579287) (lf 10671579287)) (node (lf 12550840499) (lf 16040960209) (lf 12550840499) (lf 12550840499)) (node (lf 8560262142083443769540) (lf 1720444884563640414) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 117108525703317) (lf 6376087579) (lf 3342687) (lf 117108525703317)) (node (lf 6644129827) (lf 108203214782563297027211302) (lf 6644129827) (lf 6644129827)) (node (lf 846777897163456660) (lf 2023651) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1712209) (lf 3227907) (lf 1712209) (lf 1712209))) (node (node (lf 1677910025) (lf 53332690034775) (lf 3506547) (lf 1677910025)) (node (lf 125906229436549) (lf 15638241481) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100906021045) (lf 17114783959) (lf 139100906021045) (lf 139100906021045)) (node (lf 14430134419) (lf 3227927) (lf 14430134419) (lf 14430134419))))) (node (node (node (node (lf 1204357) (lf 12544182333624451366932) (lf 3522845) (lf 1204357)) (node (lf 119307280490633) (lf 12913153249393756520478) (lf 3219847) (lf 119307280490633)) (node (lf 126455515504802) (lf 7449960491) (lf 126455515504802) (lf 126455515504802)) (node (lf 140200551866543) (lf 8389615707) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 112159850864772) (lf 9076798002144061571222) (lf 3359035) (lf 112159850864772)) (node (lf 837756402579759250) (lf 140752589668568) (lf 1638472) (lf 837756402579759250)) (node (lf 11745452199) (lf 16980484301) (lf 11745452199) (lf 11745452199)) (node (lf 1026932878649892996) (lf 208915598884956) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 46731190509573) (lf 123709622509769) (lf 3473749) (lf 46731190509573)) (node (lf 253981) (lf 130307497435301) (lf 253981) (lf 253981)) (node (lf 837768498751226002) (lf 1007735) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 181426532859980) (lf 9445881521099734106334) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 117110136348821) (lf 68725718605853) (lf 3457381) (lf 117110136348821)) (node (lf 3557072931) (lf 9076870068535266164902) (lf 3557072931) (lf 3557072931)) (node (lf 170432221462550) (lf 1859795) (lf 170432221462550) (lf 170432221462550)) (node (lf 1008921229187940496) (lf 3514795) (lf 1008921229187940496) (lf 1008921229187940496)))) (node (node (node (lf 4630618117) (lf 118761551708308) (lf 3326247) (lf 4630618117)) (node (lf 972861642219094152) (lf 140202833862871) (lf 3441021) (lf 972861642219094152)) (node (lf 127555698213028) (lf 1941613) (lf 127555698213028) (lf 127555698213028)) (node (lf 55531042054213) (lf 8523833403) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1543675923) (lf 1777753) (lf 3350935) (lf 1543675923)) (node (lf 86321998758028) (lf 6913040483) (lf 1835104) (lf 86321998758028)) (node (lf 434227) (lf 201218077835366) (lf 434227) (lf 434227)) (node (lf 127008023060679) (lf 140754468946108) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 86321931657363) (lf 123709622493337) (lf 3408215) (lf 86321931657363)) (node (lf 794653) (lf 1062977070777794724) (lf 794653) (lf 794653)) (node (lf 1387137825643986964) (lf 1007699) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1679437) (lf 9445881518900173848766) (lf 1679437) (lf 1679437))) (node (node (lf 5838659603) (lf 68725987057693) (lf 3211631) (lf 5838659603)) (node (lf 55528894275589) (lf 128108608659657) (lf 55528894275589) (lf 55528894275589)) (node (lf 1531963) (lf 2023543) (lf 1531963) (lf 1531963)) (node (lf 5704933395) (lf 3211535) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 11074084997) (lf 1761367) (lf 3473717) (lf 11074084997)) (node (lf 972878684850651272) (lf 1144037465621479582) (lf 3408255) (lf 972878684850651272)) (node (lf 127555698196616) (lf 8389501029) (lf 127555698196616) (lf 127555698196616)) (node (lf 11953940561512800755716) (lf 16980598971) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 1220629) (lf 53332287348809) (lf 3408201) (lf 1220629)) (node (lf 778271) (lf 15369789603) (lf 2080894) (lf 778271)) (node (lf 483379) (lf 17114718439) (lf 483379) (lf 483379)) (node (lf 1646665) (lf 1720444884832141422) (lf 1646665) (lf 1646665))) (node (node (lf 117110136283283) (lf 977398781112287384) (lf 3211615) (lf 117110136283283)) (node (lf 2617548835) (lf 61029808365607) (lf 2617548835) (lf 2617548835)) (node (lf 846777897163571348) (lf 679987) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15906513101) (lf 17249050849) (lf 15906513101) (lf 15906513101))) (node (node (lf 118208171548823) (lf 105180088500219139439820828) (lf 3482023) (lf 118208171548823)) (node (lf 12148056197) (lf 15638257865) (lf 12148056197) (lf 12148056197)) (node (lf 9224227824150620029082) (lf 974951) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698586323) (lf 3326223) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 13221798021) (lf 103367511432038939215052822) (lf 3408183) (lf 13221798021)) (node (lf 102815008792731) (lf 6510321753) (lf 1245208) (lf 102815008792731)) (node (lf 352293) (lf 16980484331) (lf 352293) (lf 352293)) (node (lf 125907571875973) (lf 16846119099) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 29139004497941) (lf 48933972287513) (lf 3260747) (lf 29139004497941)) (node (lf 12819095707) (lf 13134568226422340206660) (lf 12819095707) (lf 12819095707)) (node (lf 12148170915) (lf 15906709713) (lf 12148170915) (lf 12148170915)) (node (lf 8560262138234951729288) (lf 14093884496544902529118) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 99516071190661) (lf 14967070875) (lf 3514795) (lf 99516071190661)) (node (lf 11208532131) (lf 9076870068535266394310) (lf 11208532131) (lf 11208532131)) (node (lf 170427658059798) (lf 2023635) (lf 170427658059798) (lf 170427658059798)) (node (lf 15101206733) (lf 3252619) (lf 15101206733) (lf 15101206733))) (node (node (lf 5972893719) (lf 69825498701911) (lf 3539315) (lf 5972893719)) (node (lf 1368103) (lf 1908937) (lf 1368103) (lf 1368103)) (node (lf 139100906021021) (lf 16577781975) (lf 139100906021021) (lf 139100906021021)) (node (lf 1744981) (lf 3277079) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1335429) (lf 12544200348022960848916) (lf 3178785) (lf 1335429)) (node (lf 119309428007061) (lf 12913288357932669026334) (lf 3375485) (lf 119309428007061)) (node (lf 12416508069) (lf 7181459499) (lf 12416508069) (lf 12416508069)) (node (lf 140200551866527) (lf 8389615675) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 2211870) (lf 9076770979996205891734) (lf 3391803) (lf 2211870)) (node (lf 1286173) (lf 140752589668560) (lf 1736788) (lf 1286173)) (node (lf 16040452267) (lf 139104127590605) (lf 16040452267) (lf 16040452267)) (node (lf 1026937276964839556) (lf 1711436586065690716) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 46732801187861) (lf 123709622509721) (lf 3490133) (lf 46732801187861)) (node (lf 253977) (lf 1062977070778040516) (lf 253977) (lf 253977)) (node (lf 1482805) (lf 974931) (lf 1482805) (lf 1482805)) (node (lf 1794253) (lf 9445881521099734106302) (lf 1794253) (lf 1794253))) (node (node (lf 1237015) (lf 68725987057749) (lf 3506533) (lf 1237015)) (node (lf 55528894275619) (lf 1908841) (lf 55528894275619) (lf 55528894275619)) (node (lf 1396180759026647062) (lf 1859763) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1728595) (lf 3547567) (lf 1728595) (lf 1728595)))) (node (node (node (lf 2483200005) (lf 972894631594852500) (lf 3375413) (lf 2483200005)) (node (lf 972878684850667668) (lf 140202833862815) (lf 3539325) (lf 972878684850667668)) (node (lf 127554490237064) (lf 68726792478821) (lf 127554490237064) (lf 127554490237064)) (node (lf 55531042086981) (lf 17114833147) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1812127763) (lf 53332287348821) (lf 3547567) (lf 1812127763)) (node (lf 103364630364308) (lf 6913024035) (lf 1867876) (lf 103364630364308)) (node (lf 3959857203) (lf 201219084509290) (lf 3959857203) (lf 3959857203)) (node (lf 14362935495) (lf 139105000063164) (lf 14362935495) (lf 14362935495))) (node (node (lf 99516071190675) (lf 119311307448473) (lf 3424599) (lf 99516071190675)) (node (lf 794649) (lf 1892455) (lf 794649) (lf 794649)) (node (lf 1387137825643986964) (lf 1007667) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241755205) (lf 17249067261) (lf 6241755205) (lf 6241755205))) (node (node (lf 5838725143) (lf 68725718556749) (lf 3285391) (lf 5838725143)) (node (lf 12148056227) (lf 15638257893) (lf 12148056227) (lf 12148056227)) (node (lf 1414197357163462698) (lf 8523800663) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 6107619411) (lf 3244303) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 13221568645) (lf 103367511432038939215151174) (lf 3506485) (lf 13221568645)) (node (lf 1269787) (lf 1843297) (lf 3441023) (lf 1269787)) (node (lf 7181131819) (lf 7315693645) (lf 7181131819) (lf 7181131819)) (node (lf 125907840344261) (lf 17114816747) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 29138736029715) (lf 48934106505241) (lf 3490121) (lf 29138736029715)) (node (lf 2080595991) (lf 15772475619) (lf 2080595991) (lf 2080595991)) (node (lf 417827) (lf 16040911023) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 1720444884832141406) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 86321931657349) (lf 1794139) (lf 3277151) (lf 86321931657349)) (node (lf 2885984291) (lf 61029808136231) (lf 2885984291) (lf 2885984291)) (node (lf 828761849185206420) (lf 13651140118577370775602) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15906480325) (lf 3162371) (lf 15906480325) (lf 15906480325))) (node (node (lf 86871620378770) (lf 105181121531399715726917660) (lf 3359091) (lf 86871620378770)) (node (lf 15369412773) (lf 15638241481) (lf 15369412773) (lf 15369412773)) (node (lf 9224227823600260169882) (lf 974935) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14295916691) (lf 3178773) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 10268778629) (lf 122610110881991) (lf 3424567) (lf 10268778629)) (node (lf 120407194837147) (lf 123710025179345) (lf 1277980) (lf 120407194837147)) (node (lf 892971) (lf 139104127639781) (lf 892971) (lf 892971)) (node (lf 125908377247941) (lf 2072701) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 29138736029701) (lf 123709622509781) (lf 3342667) (lf 29138736029701)) (node (lf 14966579355) (lf 13134568226422340206628) (lf 14966579355) (lf 14966579355)) (node (lf 12148170899) (lf 140753462198504) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443769480) (lf 141304358887647) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 117108257235077) (lf 1126021967331868826) (lf 3375461) (lf 117108257235077)) (node (lf 11476983971) (lf 9076870068535266394278) (lf 11476983971) (lf 11476983971)) (node (lf 170432221560870) (lf 2056419) (lf 170432221560870) (lf 170432221560870)) (node (lf 15101206729) (lf 3285391) (lf 15101206729) (lf 15101206729))) (node (node (lf 119307280507017) (lf 69825498701855) (lf 3252619) (lf 119307280507017)) (node (lf 6912532515) (lf 7449976939) (lf 6912532515) (lf 6912532515)) (node (lf 139100905971869) (lf 2056315) (lf 139100905971869) (lf 139100905971869)) (node (lf 51132995625029) (lf 3195163) (lf 51132995625029) (lf 51132995625029))))) (node (node (node (node (lf 1335443) (lf 12544200349672429617172) (lf 3227943) (lf 1335443)) (node (lf 119309428007049) (lf 123710025195735) (lf 3391869) (lf 119309428007049)) (node (lf 11208532105) (lf 16040943787) (lf 11208532105) (lf 11208532105)) (node (lf 105015844126878) (lf 8523833451) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 11678236816) (lf 9076798002144061472918) (lf 3440955) (lf 11678236816)) (node (lf 10478164980977407000588) (lf 140752589619408) (lf 1753174) (lf 10478164980977407000588)) (node (lf 12819226791) (lf 1957999) (lf 12819226791) (lf 12819226791)) (node (lf 1630279) (lf 208915598770268) (lf 1630279) (lf 1630279))) (node (node (lf 46732801122309) (lf 119311441666201) (lf 3539285) (lf 46732801122309)) (node (lf 794655) (lf 1062977070778040484) (lf 794655) (lf 794655)) (node (lf 169328347856932) (lf 974899) (lf 169328347856932) (lf 169328347856932)) (node (lf 1925325) (lf 9445881521099733975230) (lf 1925325) (lf 1925325))) (node (node (lf 2080579607) (lf 53332555767837) (lf 3359079) (lf 2080579607)) (node (lf 3557072901) (lf 57731273498697) (lf 3557072901) (lf 3557072901)) (node (lf 12416622745) (lf 1728691) (lf 12416622745) (lf 12416622745)) (node (lf 5839167571) (lf 3383707) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 4630683653) (lf 117112082825364) (lf 3391797) (lf 4630683653)) (node (lf 7969822186296669536392) (lf 140202699612375) (lf 3359103) (lf 7969822186296669536392)) (node (lf 1044936279761125512) (lf 8389501035) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412128261) (lf 16980599019) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 10403111059) (lf 48934106603593) (lf 3227973) (lf 10403111059)) (node (lf 253979) (lf 15504023779) (lf 1884262) (lf 253979)) (node (lf 3557187619) (lf 16040943847) (lf 3557187619) (lf 3557187619)) (node (lf 15436677319) (lf 140754468831420) (lf 15436677319) (lf 15436677319))) (node (node (lf 117108257235091) (lf 123709622395033) (lf 3490135) (lf 117108257235091)) (node (lf 1297089471254331416) (lf 61029942616103) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 169328347742228) (lf 811091) (lf 169328347742228) (lf 169328347742228)) (node (lf 7315628109) (lf 141304359002337) (lf 7315628109) (lf 7315628109))) (node (node (lf 10256777031044749778962) (lf 68725718556701) (lf 3309935) (lf 10256777031044749778962)) (node (lf 15369281699) (lf 15638257865) (lf 15369281699) (lf 15369281699)) (node (lf 1414197357163462682) (lf 1040503) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 5839151123) (lf 3260687) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 13221601413) (lf 103367511432038939215151126) (lf 3522869) (lf 13221601413)) (node (lf 10404368998033204142098) (lf 6510338141) (lf 3506559) (lf 10404368998033204142098)) (node (lf 102266259726498) (lf 8389501005) (lf 102266259726498) (lf 102266259726498)) (node (lf 125908377215173) (lf 17114816731) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 46730922074131) (lf 53332287332425) (lf 3195211) (lf 46730922074131)) (node (lf 6375596059) (lf 15504007331) (lf 6375596059) (lf 6375596059)) (node (lf 417811) (lf 17114718383) (lf 417811) (lf 417811)) (node (lf 99135754527523827993837576) (lf 1720444884832075870) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 99516339658901) (lf 6376104027) (lf 3318163) (lf 99516339658901)) (node (lf 2886000675) (lf 108203214782563847118798918) (lf 2886000675) (lf 2886000675)) (node (lf 846776247694688404) (lf 2056439) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 13758931085) (lf 3195139) (lf 13758931085) (lf 13758931085))) (node (node (lf 1253401) (lf 1826911) (lf 3424627) (lf 1253401)) (node (lf 15369281669) (lf 1908965) (lf 15369281669) (lf 15369281669)) (node (lf 103916399665309) (lf 17114783975) (lf 103916399665309) (lf 103916399665309)) (node (lf 14698602707) (lf 3211543) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 10268844169) (lf 9076798002144061571270) (lf 3506487) (lf 10268844169)) (node (lf 102814874558611) (lf 1153045214564909264) (lf 1474612) (lf 102814874558611)) (node (lf 7315218469) (lf 16980484325) (lf 7315218469) (lf 7315218469)) (node (lf 125908377182341) (lf 1711436586065690716) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 46730922074117) (lf 119311441764553) (lf 3391829) (lf 46730922074117)) (node (lf 12819095703) (lf 13134550210374361710628) (lf 12819095703) (lf 12819095703)) (node (lf 12550824099) (lf 140753462165712) (lf 12550824099) (lf 12550824099)) (node (lf 8560262142083443753096) (lf 140204310388927) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 117110136316053) (lf 68725987057755) (lf 3391845) (lf 117110136316053)) (node (lf 12013854883) (lf 8781695141208057757862) (lf 12013854883) (lf 12013854883)) (node (lf 170432221560854) (lf 2056403) (lf 170432221560854) (lf 170432221560854)) (node (lf 14027399313) (lf 3350935) (lf 14027399313) (lf 14027399313))) (node (node (lf 119309428007063) (lf 69825364451415) (lf 3449251) (lf 119309428007063)) (node (lf 161635054706722) (lf 7315742763) (lf 161635054706722) (lf 161635054706722)) (node (lf 103916332548252) (lf 8523849851) (lf 103916332548252) (lf 103916332548252)) (node (lf 12544200349672429731908) (lf 3277083) (lf 12544200349672429731908) (lf 12544200349672429731908))))))
set_option maxRecDepth 65536 in
private def p2487063 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2225ac1970411 0x103a25bc0ed01e6 0x10640af440f8912 0x12ee0f0833e8973) (w 0x104225ec3850741 0x122421f43e187c2 0x12fe0958148887f 0x118a260c1f70451)) (q (w 0x11ce209846388e6 0xf6600083db07b1 0x941eb848307d5 0x124420c43db8002) (w 0x119e24884668833 0x121a261c1e10549 0x4b40a444878912 0xf8e1f18444898b))) (q (q (w 0x80a222c3e10915 0x4741d044c78312 0x40a265c16d0993 0x3a40a340dd81ba) (w 0x941ef83f2899b 0xfce031815687bf 0xe8a267c47506a9 0x7d410544d184de)) (q (w 0xf8c20a44d3809e 0x135e248848489ab 0x11d61aa83a308ea 0x105a26cc3390549) (w 0x11fc22644db87ca 0x107623f841c889b 0x3e400444dd892a 0xbc03a40f981e2)))) (q (q (q (w 0x4ec004402f8172 0xb7205cc13d00eb 0x123a26fc2af05da 0xf9421044e18922) (w 0xfac24184368843 0x43a271c0250386 0x139617c816701ea 0x1182273c247094d)) (q (w 0x13c004446188fe 0x13ae12684a489d3 0x12aa276c1dd054d 0x59c24f44ef849e) (w 0xfdc24183fc89e3 0xa2c1bc822287ef 0x13ce0f3820287fb 0xd8c15984e90419))) (q (q (w 0x13d60f9820a89d3 0x54227bc13302b9 0x3bc00440ed81da 0x117e244845e82a3) (w 0xafa1f2c3e50805 0x65c164440388e6 0xdfc18983a089f3 0x13f61c683a889f7)) (q (w 0xb1a27fc1d50751 0xabc1624501863e 0x50409f80088a07 0x141602c849c827f) (w 0x44a283c4d50405 0x121206dc11101b6 0x722284c3b509c2 0x9ec1da450b8722))))) (q (q (q (q (w 0x143e0f8820a8a1b 0xde41e3451180b2 0x61401345138516 0x10dc0e141838306) (w 0x145e15982c68a2b 0x14660f482610409 0x57a28dc34d0745 0x11fc220451d86de)) (q (w 0x5b228fc48b0883 0xd0c1db45218716 0xd4c10143b78772 0xee6020823b0292) (w 0x2f605e825b0525 0xeac18d83230a15 0x11fc245425b875e 0x142e22283a08527))) (q (q (w 0xf6a291c37f0741 0x57c0ae806b01fa 0x149e09681468a4b 0xeca294c05d0419) (w 0x124420642cf859e 0x3bc163448f891e 0x135e26b84228a57 0x14b614381f7043d)) (q (w 0x14be19782b505b5 0x14c607b819f0591 0xe44299c19d0391 0x14de1048535871e) (w 0xabc0cb82eb0591 0x14ee0f9820e8a73 0xfd229bc35f0a6d 0x402483d50902)))) (q (q (q (w 0xf5624884488093 0xe821fac041029d 0xbac17044498a12 0xbae157837b0356) (w 0xb240ea80150341 0x14aa00ac10f058e 0xb22284c2af05da 0xd741d4452b8336)) (q (w 0x70c1ee843a8a7b 0xd0221dc45107bb 0x104101453f85f6 0x150e17682c68a83) (w 0x12ca2a2c18b09e5 0xaac15d4547871a 0x10e621c81c28a93 0xf9c1ba80690971))) (q (q (w 0x12e602c817e87cf 0x57a1f5c3eb0049 0x8022a5c06906ea 0xd4c100454d8a3e) (w 0x15260c585488a9f 0x8022a8c12b028d 0x99410045538696 0x155e28f83a28aab)) (q (w 0x80221ec43d0385 0x156e0a4855989aa 0xea2254c3750951 0xccc16d455d8646) (w 0x11f4217455f86ee 0x15861bf83b4885f 0x7b60f682790429 0x46213cc0f7058d)))))) (q (q (q (q (q (w 0x9dc1114119860e 0xa4c1d1430780ca 0x10460a482938822 0x8622b1c2f50589) (w 0xd2c0ff456583ce 0xf2c1ab83c88acf 0xf2e03280888793 0x88a149c37f0525)) (q (w 0x105c0a4456980e2 0xfba20bc42d0256 0xdfc1d143ef88da 0x8841ad822688db) (w 0x89e02284108443 0x941f484810809 0xa0413f84e287d3 0x37e06f836884ff))) (q (q (w 0xe8a140c0210125 0x11140a744058a9a 0x153c0a444118746 0x10dc241846a8903) (w 0x133a0e1c1c30656 0x90c14f44378922 0xb72235c28b03ba 0x124421144cf86ba)) (q (w 0x10a621684288847 0x89a000c3d70001 0xfbc012422784de 0x85a1f7c3fb07af) (w 0xb6a216c1e700d2 0xe8a248c37b0356 0x49408c454d8aa6 0x37609180dc8233)))) (q (q (q (w 0x1472272c02109c9 0x7cc12e451d8266 0x10b6118842c8a9f 0x92292c3710a49) (w 0xfc401243ed87da 0xfc623b8354804b 0xd5223bc47b06a9 0x116c21a435588f2)) (q (w 0x113e22d844e886b 0xfc2212c4890849 0x120c00043f188fe 0x116e24185148003) (w 0x101a1fcc47d07f1 0x115c012440788fa 0x10062158400804b 0x153a205c42b0815))) (q (q (w 0xdd4216442b8722 0xb7c1ac82e2885b 0xb8e095815c85bf 0x83a22bc12b02bd) (w 0x4c41ec447986ce 0xdec0d7412f825e 0x97223dc2210446 0x103c20d447d8736)) (q (w 0x11fe09584570292 0x19404581090119 0xd02084c0fb02c2 0x42a0b0c1e107a2) (w 0x82a040c10d0102 0xdbc0ae448386be 0xb1c0ea81a08913 0xfdc03745158592))))) (q (q (q (q (w 0x7dc0e443f7812e 0x1440a942238446 0xd8c16d454f827a 0x15ae237832a8aa7) (w 0x154a2b6c303004a 0xef61108225077a 0x222a9c0410291 0x802028c06100a2)) (q (w 0x1940ad406183d6 0xdb61b6850c8adf 0xdb2286c18b057d 0xc740e445718716) (w 0x117c2194573864a 0x15d60be83aa8867 0xc761c7831d0759 0xed21c7c1950ac5))) (q (q (w 0xed213ec38b04fa 0x10426245638166 0x7a412b8200898b 0x114413a45778506) (w 0x734101427587ba 0xf7622d81cd8402 0xea2228c1db0549 0xacc004445b863e)) (q (w 0x2d605a816e8af3 0x138a139c43b04e5 0xe541e1443b85fa 0x2bc0b7457b8662) (w 0x15f60f58202815f 0x15fe245844103fd 0x13ca2c0c4870745 0x113c20f44f38462)))) (q (q (q (w 0x9842bf83a28b07 0x100421e457f83d2 0x5b40b782ff012e 0x7fa04bc16f005a) (w 0xb5a17fc2bb069e 0xd8c10642d7864e 0x16160cb82c90803 0x161e09a81370001)) (q (w 0x68a2c4c34d0765 0x164105458b8032 0x6fe0ee81be8b1b 0xee6207843f0771) (w 0x160e2a585830859 0x5220a5c0eb0295 0x934106458f89aa 0x140617b85008b23))) (q (q (w 0x164e032827708f5 0x103216bc2d70785 0x10423f4595886e 0x85c1a5836c8b2f) (w 0x16661a782c0842f 0x138a0ccc1990a51 0x79c10a43898712 0xe1e1c383888b37)) (q (w 0x10742278495042d 0xc940d04217883e 0xc9615982c9058e 0xd761d6835d058d) (w 0xe260a480330415 0xe8c2a9834b0ab1 0x120220fc0410a36 0x123424584db0882))))))) (q (q (q (q (q (q (w 0x52220fc041083e 0xfb4000812f006a 0xf4097448187d6 0xb5a28dc14f028e) (w 0x121c22542d784ee 0x73c12f84388ab3 0xe8a2cec3a30742 0x168612f859f8706)) (q (w 0xe0c0f685590745 0xaec21981b483db 0x156602c82108867 0xde01b803f0001) (w 0x159201fc0630415 0x168e1b980690352 0xef22d2c3530431 0x38416443bd8356))) (q (q (w 0x73c17e82728b4f 0xe8c2b083b304ae 0xec24384950a46 0x152c23f841b083a) (w 0x4ac1b7837f00d2 0xe0418783a08077 0xa2c1e883c2839f 0xcbc15a82dc84af)) (q (w 0xcbc15a84908b53 0xcbe19183ac856b 0x167a248c2e90a05 0xc341d0426384c6) (w 0x924276430d8702 0xc8c18d81c889db 0x167e07b81508a07 0xf841f1848b0a99)))) (q (q (q (w 0x9941d1454d882a 0xa241cb83c68b57 0x5b406a83da8b5b 0x16be010811281ab) (w 0x16c610580530011 0x6922d9c32705bd 0x5dc0a941a583aa 0x3b609d80ec83ab)) (q (w 0x6d22dac0f70225 0x4c08841b58352 0xd9c0aa40138216 0xf0a085c1f5096e) (w 0x157c19981ad043a 0x536074814c8223 0x122c220846105fd 0x113c23242ff874a))) (q (q (w 0xd56227835486cf 0xb721d2c0bd0451 0xb1a232c2b70202 0xb9c15e435986b2) (w 0x7c4253455f8556 0x99420f45b7894a 0x11141d342398472 0x16c0798154888b)) (q (w 0x152c21084768b73 0x16ee12781be88ef 0xad2248c31f0921 0xc841c742b585de) (w 0x150e1578542871f 0x152212bc37904ad 0xe0c2bf454985ce 0x168e11785a28aff))))) (q (q (q (q (w 0xc921dec3770779 0xddc0884005800a 0x1214270836c8223 0xc96132837f0746) (w 0x11f22dec3630589 0xdbc22b447d8142 0x17061cc84a08b7f 0x722067c3e9019d)) (q (w 0x7521f4c3210632 0x7e42b441d580ae 0x170e18c82c68ad3 0xbfe189818b05fd) (w 0x16f22e2c0e7025d 0x74c19e45bd85ea 0x67c23c41d3867e 0x17261e884aa8b8f))) (q (q (w 0x4ac2a545cb8966 0x173e1bf836c8b9b 0x126a2e8c3930755 0xc1c1da45d38082) (w 0xc1e20c84e10b7e 0x56e0b1834702b5 0x12220b1c12b0911 0x5ec1d744898266)) (q (w 0x17561af8228875f 0x147e0ff851f073d 0x165a2ebc1a90429 0x9ec10b45d980d2) (w 0x176e0c58540842f 0x8422d3c1890b4d 0x66c00445dd832e 0xc2c1d784a08337)))) (q (q (q (w 0x17860fb847c8bbf 0x51a11fc23f0969 0x118c15d42938526 0x82c27f858a8577) (w 0x6410544ff8412 0x5ec2e840198412 0xc4618882728413 0xb1a11fc1f1047d)) (q (w 0x176a2c5c3630616 0xcdc01345d18476 0x178e1b784b28bb7 0x83a2f2c373095d) (w 0x7220cec1c9033a 0x95a2f3c39703b6 0x33425545e98666 0x17b629982c88bd7))) (q (q (w 0xb022f7c3cd0755 0xc840e445f188e6 0x1334189850a8be7 0xbc426782568a17) (w 0xf3c1e144cf8666 0xe542f345f5871a 0x172c12b85e7854a 0x17ac145829506de)) (q (w 0x12cc1ba84a70666 0x16ca2f2c5e506de 0x11b22d9c0fb034e 0x141410545f7890e) (w 0x12a2135c26b0bf3 0x8dc0ff44a986de 0x7fa2fdc3450316 0x31c06a45a78b4e)))))) (q (q (q (q (q (w 0x9942ab85fa81ab 0x90413545578686 0x84c13284a50b6e 0x16ae1a185aa8bf7) (w 0x17f624e82410a21 0x6ec08080710335 0x6ac01082eb077a 0x178a0cdc2ed048e)) (q (w 0x15bc23d42eb879a 0xc640e4828f03ee 0x154407085430642 0x137c20c84db01f6) (w 0xe8c1998485091a 0xd0c1a3836b0bf6 0x12bc1ba84a70336 0x178c2f2849b06e6))) (q (q (w 0xec42e582eb0962 0x169c2a8419b8bc6 0x123424584db0882 0x129425582650b56) (w 0x66c1158241048a 0x129c2f2849b068a 0x12bc17682af06ea 0x66e17584b106e6)) (q (w 0xd0c1a3850b0961 0x66e175819b095a 0xa3c175c50309f9 0x12bc1b583330786) (w 0x66c1ba84a706e6 0xf0a18cc5e3071a 0x150a1a2c397051e 0x136c2a880e107d2)))) (q (q (q (w 0xd0c2fd83a3091a 0xccc1a285e50936 0x129c0cd8373095e 0xef61b585e306ea) (w 0xfa624684db0999 0x16ac25285b704d5 0x12b41f483430746 0x179424d8347077a)) (q (w 0xc6618c84b106ea 0xe540e481db053d 0xa2c1998257068a 0x178c1b583190956) (w 0xdd42538373095e 0xe3425843198336 0xabc17483bd0222 0x66c1b984af0bc6))) (q (q (w 0xc6412284ab048e 0x179424d8375094e 0x155c17584b08223 0xccc1a28111095a) (w 0xdcc25785e306d6 0x128c12084a50336 0xc6412284ab048e 0x179424d8375094e)) (q (w 0x66e022849c8223 0x14a2174c1d30391 0x2d404b42eb833e 0x13402d8008812f) (w 0xc6613d859a816b 0xeb21a1c0c307d9 0x16542934347863e 0x7bc015821886d7))))) (q (q (q (q (w 0xef61f8842683df 0x6e60cb82f50371 0x6ea1b5c12d06d5 0xfa6010819705f2) (w 0xbdc0aa805b0a29 0x8b4252442781ea 0x14a6074814e8a17 0x3600680d30091)) (q (w 0x34e0fc83a50061 0xb7a1d2c4e70945 0x3fa2abc32701f6 0xd2415d456f880e) (w 0x28405642bb8886 0xd7c1c8819c8b2b 0x12fa0cec347063a 0x140c1d6431d808a))) (q (q (w 0x16ae0f5855a8b4f 0xdfc2b085810925 0xc642d983b68b03 0x4e40ea45b385c6) (w 0x1ce039822083ab 0x1ba030c03900c1 0x16ca110c1e703d6 0x8b420c83d509c2)) (q (w 0x85e10b84568b67 0x13840af85930ac1 0x5f40ce45938832 0x169e0f985a68bc7) (w 0x16360be858d06be 0x82a2f2c1f30a05 0x75c01145a78b4e 0xa5c1c383b48047)))) (q (q (q (w 0x23c010847a83af 0x59c02681f900e2 0x16560bd8594811f 0x3bc03780290011) (w 0x4341fc80f70bf7 0x58c06380fb07da 0x17fe20684190b7e 0x2f400480170155)) (q (w 0xd8c1b2822901a6 0xd6416382cb000a 0x384022849d000b 0xbdc2ff8551097e) (w 0xb340d78213063e 0xecc14b8566802f 0xc9c27083e3076e 0x154426f840d082a))) (q (q (w 0xdec07081050312 0xc7c25785430922 0x214043807f002e 0x5e123822b00ee) (w 0xfb400283f90bf5 0x16fc06580c7093a 0x1064041807d003a 0x84c03b840d0bfe)) (q (w 0xb340d782f7063e 0x109406a407f848e 0xe2c09581630836 0x43c03e80048107) (w 0x5ec250808301f6 0xe4070849d06ba 0x15440198045008e 0xb340d7807f097e)))))))) (q (q (q (q (q (q (q (w 0xbdc18f8017048e 0x5e1f7806e800b 0x10642df807d818e 0xa42a8840d00ff) (w 0x142413c800901c2 0x1425782af0a86 0x84c03b831f05ee 0x88401c8202800b)) (q (w 0x31c1eb83fb00de 0x105420c83e30b7e 0x3a40c58551081a 0x8ac03b8005095a) (w 0x1612384a30426 0xedc014c2d5095d 0x13842d981630632 0x1be13d841907aa))) (q (q (w 0x154402380e307b5 0xa2041c40d097e 0x58c18c83b705e6 0x10641ea84e100de) (w 0x85c036806b0106 0x1412884e704f6 0x39c02440058456 0x14252402981c6)) (q (w 0x21617b835c800b 0x21e293848f0ae1 0x5a05ec0390af9 0xfbc11040178056) (w 0x56200bc0170402 0x5f402b854f096e 0x416065849c81a7 0x13c424f80d381a6)))) (q (q (q (w 0x4f425b4005800a 0x3b405a815902a6 0x11c0a540ed82ce 0x52e01c85aa821f) (w 0x20a03fc12b00fe 0x4ac0a5807f018e 0x214070855080ff 0xe441838573081a)) (q (w 0xd1c1af835706fa 0x1840e681d6810b 0x31c03e803903d6 0x106427083e30b7e) (w 0x3a42a8840d082a 0x1861098085095a 0x2161c580d50a4d 0x11c0c88507021d))) (q (q (w 0x1403b806081ab 0x1544070810c800b 0x8403b82f90bfe 0x10640b180fb0946) (w 0x8140c6838680c3 0xa6401c81eb076a 0x10541f180c700fa 0x18425680e90aa2)) (q (w 0x1dc20c84e10b7e 0xe40414061846e 0x1f620684bf018e 0x9641fb406180c2) (w 0x5bc13e83b5005a 0x106421184e10b7e 0x182016c38b0256 0x1610980050536))))) (q (q (q (q (w 0xb54030c2f1095d 0x1bc0b18319076e 0x20c20c83d509c2 0x1be036822d04f6) (w 0x129c116821700d6 0x5c0af4005800a 0x16002849e802f 0x52c03f806f042d)) (q (w 0xdb4016406f8256 0x12841c5807d09c2 0x1bc133849d02f6 0x1284016807c80df) (w 0x8b4065810502f6 0x127c002807700de 0x140b380d2800b 0x10a40424005894a))) (q (q (w 0x21c24c80eb09b6 0xa642b0402d8ae2 0x994236848509c2 0x16640ff406f8962) (w 0x7fa03ec4610882 0xd4c2c38555001e 0x121420c801707d6 0x11b4063848b0882)) (q (w 0x1f4245400f84ca 0x1f6030833e802f 0x12c41928077001d 0x16252800500de) (w 0x140a007c02b0019 0xe4c1d6802b8b2a 0x1bc01684a080df 0x127402c819d095a)))) (q (q (q (w 0x129c10b806b0256 0xb611580050482 0x38c24c8049082d 0x12842b8808701ce) (w 0x85c035802d02f6 0x90425380cb093a 0x1dc00281fb0456 0x1262888104805b)) (q (w 0x2ac00e801f0045 0x10a40b780950116 0x12841c585710932 0x156424185a702f6) (w 0x194065849d00b2 0x1402484a7042e 0x12fa011c02d0256 0x3e0b185bf001e))) (q (q (w 0x12601680490009 0x12b425080e9010d 0x120c2d3819702f6 0x32c24e80590ab2) (w 0x12425382330946 0x8e002802d0046 0xd8423c832f0345 0x8c24f402d81e6)) (q (w 0x56401681528047 0x1640b385e302fa 0x1274002824d0046 0x1634082402d8196) (w 0x8e002802d0046 0x15440a4800d02c5 0x126403584db0842 0x129c06585cf042e)))))) (q (q (q (q (q (w 0x7ec03b812b0962 0x3624f82410456 0x8c00680cb0bf1 0x1542006c00503e2) (w 0x126426d8421001e 0x12c425380cb0b9e 0x3424f81fb00ee 0x143a006c023000a)) (q (w 0xb602f800f8482 0x167406b81a90add 0x73c29081650436 0x12842918133012e) (w 0x10842148487089e 0x125c134825f03aa 0x160424e84990926 0x128c13d80cb0b9e))) (q (q (w 0xdfc1158167094e 0x1be17684ae8093 0x12612680490961 0x173c13585f70925) (w 0x59c02f84a70216 0x3401680490962 0x1625580050046 0x36079801d0225)) (q (w 0x8e09e804d02a9 0x2c42b184dd0b7d 0xb3c0b1402d819e 0xeca024c41909c2) (w 0x138421b816305a6 0xb2026c12b0832 0xb61bf812b044e 0x81203bc5870a49)))) (q (q (q (w 0x12ca03fc18f0086 0x100c2a84005800a 0xe42c780bc8107 0x21e02e84e8810b) (w 0x25e26683130889 0x52a055c0c709c5 0x17ac24d40bd8262 0x79c21b40d3800a)) (q (w 0x154c2e283f4820b 0x44e0e784e2821f 0x4f606680050935 0xe7a0a5c0cd0935) (w 0x4f200bc18b002e 0x3c428b413d8762 0x4f609e84aa82a7 0x109424384c90a41))) (q (q (w 0x9841d1418d86fe 0xc7c29e8500831f 0x79c11785d6833b 0x2d41598426839b) (w 0x96a0ebc0f502aa 0xf4c1c584a102f2 0xadc2dc800883d7 0x80e136827e8403)) (q (w 0xbdc18f853d0589 0x76c1a0421787a6 0x14f410dc2790342 0x12b41e9831f042e) (w 0x12bc0d982e505ce 0x122c2308548844f 0xafa128c4fb0626 0x16ba08fc549023e))))) (q (q (q (q (w 0x6941a0426785f6 0xf4c2dd826701e6 0x3ce01082fb03ba 0x24a0cec3d30339) (w 0x47c0b641a580ae 0x62c155842508be 0x9ae07a819c823f 0x154c28c8011025d)) (q (w 0x123424584db0882 0x104402082610746 0x3fa008c04104c2 0x9e60b680d781ae) (w 0x33a13dc0c507d9 0xc2c29140b38166 0xecc17e820284fb 0x1254291846d0ac2))) (q (q (w 0x168c225844d090e 0x4d407f420386fe 0x1064203854b02b6 0x1a427d848507da) (w 0x110424584fa81ff 0xa6606283ea852f 0x151207fc0c501fd 0xa6e11784bf09aa)) (q (w 0xecc0fe82d5036d 0x134024843502c6 0x105403c841909c2 0x107c25f8597081a) (w 0x12611d804106fe 0x13612780210349 0x1e601c81310291 0xb8a0a4c3790689)))) (q (q (q (w 0x44422b41a58222 0x7f61c685ee836f 0x7320ccc24d0331 0x4442cb41cd86e2) (w 0xb4e088847e859f 0x133a171c3750bb1 0x4c404242ed86f2 0x4c61e9825a810b)) (q (w 0x7b212dc11106d5 0xdd423b41ed84be 0x47e173811e85e7 0xea006c1670019) (w 0x59c100403b85c6 0xe2c13c84888403 0xd340af42798266 0x2c606780b10ac6))) (q (q (w 0x152a17ec36f0279 0xdbc20c84e10b12 0x9440eb84ac860f 0x1dc03f827e8633) (w 0x128a03bc3eb03ce 0x12dc133807f8632 0x1dc2538245011e 0xecc1da832904ee)) (q (w 0x122c20c84e10882 0x9bc26880c3090a 0xdfc24d813d03f6 0x23e0ea849c80ef) (w 0x4e424d84af00ee 0x81400580a683ab 0x4dc2c380990086 0xc0414181e708ea))))))) (q (q (q (q (q (q (w 0xffc237832b0382 0xf5c01283eb08aa 0xf9422083b3076a 0x1214246848b09c2) (w 0xa5413784d10186 0xb34047837f027a 0x59c0b5849b03aa 0x1472005c49b093e)) (q (w 0x106405a801d0796 0x1dc242813b0172 0x10e1bf849b09a2 0x3203bc1fb00fd) (w 0x2e4256807f85ee 0x134251807704a2 0x127c09e8043093a 0x10e00584a10936))) (q (q (w 0x1384290856d0765 0x134406184850846 0x2ba03bc13306fe 0x13ec24280cf0846) (w 0x3405c81d7095a 0x1dc24e82f1009a 0xa540fd8043095e 0xdfc24d849f027a)) (q (w 0x59c00584a10266 0xafa005c49b093e 0x10dc22e85490242 0x158c1a183f90442) (w 0x62c20d84930a3a 0x128c155811f05ce 0x7ec13580f3095a 0x5f424e81eb0936)))) (q (q (q (w 0x4c40bc84a10266 0x102c238400d827a 0xecc18182790656 0x106421184e10a42) (w 0x79c1de40438266 0xc0c18082830a42 0xecc1da832b0382 0x10842148278809b)) (q (w 0x11c4204804d0932 0x30c1ef802508b2 0x5f424e81eb052a 0x4c40bc84a10266) (w 0x59c006404d827a 0x127c00584b1009a 0x82a005c36f0936 0x92c006c05f0216))) (q (q (w 0x12941b783b1000a 0x2e24d81450016 0xf4c28184830751 0x59c24d404d89ea) (w 0x3842c5400b8016 0x12142a883890a46 0xeba03bc12b081a 0xcc022849d0056)) (q (w 0xf4c293814f0942 0x23e1c5825a8057 0xb2041c0e90105 0xec424d8005052a) (w 0x1294005849f0222 0x89c0c58082805b 0x129412780838946 0x1204cc111000a))))) (q (q (q (q (w 0x129416682ab0106 0x2c24f849b0222 0xc2c1a040838762 0x154420984630582) (w 0x7740df818901d2 0x264041802105f6 0xaac01684b107a6 0xec424d8005059a)) (q (w 0x12b4005849f0222 0x2661e982a68107 0x122c1d9830d0385 0xf84130826d09c2) (w 0x4ac2a88293081a 0x3a4053c37f0222 0x12b4005849f0962 0x177a057c4a50106))) (q (q (w 0xf4c25682c1011e 0x2bc015841308c6 0x4441d88005094a 0x23e005849f0936) (w 0xd5c13b84d90751 0xaa41a482e10776 0x114193849d011e 0x6b40f3829b05be)) (q (w 0x12bc1788245094e 0x12b4251818b07a6 0x10640d280fb09c2 0x20c057802b081a) (w 0x129424d83b1000a 0x33e005849f0222 0x79c14d808f0335 0x129425684a30316)))) (q (q (q (w 0x74a047c00b093e 0xa1c1dd81c9064e 0x7941a5847b04ee 0x10dc1be83a881e7) (w 0x129c1bd85a901e6 0xbc4160830b011e 0x128c0c583d3095e 0x118c270812b095a)) (q (w 0x1940d280fb0826 0x103420c80830b7e 0x1425280af0056 0x127c24d81110762) (w 0xea2047c0cf0016 0xb8404c83570672 0x3ce1e981ad05be 0xc9c1dd82770545))) (q (q (w 0xd24079837b05ba 0x3ec067808f0552 0x103420c84e1034a 0xf4c25782f10056) (w 0x142528083015e 0x2c24f81110762 0x127c25680e90936 0x77404c402b8016)) (q (w 0x14057802b049e 0x127c08883b10936 0x124c058402b8016 0x85a041c1110836) (w 0xc7c29e82f70436 0xec424d800507a6 0xac005849f0222 0xd02047c02d0962)))))) (q (q (q (q (q (w 0xc7c04782f503ba 0xec424d800507a6 0xac005849f0222 0x842015c02d0962) (w 0x9c421d402d80ba 0xecc29180c304c6 0x103c270848b0106 0x1544149840d07c2)) (q (w 0xa54258837f0256 0x4441d8849b000a 0xea2041c00b093e 0x23e1e984ff0bca) (w 0x116a016c19f0059 0x12e4098409987a6 0x36a057c24b009a 0xe4c0bf40b185f6))) (q (q (w 0x134098808f00b2 0x2641c980ae809b 0x20c125804c80b3 0xac08883b1000a) (w 0x136005849f0936 0xb400480ef0339 0x14015824b09a6 0x127c08883b10936)) (q (w 0x13b2047c0830016 0x23c02680af87a6 0xec4002802b0106 0x126c005849f0222) (w 0x127c07484ac809b 0x23e026800b0107 0xb601684d30011 0xbe427c80870b09)))) (q (q (q (w 0xac42e14087832e 0x127c07d81628187 0x121420c80810016 0xc2c0f985230416) (w 0xacc16482c70a66 0x23c17b80c3005a 0xec4002802b0496 0x126c005849f0222)) (q (w 0xb6258804d01c2 0x13401680590105 0x126c08880050056 0x2e1d8800b093e) (w 0x1064183855702b5 0x642d8402b80d2 0xb62d2854a8033 0x12341f684db0a35))) (q (q (w 0xf54016404d89f6 0xb12016c0690832 0x5dc1f940598642 0x20e28d827a8103) (w 0x13607480c50099 0x157c25280e107e5 0x122c230831304a2 0x704141408f89f6)) (q (w 0x115404780ff0656 0x15841d9817708de 0x138424e802507ae 0x13ec24280c9018a) (w 0x4e41b7800b06fe 0x23e14a84b1095a 0xa5c2b084530aed 0x3ac07284930002))))) (q (q (q (q (w 0x29c1dc808500ce 0x62c02482cf0082 0x12601d836f0476 0x3ac07280c50901) (w 0x8f42c9840d0aa2 0x129c02484a50b6e 0x23c24f803b0256 0x12b4251800b06de)) (q (w 0x1272024c2950962 0xfe01f80678192 0x944021848509f5 0x12c4251836f06fe) (w 0x158412c83108087 0xc34291846d0192 0x1094243849502de 0x2161bf841b083a))) (q (q (w 0x16dc01fc23d007d 0x4cc042854b094e 0x1294026849f06de 0xa5402484a10086) (w 0x17ac25684b10016 0x7a420240438016 0xc3c21e404984c2 0x121413e404d862e)) (q (w 0xbdc257802b0a86 0x127c07a836f0406 0x2c25880cd0076 0xac0d484ae810b) (w 0xae11a836f005a 0x14ca040c1390101 0xc5c13982cb04aa 0x11b40e780c90616)))) (q (q (q (w 0x30c01584850a46 0xec24f80f505ee 0x214252800b019a 0x10c25184a7035a) (w 0xc84165402b8962 0x15fc0e481890077 0xa0c224408584aa 0xf5c1ef8455009a)) (q (w 0x1361bf80cd018a 0xdbc07a80c3010a 0x132042c2f70016 0x21424f841f04c2) (w 0xdbc00584b10476 0x33401f84aa811f 0xbc12e403f8016 0x16dc01f402f8452))) (q (q (w 0x128c109808f094a 0x1da01fc0430056 0x1de095836f0b26 0xbdc03b823d0bd5) (w 0x12942db803f093e 0x12c402184a3011e 0xae01582130016 0x12da01fc1410011)) (q (w 0x18c04080ad013e 0x4c40be80668087 0xbf4031c02b0016 0x2c0bd806680ef) (w 0xac09880818056 0x942af856a811f 0x5b41d98115023a 0x104c21184e108c6))))))))) (q (q (q (q (q (q (q (q (w 0x3a429380c5081a 0x4b41c5800b0946 0x149c1f3840c804b 0x127c250812d01d2) (w 0x1dc04784a7095a 0x2a047c2fd0016 0x2041a340a78192 0x33e047802b0726)) (q (w 0xec425480630279 0x85c1f184c680c7 0x79c2628041082a 0x129c11a802b094a) (w 0x128404784a30016 0x18e031849f019e 0x18c04c8535042d 0x334255808f0056))) (q (q (w 0xc5413a40638016 0x81c1a781e90582 0x8ec074818b0ba2 0x72c13a408f8082) (w 0x150410381a103d2 0x85c0ce81890036 0x5fc052808f095a 0x128c11d839d022a)) (q (w 0xa5424f84a50082 0xf8c231816d0942 0x103420a84130846 0x12841c5812d098a) (w 0xec425280d30102 0x1dc24f81110056 0x94256401b8016 0x127c04084a10222)))) (q (q (q (w 0x14dc04c402580ee 0x9400d8063047a 0x6e00585eb0056 0xac1d8813101a5) (w 0x6c03b849f0222 0xb416a815a8037 0x3fc2428419060e 0x8c4005806909f6)) (q (w 0xec4254800b094e 0x64428c40258962 0x11d409a8587006e 0x9840f4832b0556) (w 0x11c41d9804d0382 0x122c1ef84e10882 0x13ec0628299090a 0x84c1b7800b06fe))) (q (q (w 0x129425684b1004a 0xe3c06181c8804b 0xae17a82b301e2 0xfb424684db021d) (w 0x107c13680c50226 0x12602082310092 0x134062801107d9 0x2c1bf80490222)) (q (w 0x1104279804c8023 0x9540c483a10916 0x54c01582c90616 0x55c01980510566) (w 0xdfc09c817701ea 0x12741b7801b05ea 0x212015c00b0192 0x106c28e854b00f6))))) (q (q (q (q (w 0x1284099800b031a 0x9425884a50056 0x94008849e804b 0xa82008c4b1094a) (w 0xdbc2b0827703ba 0x92427d848509c2 0x12b4258801b0022 0xc2c2de84b4804b)) (q (w 0x65c25882490a46 0xae008801b004a 0x6c40fa80f90a71 0x12d2024c23f096a) (w 0x6e2026c24906c6 0x12612481dd0092 0x136c16480e10105 0x65c015848d05ea))) (q (q (w 0x6c0088025009a 0x124012402b8016 0xac24f801b0022 0x4c2008c00b0bd6) (w 0x90c153402582fa 0x9424f82e3094e 0xf4c0ee80a7093a 0x6c005836f027a)) (q (w 0x42012c4a50022 0x4600d8025015e 0x17aa00dc3510581 0xcfa005c00b0022) (w 0x65401d401185f6 0x4bc0718146804b 0x39c0a7402b87b2 0x63a01dc02b008e)))) (q (q (q (w 0xe6425940498706 0x1460bb849c809b 0x129a031c317074d 0x9b403140778a26) (w 0xf1414685da80f7 0x1142040c3d1078e 0x12aa041c3d10516 0x722042c49f0472)) (q (w 0xe541cb84a70106 0x23e19881c88107 0x13f2052c17d03f9 0x2c25940a78646) (w 0x33e28984aa815f 0x34e03d80490225 0x33e06680cf094d 0x2c06780cd0b95))) (q (q (w 0x129c14584c2819f 0x172a06dc1830bd6 0x17ac14a80e38016 0x170425080cf01b6) (w 0x6bc26081c8819f 0x11ac2f4833108a2 0x2fc1bc828b0786 0xa2c1e18129030e)) (q (w 0x5ac25380db86f2 0x33e04180cf00ee 0x12aa072c4510391 0x33407180cd019e) (w 0x4942618026819f 0x31406940e78792 0x39a069c44b090e 0xe640b981710136)))))) (q (q (q (q (q (w 0x60c13b84c28137 0x34c21682770136 0x12842e58139093a 0x26e06684ab0016) (w 0x314182826d09c5 0x121c0b680490746 0x152c179841b084a 0x79c04d83850266)) (q (w 0xdc1ee409b819e 0xc1406c828508a6 0x5bc0b68259016e 0xbcc20d8425087e) (w 0x12c201bc5830a96 0x20c03b409b8136 0x334255800b0b96 0x20e1ca80e480ef))) (q (q (w 0xa2c03b85e701b5 0x12ac00585cb094e 0x8c401b40b7819a 0x4cc06680b703ce) (w 0x12740bb84a1070a 0xde04d84b10016 0xe642f0808f04ad 0x175406d408f8516)) (q (w 0x127c167807700ca 0xde41458451011e 0x1de0d783d10426 0x129c047c2e3093d) (w 0x17a40a480828137 0x127414580770666 0x129a03bc09b07a2 0x1dc1e8808f08d6)))) (q (q (q (w 0xf0425d4077810a 0x12c401b80768107 0xb61ba802c806f 0x127c24e80a5006d) (w 0x7dc147802e80ef 0xa2c26c85f4805f 0x2740c3408586f2 0xa3c12e8337078e)) (q (w 0xc6c0e4814903ee 0xde410484fd014e 0x51400585470136 0xf3403b8037093a) (w 0x13f201bc0c9006e 0x77c29f4077810a 0xf1c2618182810b 0xdc259408f87a2))) (q (q (w 0x8f41fe40378016 0x19403484a70b6e 0x11cc2af4069894a 0x12b418980e9099a) (w 0xbc417b84a3095e 0x17cc0b0409b85f6 0xf142d680810662 0x10e0bb80428103)) (q (w 0x23c04080830305 0xac13d40818732 0xb401a803d081a 0x12bc11a81a905a6) (w 0x2041bc8377094e 0x127c095809b00d2 0x129427684a30086 0x57a015c4ab006e))))) (q (q (q (q (w 0x444266840d0832 0xac256402d8256 0x10c24f8069005a 0x12c401b84a50956) (w 0x132a015c3b10b96 0xe1420d8425090e 0x3ec17684ae805b 0x152c0ad8373094e)) (q (w 0xdc034802d02be 0x12c401584a10266 0x3a42af402b8956 0x334015402d8626) (w 0x3a404c84ac8057 0x106c207838d0aa2 0x1dc24f84a70b9a 0x17ac1c683cf0aea))) (q (q (w 0xf60748550806b 0xae03380350055 0x126a01ac53300b1 0xc4c00b40438056) (w 0x1660ef833e802f 0x12ca033c21d0359 0x14c40a8402b8056 0x892034c08705f2)) (q (w 0x1203bc1f900e2 0x7dc10f852d051e 0x12421c40058222 0xe82024c1cf00f6) (w 0x13f2040c16f09ae 0x9041054083879a 0x26600e85b4811f 0x12fa04dc24d07d1)))) (q (q (q (w 0xde4017409d8a9a 0x4ac022855a805f 0x29e15d81fe814b 0x6c205bc2cd035d) (w 0xabc25740c5859a 0x33619984ae8193 0x12ba067c2db095d 0xb7c25740d385ba)) (q (w 0x36e166810281b3 0x12ba06ec2cd01b9 0xdec25740e585de 0x3ae1bb84ae81cf) (w 0x12ba078c2b7095d 0x6ac25740f3866a 0x40608084ae81ff 0x12ba081c2b5095d))) (q (q (w 0x1194257410f8402 0x45629784ae8227 0x4760f880e706d1 0xdc42b283670a91) (w 0x934034411f8352 0x48603080d880d3 0x832092c0cd0785 0x31400481f1009e)) (q (w 0x21c04d80ef01ee 0xbe42954087832e 0x65c12684e88137 0x4c61e680ae825f) (w 0x12aa09ac2490955 0xf4c2554137879e 0x4ee12584aa8273 0x12aa09ec1db0955))))))) (q (q (q (q (q (q (w 0xa2425541418516 0x52614684aa828f 0x12aa0a7c1dd0955 0xa74255415183c2) (w 0x55e12284aa82a7 0x12aa0adc2870955 0xa8c2554161853e 0x5ae15284aa82c7)) (q (w 0x21a0b7c29503c5 0x71401a4087849a 0x2061c28080806b 0x7220b8c1410785) (w 0x5ce0de81bb03a2 0x5de1bc81410af5 0x8a0bdc13d02c1 0x2c2a3418d81ea))) (q (q (w 0x6462e984a4831f 0x17b2092c0eb0249 0x11cc01641958186 0x66e0a88160805b) (w 0x520cec14f0379 0x32407a806f09ca 0x63e0c7845a802b 0x2620cfc1470249)) (q (w 0xea04cc06f02ce 0x59c0c6403b80f2 0x63618983a680f3 0x68610781350345) (w 0xc00380530032 0x1e07b809a8007 0x94a00cc4ef0501 0x14e0b58163029e)))) (q (q (q (w 0x12204dc15702c5 0x24201dc4870076 0x1432048c02109de 0x67207bc2ab05ce) (w 0x67617d802109de 0xfb20bbc5c902ed 0x34a0d1c3d900da 0x45e08c81170246)) (q (w 0x73208cc22d03fd 0x6a41ea846705ae 0x9a4031412386e2 0x53c2e4816080c7) (w 0x6be0a7833e8357 0x5820d8c1410135 0xd5410a41b9829e 0xd8c0cc812e8377))) (q (q (w 0x43e1b2810e825f 0x30a0b8c37902e1 0x15c0c0419985ee 0x8dc00b418182aa) (w 0x1b6036815e802f 0x136c231801b0299 0x3a418984470886 0xd3c2f8814c8037)) (q (w 0x3a400d85d106a6 0x6e189818b0082 0x7602d801d0125 0x162020c1370751) (w 0x7d42c8405985f6 0x16e0cb8069009e 0x5ca00bc265002d 0x40c07380ff000a))))) (q (q (q (q (w 0x16123802105f6 0xea034c0f902a9 0x5c4253403b881e 0x13f2073c139071a) (w 0x5aa07cc1390636 0xc05140ff8272 0xe1d5857502f2 0x5a405480130341)) (q (w 0x9c093800302fe 0xcec1e481830176 0x10421581f30672 0x116c0a880530756) (w 0x3e40e48139071a 0x72401780ff027a 0x53c05b813d01f2 0xe3409c812501fe))) (q (q (w 0xf2419c84fc8007 0xb9c0c584328027 0x6a4256802f8556 0xefc27e80e70616) (w 0x4e41c6845b024a 0xf0c19c80828083 0x128c00984a50082 0x7640a780030276)) (q (w 0x8ac1c6813901fe 0x51c28180828007 0x51c0b140038006 0x20c00181390a06) (w 0x6a40174003815e 0x4e25684a70946 0x6e001801b0961 0x129a017c397033d)))) (q (q (q (w 0xbc0d882ab020a 0xe14096800b0966 0x126c08880030962 0x9bc05240418036) (w 0x48c1ad847d093a 0xaac25381e7045e 0x51c01781b105ce 0xc258800b0966)) (q (w 0x126c02084a10736 0x14a200dc4a30036 0x56c04d4041881a 0x20e0a380ae80a7) (w 0x12cc01782e70369 0x20c0b581d90016 0x64402984a7045e 0x7ec00d84310082))) (q (q (w 0x12ca00dc4a30316 0x58a017c00b0086 0x6c252802f0276 0x2c259814701c6) (w 0x51c27781b88037 0x10600584b301c6 0xdc25281350355 0x51c00d80410936)) (q (w 0xf200dc00b0966 0xb60ce84a3005a 0x69407d81ad0241 0x10407281ae8083) (w 0x33401e840d0832 0x10600584b301c6 0xbc001802d0961 0x722016c041018a)))))) (q (q (q (q (q (w 0x5dc0ab814102f6 0x12cc00d802f005a 0x36200dc0e30016 0xfc2016c0f3024e) (w 0x13ac0f383750266 0x82a020c4a1070a 0x12ca021c1f30276 0x71c01a40538282)) (q (w 0x20e0a384b2806b 0x16a015c00b0055 0xbd4012405b825e 0x760b3801c804b) (w 0x52051c22f023d 0xdd4036401582ce 0x2961bc84b280db 0x12ca054c3950965))) (q (q (w 0x3ac25940af872e 0x3661e684b28177 0x12ca066c0cd0965 0xcdc25940e38662) (w 0x39e14884b281cb 0x12ca075c28f0965 0x52425940f3830a 0x3fe1e284b281f3)) (q (w 0x12ca081c3c70965 0x27c24e41058786 0x286050849c813f 0x127202bc0570939) (w 0x5f424e404b8096 0x15602a849c823f 0x462056c0ad0939 0x334090411983ce)))) (q (q (q (w 0x37e07880de8247 0x2a605780a90391 0x29408240af820a 0x33407f40f180a6) (w 0x496066810481ff 0x1ce0ab80f900e5 0x3ce09480f3004d 0xeaa04dc0530135)) (q (w 0x2ec09240f9823e 0x62c05382fe823f 0x29e0f3822f0626 0x4a40c380bf0121) (w 0x29402980f10206 0x3c407981028123 0x2fe02980a5009a 0x12da039c0b700e5))) (q (q (w 0x1440ac80ad013e 0x240838022813f 0x33403081130242 0x23403280a30176) (w 0x1f200ec01d0126 0x6a40dd4023819a 0x4cc1c280230556 0x9dc0a9809f0942)) (q (w 0xdf408f407d86ea 0xc4c053851f05ce 0x236117818b03ce 0x4c05d80cd015d) (w 0x1f40b581d9027a 0x128c0d6822f003a 0x12b418980570032 0xba2009c4a703ce))))) (q (q (q (q (w 0x20c05d80cd022a 0x2340d682e505ce 0x6625381b3014e 0x67400880c50199) (w 0x9bc00c84a3029e 0x6c24f84f10026 0x4625884ad0b96 0xd84026818101d9)) (q (w 0x33403981868027 0x3c408180bf01ca 0x2940d985cb0336 0x24200cc15700a6) (w 0x128c2e5819b017e 0x13c425b80130032 0x15a4256801b093e 0x44052815700a6))) (q (q (w 0x129401b849b094a 0xd94018810e8023 0xc008401386c6 0x127c278800c8007) (w 0xc256813b0036 0x2ec07f4003805e 0x151c06c80f8801b 0x15402580088023)) (q (w 0x97c18680aa8033 0xf8404b848b04d2 0x6e24f803d0256 0x5a00ec4b101da) (w 0x4cc1c2816d0236 0x9940c684850846 0xaac06b8164802f 0x104032840706ea)))) (q (q (q (w 0x24c04483ed074a 0x12840998167018e 0x5b400b84a30042 0x1442508133070a) (w 0x122c20c8423003a 0x1294132818d090a 0x5e258801b00ae 0x59200ec057011d)) (q (w 0x33c07d801300ca 0x129c0d683750246 0x2ec03080cd003a 0x42c251811b0abe) (w 0x20404a805702ce 0x5b424584610832 0xc4c25e84850846 0x1442508133070a))) (q (q (w 0x12b4001801b01da 0x4c126820a8027 0x59c02b80170216 0x12b400184b10036) (w 0x22a009c0030296 0x48c0b78067003e 0x19407d802303a6 0x41400c81b7034a)) (q (w 0x2ec03080cd0226 0xb200bc4a301ee 0x9c285859b034e 0x16425382770182) (w 0x3340068005020a 0xbec25281110176 0x129c285859a800b 0x140c15e80eb05a2)))))))) (q (q (q (q (q (q (w 0x41413b833d0616 0x3615580d90a8e 0x1b403580d507b5 0x6dc095850b03ce) (w 0x6601e840d0832 0x39c2818085004d 0x88a00dc0d901d6 0x394071801b0aba)) (q (w 0x129c1d280a5001a 0xbec00280fd0032 0x151c25280170366 0xf5406c80e90222) (w 0x1940d2841308c6 0xf42068419036e 0x6b41558122800b 0x13d40c484eb0582))) (q (q (w 0x17f418585030a76 0x140fd85050752 0x106423181a501f6 0x36401e840d0826) (w 0x3a400985470006 0xac24d84ad093e 0xc06580130022 0x1ac0d140038016)) (q (w 0x3615c8002800b 0x3d403c807502a9 0x324037853102ce 0x127c24d800300be) (w 0x3d400140118056 0x5e17b80028027 0x64a00cc2c30005 0x3bc001400d801a)))) (q (q (q (w 0x7629880028037 0xa00fc18f0005 0xbac00140238a66 0xb628a8002804f) (w 0xa018c0c30005 0x324001403d8bba 0x12e04380028083 0xa003c0070005)) (q (w 0x1e40014015802a 0x1560ca800280a3 0xa02bc07f0005 0x167c00140598132) (w 0x16e02d800280cb 0xa033c0690005 0x171c00140698332 0xd601a800280d7))) (q (q (w 0xa012c0250005 0x36400f40038af2 0xfe01f811c80db 0x6b2037c08302c5) (w 0x16c00e8113007e 0x18402080cf005e 0x7602680bb019a 0x1540e480190611)) (q (w 0x13c2b4820d01d6 0x47406f81170286 0x2a40d6824103e2 0x18401a80cf01a6) (w 0x2ec0178041019a 0x76005801c8033 0x74017805b0031 0x460058011028a))))) (q (q (q (q (w 0x3200cc131003d 0x164004400d885e 0x4400a80510202 0x33403080d2802b) (w 0x69200ec0bb0082 0xec20d801d01f6 0x2c00884a5093e 0xdc24d80150962)) (q (w 0x4600c8011094a 0x5612685050079 0x3603d800d0091 0xa200dc01b00a9) (w 0x6c004401d83de 0x9c03b84f50006 0x2dc05281f10482 0x26008802f002a))) (q (q (w 0x73c08881ed0155 0x7425f401b80c6 0x12341ea84db0aa2 0x129c0d4801b090a) (w 0x128c08880170012 0x2c0fd8015093e 0x32c01780110056 0x8cc00784a68013)) (q (w 0xbc004804b0946 0x32c28240098022 0x19a004c02f0012 0x14402b816700ea) (w 0x1ac05c400f805e 0x17c0b3801302aa 0x12c2004c009005e 0x1002004c0090032)))) (q (q (q (w 0x4ec03480550046 0x5601780090086 0x5c00a84d300c9 0x5601780090276) (w 0x5c032806f00a9 0x17402780030276 0xbc004800b0b96 0x562528009802a)) (q (w 0x6740b080530189 0x442e5814f09de 0x11400a4019805e 0x7613780148037) (w 0x4200fc1a90021 0x22c017402385b2 0xa60238014804f 0xba01ac0390029))) (q (q (w 0x8bc00a40218042 0xe611b8014806f 0x5201ec2650029 0x1c4017403f845a) (w 0x10e07e80108083 0x42022c1e70029 0x59c0174047855a 0x12e273802e8093)) (q (w 0x52026c109005d 0x2d4017404f8a9a 0x440e6801480a7 0x16605e801480ab) (w 0x4202dc09d0029 0x36c008405d81ba 0x17e18e80148023 0xba028c051005d)))))) (q (q (q (q (w 0xac059405780ae 0xee01d80148057 0xb2030c1190029 0x3400a40098012) (w 0x5604d802e801b 0xec086841b0099 0x8424f812b0222 0x572016c2130096)) (q (w 0x31c1f580010086 0x4ac088803b0836 0xe402d802900b2 0x6251849f007a) (w 0xb40328041004d 0x4109804b0042 0xc5c0554001802e 0x16841d183a70702))) (q (q (w 0x127c25f83e10916 0x1c09f4027807a 0x1284050817506ca 0x17400884f7024e) (w 0xc40e4810d01f6 0x2a4010849f0222 0x182003c00b004a 0xf841f1848b001a)) (q (w 0x1c0708551082a 0xf40d9803b0836 0x127c013801b0052 0xe041964007894e) (w 0x10c23884750046 0x86400283df008e 0x31c01d84690896 0x4ac08884a3003e)))) (q (q (q (w 0x127c0138029007a 0x16005803f008a 0x3441ec80c707d9 0x42538005000e) (w 0x9c0198029006a 0x6258849f002e 0x1600585cb0029 0x14253802b00a9)) (q (w 0xec22580190946 0x129a002c00b093e 0x740278037002a 0x127c002801b00be) (w 0x6425185cb0962 0x2c03680010016 0x2c2002c00f0003 0x14c00180090042))) (w 0x144009801700ae 0x8049000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2487063 : (runProg 5 (evenMask 217) (s2487063,get4 s2487063 0) p2487063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h28 h30 h31 h32 h33 h58 h60 h64 h91 h110 h122 h124 h160
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u96 := (R u32 Z1606 32)
  have u24 := (R (R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u16 := (R (R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u8 := (R u24 (R u16 (R u7 Z342 7) 16) 24)
  have u80 := (R u16 Z758 16)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u32 (R u24 (R u22 Z1184 22) 24) 32)
  have u20 := (R u32 (R u24 (R u22 Z1193 22) 24) 32)
  have u56 := (R u32 (R u24 (R u22 Z1197 22) 24) 32)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2487063 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z2140 u58 58),Z3449,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z586,Z2401,Z3866,Z586⟩,⟨(R u84 Z947 84),(R u37 Z2712 37),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1550 u86 86) u96 96),(R u57 Z3110 57),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩⟩,⟨⟨(R u84 Z187 84),Z2218,Z3579,(R u84 Z187 84)⟩,⟨Z635,(R (R Z2483 u80 80) u110 110),(R (R Z4062 u60 60) u124 124),Z635⟩,⟨(R u24 (R u22 Z1089 22) 24),(R u120 Z2791 120),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R Z1760 u97 97),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z456,Z2253,Z3710,Z456⟩,⟨(R u71 Z751 71),(R Z2566 u58 58),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z1280 121),(R u120 (R Z2911 u88 88) 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u37 Z1885 37),Z3257,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z483,Z2335,Z3778,Z483⟩,⟨Z864,Z2644,Z864,Z864⟩,⟨(R (R u27 Z1365 27) u28 28),(R u121 Z2941 121),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u120 Z2057 120),Z3333,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z2164 u110 110) u122 122),Z3505,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z593 u80 80),Z2411,Z3875,(R Z593 u80 80)⟩,⟨(R u84 Z1004 84),Z2748,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1712,(R u57 Z3117 57),Z1712,Z1712⟩⟩,⟨⟨Z387,Z2222,Z3596,Z387⟩,⟨Z684,Z2488,Z4146,Z684⟩,⟨(R u71 Z1175 71),Z2817,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1773,(R (R Z3205 u110 110) u122 122),Z1773,Z1773⟩⟩,⟨⟨Z462,Z2260,Z3716,Z462⟩,⟨(R u32 (R u16 Z770 16) 32),(R Z2591 u122 122),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2923 57),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3261,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R u27 Z503 27),Z2343,Z3786,(R u27 Z503 27)⟩,⟨(R u22 Z882 22),(R u120 Z2674 120),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R u121 Z2945 121) u122 122),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u57 Z2070 57),Z3382,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2169 u110 110) u122 122),Z3566,(R u1 Z45 1)⟩,⟨(R Z597 u80 80),Z2427,Z3881,(R Z597 u80 80)⟩,⟨(R (R u84 Z1021 84) u88 88),Z2770,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1732,(R u121 Z3137 121),Z1732,Z1732⟩⟩,⟨⟨Z436,Z2227,Z3652,Z436⟩,⟨(R u16 (R u7 Z710 7) 16),(R u121 Z2519 121),(R (R Z4165 u60 60) u124 124),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u57 Z1245 57),(R u120 Z2834 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3211,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z472,(R Z2270 u124 124),Z3746,Z472⟩,⟨Z811,Z2604,Z811,Z811⟩,⟨(R Z1336 u122 122),(R u57 Z2927 57),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u101 Z1932 101),(R u120 Z3298 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z523,Z2349,Z3825,Z523⟩,⟨Z899,(R u120 (R u84 Z2680 84) 120),Z899,Z899⟩,⟨Z1495,(R u57 Z3013 57),Z1495,Z1495⟩,⟨(R u121 Z2093 121),Z3388,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2194,Z3572,(R u65 Z70 65)⟩,⟨(R Z625 u5 5),(R u16 Z2442 16),Z3886,(R Z625 u5 5)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u120 Z2780 120),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1753,(R u121 Z3144 121),Z1753,Z1753⟩⟩,⟨⟨Z450,Z2236,Z3665,Z450⟩,⟨(R u71 Z742 71),Z2541,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u121 Z1268 121),(R u120 Z2888 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1865,(R (R Z3236 u31 31) u64 64),Z1865,Z1865⟩⟩,⟨⟨Z479,(R u37 Z2291 37),Z3757,Z479⟩,⟨(R u1 Z830 1),Z2620,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1340 u122 122),(R u121 Z2936 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2011,Z3321,Z2011,Z2011⟩⟩,⟨⟨(R u16 Z551 16),Z2383,Z3840,(R u16 Z551 16)⟩,⟨Z910,(R u84 Z2689 84),Z910,Z910⟩,⟨Z1533,(R u121 Z3037 121),Z1533,Z1533⟩,⟨(R u121 Z2106 121),Z3425,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2141 u58 58),Z3458,(R u65 Z21 65)⟩,⟨Z587,(R Z2404 u39 39),Z3868,Z587⟩,⟨(R (R Z969 u67 67) u91 91),(R u37 Z2716 37),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1594,(R u57 Z3111 57),Z1594,Z1594⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z2219,Z3589,(R (R Z296 u69 69) u86 86)⟩,⟨(R Z646 u69 69),(R (R Z2484 u80 80) u110 110),(R (R Z4111 u60 60) u124 124),(R Z646 u69 69)⟩,⟨(R u71 Z1167 71),(R u120 Z2793 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1761 u97 97),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨Z458,Z2254,Z3712,Z458⟩,⟨(R u32 (R u16 Z761 16) 32),Z2586,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R Z1282 u91 91),(R u57 Z2919 57),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3258,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z485,Z2339,Z3780,Z485⟩,⟨(R u22 Z869 22),Z2645,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u31 31),(R u121 Z2942 121),(R (R (R u27 Z1366 27) u28 28) u31 31),(R (R (R u27 Z1366 27) u28 28) u31 31)⟩,⟨(R Z2059 u103 103),Z3337,(R Z2059 u103 103),(R Z2059 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z2166 u110 110) u122 122),Z3506,(R u1 Z42 1)⟩,⟨(R Z594 u80 80),Z2414,Z3876,(R Z594 u80 80)⟩,⟨(R (R u84 Z1018 84) u88 88),Z2753,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1726,(R u57 Z3118 57),Z1726,Z1726⟩⟩,⟨⟨(R u1 Z389 1),Z2223,Z3613,(R u1 Z389 1)⟩,⟨(R (R Z700 u80 80) u110 110),(R u57 Z2490 57),(R (R Z4150 u60 60) u124 124),(R (R Z700 u80 80) u110 110)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2829 u23 23) u39 39) u56 56),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1799,(R (R Z3207 u110 110) u122 122),Z1799,Z1799⟩⟩,⟨⟨Z467,Z2262,Z3718,Z467⟩,⟨(R u32 (R u16 Z774 16) 32),(R Z2593 u122 122),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2924 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1905,Z3262,Z1905,Z1905⟩⟩,⟨⟨(R u27 Z509 27),Z2345,Z3820,(R u27 Z509 27)⟩,⟨Z884,Z2676,Z884,Z884⟩,⟨Z1447,Z2999,Z1447,Z1447⟩,⟨(R u57 Z2074 57),Z3384,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2170,Z3568,(R u65 Z64 65)⟩,⟨(R Z598 u80 80),(R Z2432 u103 103),Z3882,(R Z598 u80 80)⟩,⟨(R (R u84 Z1022 84) u88 88),(R u22 Z2771 22),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R Z1735 u33 33),(R u121 Z3138 121),(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z440,Z2228,Z3653,Z440⟩,⟨(R u16 (R u7 Z714 7) 16),(R u121 Z2523 121),(R (R Z4166 u60 60) u124 124),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u120 Z2837 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1818,(R (R Z3233 u31 31) u64 64),Z1818,Z1818⟩⟩,⟨⟨Z476,(R Z2273 u124 124),Z3752,Z476⟩,⟨(R u1 Z814 1),Z2607,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1337 u122 122),(R u57 Z2928 57),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u101 Z1934 101),(R u120 Z3304 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z526,Z2351,Z3830,Z526⟩,⟨(R u84 Z904 84),(R u84 Z2683 84),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1496,(R u57 (R u27 Z3014 27) 57),Z1496,Z1496⟩,⟨(R u121 Z2096 121),Z3390,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2195,Z3574,(R u65 Z71 65)⟩,⟨Z628,(R u16 Z2448 16),(R (R Z3957 u60 60) u124 124),Z628⟩,⟨(R u24 (R u22 Z1077 22) 24),(R u120 Z2781 120),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z1754,(R u121 Z3150 121),Z1754,Z1754⟩⟩,⟨⟨Z452,Z2238,Z3666,Z452⟩,⟨(R u71 Z745 71),(R Z2562 u58 58),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z1270 121),(R u120 Z2897 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1868,(R Z3237 u31 31),Z1868,Z1868⟩⟩,⟨⟨Z480,(R u101 Z2317 101),Z3763,Z480⟩,⟨(R u65 Z840 65),Z2641,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u31 31),(R u121 Z2937 121),(R (R (R u27 Z1362 27) u28 28) u31 31),(R (R (R u27 Z1362 27) u28 28) u31 31)⟩,⟨(R u120 Z2051 120),Z3322,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u16 Z553 16),Z2388,Z3841,(R u16 Z553 16)⟩,⟨Z917,(R u120 (R u84 Z2692 84) 120),Z917,Z917⟩,⟨Z1536,(R u121 Z3039 121),Z1536,Z1536⟩,⟨Z2117,Z3427,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2142 u58 58),Z3469,(R u65 Z22 65)⟩,⟨Z588,(R Z2406 u39 39),Z3873,Z588⟩,⟨(R u84 Z998 84),(R u37 Z2719 37),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1595,(R u57 Z3112 57),Z1595,Z1595⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23) u39 39),Z2220,Z3591,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23) u39 39)⟩,⟨Z652,(R (R Z2485 u80 80) u110 110),(R (R Z4137 u60 60) u124 124),Z652⟩,⟨(R u71 Z1171 71),Z2796,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1763 u97 97),(R (R Z3183 u30 30) u58 58),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z459,Z2256,Z3713,Z459⟩,⟨(R u32 (R u16 Z764 16) 32),(R Z2588 u122 122),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1288,(R u57 Z2921 57),Z1288,Z1288⟩,⟨(R u101 Z1891 101),Z3259,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z493,Z2341,Z3782,Z493⟩,⟨Z873,Z2647,Z873,Z873⟩,⟨(R (R u27 Z1367 27) u31 31),(R u121 Z2943 121),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨Z2064,Z3339,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2167 u122 122),Z3563,(R u1 Z43 1)⟩,⟨(R Z595 u80 80),Z2418,Z3879,(R Z595 u80 80)⟩,⟨(R (R u84 Z1019 84) u88 88),Z2758,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1729,(R u121 Z3132 121),Z1729,Z1729⟩⟩,⟨⟨(R u1 Z398 1),Z2224,Z3620,(R u1 Z398 1)⟩,⟨(R (R Z701 u80 80) u110 110),(R u57 Z2503 57),(R (R Z4155 u60 60) u124 124),(R (R Z701 u80 80) u110 110)⟩,⟨(R u57 Z1242 57),(R (R (R Z2830 u23 23) u39 39) u56 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3209 u110 110) u122 122),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z469,Z2264,Z3719,Z469⟩,⟨(R u32 (R u16 Z777 16) 32),Z2594,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u57 Z2925 57),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u37 Z1910 37),(R u120 Z3292 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u27 Z512 27),Z2346,Z3823,(R u27 Z512 27)⟩,⟨(R u84 Z892 84),(R u84 Z2677 84),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1469 u30 30) u31 31),(R u57 Z3011 57),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u57 Z2076 57),Z3385,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2191,Z3569,(R u65 Z65 65)⟩,⟨Z599,Z2435,Z3883,Z599⟩,⟨(R u22 Z1032 22),(R u22 Z2772 22),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1750,(R u121 Z3142 121),Z1750,Z1750⟩⟩,⟨⟨Z443,Z2232,Z3658,Z443⟩,⟨(R u7 Z716 7),(R u121 Z2525 121),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u120 Z2839 120),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z1839,(R (R Z3234 u31 31) u64 64),Z1839,Z1839⟩⟩,⟨⟨Z477,Z2276,Z3754,Z477⟩,⟨(R u1 Z817 1),Z2613,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1338 u122 122),(R (R u57 Z2929 57) u58 58),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u101 Z1937 101),Z3317,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z2353,Z3833,(R (R Z540 u67 67) u91 91)⟩,⟨(R u84 Z905 84),(R u120 Z2685 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1499,(R u57 (R u27 Z3015 27) 57),Z1499,Z1499⟩,⟨(R u121 Z2100 121),Z3412,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z2201,Z3575,(R u84 Z181 84)⟩,⟨Z629,Z2466,(R (R Z3977 u60 60) u124 124),Z629⟩,⟨(R u24 (R u22 Z1080 22) 24),Z2784,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z1755,Z3158,Z1755,Z1755⟩⟩,⟨⟨Z454,Z2250,Z3670,Z454⟩,⟨(R u71 Z746 71),(R Z2563 u58 58),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z1271 121),(R u120 (R Z2907 u88 88) 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1869,Z3245,Z1869,Z1869⟩⟩,⟨⟨Z481,(R Z2325 u110 110),Z3775,Z481⟩,⟨(R u65 Z849 65),Z2642,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),(R u121 Z2939 121),(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R (R u27 Z1363 27) u28 28) u31 31)⟩,⟨(R u120 Z2054 120),Z3324,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z581,Z2392,Z3854,Z581⟩,⟨(R u27 Z932 27),(R u37 Z2703 37),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1545,Z3105,Z1545,Z1545⟩,⟨Z2122,Z3443,Z2122,Z2122⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2143 u58 58),Z3501,(R u65 Z31 65)⟩,⟨Z592,Z2409,Z3874,Z592⟩,⟨(R u84 Z999 84),(R u101 Z2742 101),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u57 Z3116 57),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2221,Z3593,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z677 u30 30),(R (R Z2487 u80 80) u110 110),(R (R Z4144 u60 60) u124 124),(R Z677 u30 30)⟩,⟨(R u71 Z1172 71),Z2806,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1765,(R (R (R Z3184 u30 30) u58 58) u64 64),Z1765,Z1765⟩⟩,⟨⟨Z460,Z2258,Z3715,Z460⟩,⟨(R u32 (R u16 Z768 16) 32),(R Z2589 u122 122),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2922 57),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1892 101),Z3260,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u27 Z499 27),Z2342,Z3784,(R u27 Z499 27)⟩,⟨(R u22 Z881 22),Z2650,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u84 Z1434 84),(R u121 Z2944 121),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2067 57),Z3341,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2168 u110 110) u122 122),Z3564,(R u1 Z44 1)⟩,⟨Z596,Z2420,Z3880,Z596⟩,⟨(R u84 Z1020 84),(R u22 Z2762 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1730,(R u121 Z3136 121),Z1730,Z1730⟩⟩,⟨⟨(R u65 Z424 65),Z2225,Z3635,(R u65 Z424 65)⟩,⟨(R u16 (R u7 Z707 7) 16),(R u121 Z2516 121),(R (R Z4159 u60 60) u124 124),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u57 Z1244 57),(R u120 Z2833 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3210 u110 110) u122 122),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z470,Z2267,Z3722,Z470⟩,⟨(R u16 (R Z780 u8 8) 16),Z2601,(R u16 (R Z780 u8 8) 16),(R u16 (R Z780 u8 8) 16)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2926 57),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1913 37),Z3293,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R Z515 u3 3),Z2348,Z3824,(R Z515 u3 3)⟩,⟨(R u84 Z894 84),(R u120 Z2679 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1470 u30 30) u31 31),(R u57 (R u27 Z3012 27) 57),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u57 Z2080 57),Z3386,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2193,Z3570,(R u65 Z68 65)⟩,⟨(R Z621 u5 5),(R u16 Z2439 16),Z3885,(R Z621 u5 5)⟩,⟨(R (R Z1070 u69 69) u86 86),(R u22 Z2773 22),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z1752,(R u121 Z3143 121),Z1752,Z1752⟩⟩,⟨⟨Z444,Z2234,Z3663,Z444⟩,⟨(R u7 Z720 7),(R u121 Z2529 121),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u120 Z2841 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1842,(R (R Z3235 u31 31) u64 64),Z1842,Z1842⟩⟩,⟨⟨Z478,(R u37 Z2278 37),Z3756,Z478⟩,⟨(R u1 Z823 1),Z2615,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1339 u122 122),(R u121 Z2935 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 Z1938 101),Z3319,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z546,Z2382,Z3837,Z546⟩,⟨(R u84 Z906 84),(R u120 (R u84 Z2686 84) 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1532,(R u121 Z3036 121),Z1532,Z1532⟩,⟨(R u121 Z2102 121),Z3424,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2217,Z3578,(R u84 Z184 84)⟩,⟨Z631,(R Z2482 u110 110),(R (R Z4031 u60 60) u124 124),Z631⟩,⟨(R u22 Z1083 22),(R u120 Z2790 120),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1758,(R (R Z3179 u58 58) u64 64),Z1758,Z1758⟩⟩,⟨⟨Z455,Z2251,Z3708,Z455⟩,⟨(R u71 Z748 71),(R Z2565 u58 58),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 Z1279 121),(R u120 (R Z2910 u88 88) 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1870,Z3255,Z1870,Z1870⟩⟩,⟨⟨Z482,Z2332,Z3776,Z482⟩,⟨(R u65 Z851 65),Z2643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),(R u121 Z2940 121),(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31)⟩,⟨(R u120 Z2056 120),Z3328,(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩,⟨⟨Z582,Z2394,Z3861,Z582⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R u37 Z2710 37),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1547 u86 86) u96 96),(R u57 Z3106 57),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2138 u58 58),Z3446,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2487063 ok2487063)
