import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1597512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 1540282755446259734) (lf 3178785)) (node (node (lf 5435957257) (lf 15301804132) (lf 5435957257) (lf 5435957257)) (lf 9076626847213796245654) (lf 8302034753247350751392) (lf 3391835)) (node (lf 50031738724379) (lf 140200551866551) (lf 15906726061) (lf 589831)) (node (lf 97867944738979) (lf 1794255) (lf 17181802716) (lf 116559507521576))) (node (node (node (lf 1122439) (lf 1597560) (lf 1122439) (lf 1122439)) (lf 62125695688749) (lf 14832853203) (lf 3178801)) (node (lf 10403111059) (lf 12416639129) (lf 1612345848116068390) (lf 3539303)) (node (lf 85837127663781805736280084) (lf 141300197744825) (lf 69826438324327) (lf 17046683655)) (node (lf 100616656707747) (lf 15906611405) (lf 141304358904001) (lf 117659287601196))) (node (node (node (lf 1155085) (lf 14362992726) (lf 1155085) (lf 1155085)) (lf 106114751766697) (lf 123709890928845) (lf 3440961)) (node (lf 14295441557) (lf 104466155389082) (lf 57731273269289) (lf 3539313)) (node (lf 14966841503) (lf 55530236715013) (lf 62129722695761) (lf 125354526933016)) (node (lf 89464347826477860678565896) (lf 62128917192777) (lf 3457285) (lf 123157516910646))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 12349489300) (lf 123710025195735) (lf 3162443)) (node (lf 7895918115861830975622) (lf 34638576148511) (lf 1630363545496281130) (lf 3473791)) (node (lf 87045020344130017658339344) (lf 12101532530700077023300) (lf 991317) (lf 117658213859356)) (node (lf 129205167038635) (lf 121510330785989) (lf 3457297) (lf 12483231802)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 9076770979996205891734) (lf 3227943)) (node (node (lf 82209907429036952849055752) (lf 139653412798566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737953558569) (lf 13134568226422339960868) (lf 3318163)) (node (lf 120407060603027) (lf 140200551833759) (lf 16175177933) (lf 1695879)) (node (lf 55528357437477) (lf 1925339) (lf 210015244632126) (lf 126455112319016))) (node (node (node (lf 1122313) (lf 1695816) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 999920078253867162) (lf 3424567)) (node (lf 1220629) (lf 12953526441) (lf 130857387475110) (lf 3457387)) (node (lf 990879889489084564) (lf 1153027620231119024) (lf 110621361578709332567638062) (lf 94568200896536)) (node (lf 6715398561535624495238) (lf 647239) (lf 1157564758318907584) (lf 131952938975276))) (node (node (node (lf 24740957921293) (lf 15302516836) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 15101304989) (lf 3547567)) (node (lf 17044108140563) (lf 33539064438813) (lf 66527500738633) (lf 3424633)) (node (lf 35736342749209) (lf 125908377247941) (lf 13577312605488242360368) (lf 139648178307096)) (node (lf 101166412513416) (lf 101553901283135817486237712) (lf 3178761) (lf 12214796342))) (node (node (node (lf 1695889) (lf 125358687682646) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 8265145767599913156766) (lf 3440973)) (node (lf 13745439023113) (lf 69823216672815) (lf 130857723322538) (lf 10201653272)) (node (lf 106113677893785) (lf 12101532530700077006856) (lf 17114783927) (lf 131951865233436)) (node (lf 1053937981860438178) (lf 121510599237781) (lf 3277079) (lf 12885491776)))) (node (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 119311441764505) (lf 3424553)) (node (lf 11879587985) (lf 66524279136297) (lf 1876164) (lf 3490145)) (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 15906480301) (lf 15033491552)) (node (lf 56627600613411) (lf 6241787981) (lf 1153061708850118878) (lf 100067101294636))) (node (node (node (lf 22541666230281) (lf 15301640264) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 53332555767885) (lf 3359035)) (node (lf 46731190542357) (lf 864792845495894168) (lf 66527500755045) (lf 3309935)) (node (lf 4228128799) (lf 581699) (lf 140203773485287) (lf 10201096216)) (node (lf 57727649128487) (lf 1695943) (lf 3227907) (lf 105565330604086))) (node (node (node (lf 9887797112474236461060) (lf 16107823216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1466531) (lf 8265136760400524181660) (lf 3211591)) (node (lf 47832447000599) (lf 35738356244535) (lf 66528037642281) (lf 3539321)) (node (lf 53328528777241) (lf 56630687899719) (lf 1153054011731837136) (lf 102265050841116)) (node (lf 58827831877675) (lf 14430150867) (lf 3195149) (lf 12482838586))) (node (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 1396149973103861782) (lf 53332689952801) (lf 3342673)) (node (lf 10330428900450345598984) (lf 106115691405487) (lf 62129722466349) (lf 11275395112)) (node (lf 106113677861009) (lf 745551) (lf 1144050110474928310) (lf 100066832859176)) (node (lf 90673421238059478307651620) (lf 990910679573217428) (lf 3473689) (lf 117660629778496)))) (node (node (node (node (lf 73735) (lf 15436636262) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1794139) (lf 3309867)) (node (lf 1812127763) (lf 66524816023577) (lf 57731273252903) (lf 3359079)) (node (lf 51129237069845) (lf 11806208975238779568160) (lf 69826572574827) (lf 15436144742)) (node (lf 56628540137507) (lf 100344827939109294114897932) (lf 1148553160883421374) (lf 11543314476))) (node (node (node (lf 79791760533807327459983364) (lf 17046683720) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494582086001678942224) (lf 123709890978005) (lf 3277119)) (node (lf 10537312403) (lf 1414163272302936090) (lf 62129454243913) (lf 3441009)) (node (lf 12819095707) (lf 1613893) (lf 1974385) (lf 13892780056)) (node (lf 89462576903014139050622984) (lf 53331750395977) (lf 3350935) (lf 12214460470))) (node (node (node (lf 112161729937549) (lf 17047347326) (lf 112161729937549) (lf 112161729937549)) (lf 12282388627) (lf 69825498701911) (lf 3424585)) (node (lf 84023517546408279781031942) (lf 69823350956087) (lf 1925227) (lf 3359103)) (node (lf 35736342700049) (lf 963883583311200390) (lf 2023603) (lf 10469572636)) (node (lf 10994736881380318601250) (lf 14430134419) (lf 3260687) (lf 123157785346106))) (node (node (node (lf 2214731789) (lf 15033368672) (lf 2214731789) (lf 2214731789)) (lf 135802505339063) (lf 1585320401457250336) (lf 3424599)) (node (lf 119309428072601) (lf 140200686117039) (lf 16175177963) (lf 12483354682)) (node (lf 2617548835) (lf 1695949) (lf 17181802716) (lf 13087604776)) (node (lf 96768634470540) (lf 1761367) (lf 3244315) (lf 131954281152576))))) (node (node (node (node (node (lf 1204359) (lf 1597519) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 9076798002144061571270) (lf 3326241)) (node (node (lf 3288604689) (lf 139653278580836) (lf 3288604689) (lf 3288604689)) (lf 9076653869361651826838) (lf 9445746397716005191840) (lf 3178845)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 16175177957) (lf 1105992)) (node (lf 24741763391523) (lf 1925327) (lf 2089087) (lf 117659019165736))) (node (node (node (lf 1237127) (lf 17046683715) (lf 1237127) (lf 1237127)) (lf 35737416622121) (lf 14832853147) (lf 3309873)) (node (lf 12013723795) (lf 106115288719529) (lf 13208364209916567142438) (lf 3178857)) (node (lf 85837127663781805736230924) (lf 141300197695665) (lf 69826438324271) (lf 17046757502)) (node (lf 127004935774371) (lf 15906480269) (lf 17248952545) (lf 123156845821996))) (node (node (node (lf 15944059559941) (lf 15033172047) (lf 15944059559941) (lf 15944059559941)) (lf 97318390276241) (lf 15101305045) (lf 3473729)) (node (lf 14295474325) (lf 102816283967642) (lf 66528037642341) (lf 3252619)) (node (lf 1318945) (lf 46734412128261) (lf 13577312605488510992464) (lf 126454038577176)) (node (lf 101716705222823) (lf 53331750363153) (lf 3482023) (lf 125356540198966))) (node (node (node (lf 9961593105864873607174) (lf 14228062292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349489300) (lf 140202833862875) (lf 3195211)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 16040960235) (lf 3506559)) (node (lf 106113677910173) (lf 12101424440460528091144) (lf 827477) (lf 123155772080156)) (node (lf 102816082649251) (lf 121510330785941) (lf 3490065) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 14362001475) (lf 1597603) (lf 1597603)) (lf 91277957943850287122169894) (lf 9076798002144061472918) (lf 3309863)) (node (node (lf 10805715085) (lf 16107110512) (lf 10805715085) (lf 10805715085)) (lf 35737953558553) (lf 15839568068) (lf 3375457)) (node (lf 120409073885339) (lf 7084410014100092207262) (lf 16175177901) (lf 14227767303)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 210015244501054) (lf 131952670539816))) (node (node (node (lf 13745036271621) (lf 14227767368) (lf 13745036271621) (lf 13745036271621)) (lf 62125695672361) (lf 1810525) (lf 3473719)) (node (lf 15944596496403) (lf 12953526425) (lf 135255433986214) (lf 3195245)) (node (lf 990879889489084556) (lf 1153027620231119008) (lf 132507192090855) (lf 100065759117336)) (node (lf 8486285992611741450374) (lf 778319) (lf 3162371) (lf 11543707692))) (node (node (node (lf 42334217707533) (lf 15435874383) (lf 42334217707533) (lf 42334217707533)) (lf 132504104607913) (lf 14832804045) (lf 3195205)) (node (lf 30238247673875) (lf 35738221912093) (lf 66527500738601) (lf 3449251)) (node (lf 53330676293663) (lf 116561924366530) (lf 13577312604388730732592) (lf 92369446043676)) (node (lf 101166882300040) (lf 101553901350691461298487312) (lf 3211529) (lf 139650191573046))) (node (node (node (lf 1302663) (lf 126458199326806) (lf 1302663) (lf 1302663)) (lf 31339772698647) (lf 9371954918371161129118) (lf 3178833)) (node (lf 18143619768329) (lf 69823216672799) (lf 1941613) (lf 10469212167)) (node (lf 123705863938201) (lf 647245) (lf 16577781975) (lf 10469965852)) (node (lf 1417261) (lf 119311307415701) (lf 3375385) (lf 12885549120)))) (node (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 11745452199) (lf 123709622493337) (lf 3457321)) (node (lf 14027071633) (lf 66524279136281) (lf 15839568068) (lf 3514795)) (node (lf 981871590655615122) (lf 1581121) (lf 8855504637150434525356) (lf 15301640199)) (node (lf 30239724216359) (lf 6241755205) (lf 1153061708850118846) (lf 102266124582956))) (node (node (node (lf 40133852274697) (lf 15435874376) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 53332555767837) (lf 3391803)) (node (lf 46730922074117) (lf 1531963) (lf 57731273498697) (lf 3342703)) (node (lf 6375596055) (lf 1614019) (lf 8855513644349823500462) (lf 13087473688)) (node (lf 57727112241161) (lf 1827023) (lf 3252619) (lf 12214362166))) (node (node (node (lf 9887797121270329483268) (lf 983119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466515) (lf 1826911) (lf 3227975)) (node (lf 47832446984211) (lf 35738356244527) (lf 62129453998121) (lf 3187075)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 1153054011731837104) (lf 105563585773596)) (node (lf 32438747488291) (lf 14698586323) (lf 3162383) (lf 13893058618))) (node (node (node (lf 1695919) (lf 125359358771296) (lf 1695919) (lf 1695919)) (lf 1396146674501730326) (lf 53332555735073) (lf 3375445)) (node (lf 10330428900450345582600) (lf 106115691405471) (lf 13429734148749317144620) (lf 11543830572)) (node (lf 123708011454617) (lf 876623) (lf 8121032761) (lf 102265856147496)) (node (lf 90673421238059478307651596) (lf 972894631594852500) (lf 3490073) (lf 123158187999296)))) (node (node (node (node (lf 188423) (lf 16107044931) (lf 188423) (lf 188423)) (lf 16040452263) (lf 6376104027) (lf 3391789)) (node (lf 10403094675) (lf 66524279021593) (lf 61029808136231) (lf 3424615)) (node (lf 33537319477269) (lf 11806208975238779502624) (lf 69826572574823) (lf 16107233392)) (node (lf 56628540203047) (lf 14832738501) (lf 17249067249) (lf 11543371820))) (node (node (node (lf 79791760605864921497911300) (lf 14227767375) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494649641645491191824) (lf 15101305051) (lf 3350935)) (node (lf 14295408787) (lf 1414164371814563866) (lf 62129454243881) (lf 3457393)) (node (lf 14966579355) (lf 55530505183301) (lf 62129856946257) (lf 116558433779736)) (node (lf 89464347826477860678582308) (lf 62127843418185) (lf 3375365) (lf 13893025846))) (node (node (node (lf 112161730035853) (lf 123159530176596) (lf 112161730035853) (lf 112161730035853)) (lf 12550824099) (lf 53332690001951) (lf 3457353)) (node (lf 118209782161559) (lf 69823350956079) (lf 7449976939) (lf 3383707)) (node (lf 53328528744465) (lf 1035941177349128326) (lf 1728691) (lf 10469629980)) (node (lf 102816082665643) (lf 14698569875) (lf 3293455) (lf 125356808634426))) (node (node (node (lf 5435957261) (lf 139653010145376) (lf 5435957261) (lf 5435957261)) (lf 7010591510958326464662) (lf 1585320401323032608) (lf 3473751)) (node (lf 1269787) (lf 140200686117023) (lf 132507057873069) (lf 12885426183)) (node (lf 2886000675) (lf 1679555) (lf 2097388) (lf 11274879016)) (node (lf 129754184655018) (lf 188022797295686) (lf 3277083) (lf 12885884992))))) (node (node (node (node (node (lf 1335431) (lf 1695939) (lf 1335431) (lf 1335431)) (lf 3154468903) (lf 8191327264458147414166) (lf 3359011)) (node (node (lf 5436088337) (lf 131956831289446) (lf 5436088337) (lf 5436088337)) (lf 9076653868811560468630) (lf 9445746397716005126304) (lf 3195229)) (node (lf 102815008792731) (lf 140200551866527) (lf 132507057823949) (lf 1695751)) (node (lf 55528088969251) (lf 1794243) (lf 69826438225983) (lf 123156577386536))) (node (node (node (lf 1368199) (lf 17047249022) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 14967070875) (lf 3359031)) (node (lf 12013756563) (lf 106115288719513) (lf 135255904018630) (lf 3391851)) (node (lf 88521223397525) (lf 141300197695649) (lf 69826438291503) (lf 85772107743256)) (node (lf 127005875314855) (lf 1695823) (lf 17248952513) (lf 125355869110316))) (node (node (node (lf 24740152582149) (lf 15034081376) (lf 24740152582149) (lf 24740152582149)) (lf 132503030833321) (lf 123709890928797) (lf 3506497)) (node (lf 954848893111279762) (lf 35738222026797) (lf 62129454227529) (lf 3375481)) (node (lf 18144022470681) (lf 97926681115943860034904130) (lf 13577312605488510992432) (lf 131951596797976)) (node (lf 101166882300070) (lf 62127843385361) (lf 3547567) (lf 126456051843126))) (node (node (node (lf 1187975) (lf 139652204838996) (lf 1187975) (lf 1187975)) (lf 1458324) (lf 140202833862871) (lf 3244363)) (node (lf 1253401) (lf 69823216705583) (lf 15906726059) (lf 3539327)) (node (lf 106113677910169) (lf 12101532526851584983048) (lf 17114783975) (lf 125354795368476)) (node (lf 129205167055019) (lf 117112149942421) (lf 3195157) (lf 12885450816)))) (node (node (node (node (lf 106663500726406) (lf 14362894422) (lf 106663500726406) (lf 106663500726406)) (lf 11879702695) (lf 9076798001593970114710) (lf 3326247)) (node (node (lf 10805715081) (lf 139654083887216) (lf 10805715081) (lf 10805715081)) (lf 66524816023607) (lf 1933541) (lf 3440993)) (node (lf 120409073901723) (lf 9371810785588751483038) (lf 15906676941) (lf 14228185172)) (node (lf 1368103) (lf 1679437) (lf 1720444884026638398) (lf 11275272232))) (node (node (node (lf 22541666164741) (lf 14362001480) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 53332555817045) (lf 3506487)) (node (lf 46730922074131) (lf 12416524441) (lf 1108016365720617126) (lf 3211631)) (node (lf 990878240020267148) (lf 1153027619828400288) (lf 140203907735787) (lf 102264782405656)) (node (lf 1384489) (lf 909391) (lf 3187075) (lf 139649520484396))) (node (node (node (lf 24740957888517) (lf 15436734566) (lf 24740957888517) (lf 24740957888517)) (lf 1499315) (lf 14832803997) (lf 3227973)) (node (lf 47830433718291) (lf 1423172670715281436) (lf 57731139051561) (lf 3473785)) (node (lf 18143888220177) (lf 125358017388738) (lf 141303419363565) (lf 94568469331996)) (node (lf 1400875) (lf 1080987069898670284) (lf 3326217) (lf 105565599039546))) (node (node (node (lf 1433735) (lf 131955757547606) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 1843297) (lf 3211601)) (node (lf 10330428900450345598996) (lf 96114251527134608856825886) (lf 62129722712109) (lf 10470088732)) (node (lf 106113677893777) (lf 745549) (lf 16577781943) (lf 139648446742556)) (node (lf 33538393350181) (lf 121510330671253) (lf 3408153) (lf 13893107776)))) (node (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 123159866687640) (lf 3522857)) (node (lf 14027202705) (lf 35737953443865) (lf 1892455) (lf 3539297)) (node (lf 981886983952621714) (lf 96716463925156082222497824) (lf 1957999) (lf 15301927012)) (node (lf 56628003282983) (lf 5167947789) (lf 1153061708849987774) (lf 105564659515436))) (node (node (node (lf 40134926016521) (lf 16107044936) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 53332555702301) (lf 3522875)) (node (lf 10182981046451145187346) (lf 1414164371881812010) (lf 57731273498665) (lf 3375473)) (node (lf 10805829783) (lf 1630403) (lf 9372026984762365821102) (lf 10201137176)) (node (lf 26940786647049) (lf 1958095) (lf 3293443) (lf 13087719478))) (node (node (node (lf 95118293082253) (lf 1695864) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 53332690034775) (lf 3342663)) (node (lf 47832447049751) (lf 35738356244511) (lf 66527500509225) (lf 3219847)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 1085498367919390896) (lf 10469531676)) (node (lf 10994520702001000833058) (lf 14295916691) (lf 3211535) (lf 116560715481146))) (node (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437260579666835849238) (lf 1585320401457348688) (lf 3391829)) (node (lf 119307817394327) (lf 140200686117051) (lf 13429734148748914294828) (lf 12214255623)) (node (lf 7084274890716363292816) (lf 876635) (lf 206716307046456) (lf 105564391079976)) (node (lf 90673421238059478307602444) (lf 990909030104334484) (lf 3522841) (lf 125357211287616)))) (node (node (node (node (lf 319495) (lf 16107724912) (lf 319495) (lf 319495)) (lf 16040583343) (lf 1558297154291458074) (lf 3522861)) (node (lf 12013707411) (lf 12953526455) (lf 1612349146718330950) (lf 3457383)) (node (lf 51131384569877) (lf 11806208975238511067168) (lf 62129856897071) (lf 983047)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 17249067233) (lf 13892943916))) (node (node (node (lf 83572548509830) (lf 14228774996) (lf 83572548509830) (lf 83572548509830)) (lf 132503030849709) (lf 14832853205) (lf 3375425)) (node (lf 10537345173) (lf 104466155454634) (lf 66527500755017) (lf 3482023)) (node (lf 12819095703) (lf 55531042054213) (lf 62129856913489) (lf 117657945423896)) (node (lf 89464347826474012186542088) (lf 62128917192781) (lf 3424517) (lf 116560447045686))) (node (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 12550824083) (lf 69825498701855) (lf 3490121)) (node (lf 118209782145171) (lf 69823350956063) (lf 7315742763) (lf 3408255)) (node (lf 53330676293657) (lf 57729796874311) (lf 16510501042) (lf 13892812828)) (node (lf 102815948431523) (lf 1744981) (lf 3326223) (lf 126456320278586))) (node (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (lf 9076653869361651925158) (lf 141302345441441) (lf 3490135)) (node (lf 32437673631771) (lf 105015911309487) (lf 15906726117) (lf 12886007872)) (node (lf 1306066984232058915) (lf 1794253) (lf 2097372) (lf 11274936360)) (node (lf 129753983303820) (lf 188022797295638) (lf 3391773) (lf 139650862661696))))) (node (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 9076798002144061571222) (lf 3178789)) (node (node (lf 5436219409) (lf 15436021862) (lf 5436219409) (lf 5436219409)) (lf 1515577) (lf 1876069) (lf 3277151)) (node (lf 102814874558611) (lf 140200551833775) (lf 132507057823917) (lf 1105999)) (node (lf 24741763391493) (lf 1925315) (lf 210015244632158) (lf 125355600674856))) (node (node (node (lf 1630343) (lf 647240) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 14698569883) (lf 3408183)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 135255904018598) (lf 3441003)) (node (lf 121506572230805) (lf 869299194036617376) (lf 110620845065368920025317422) (lf 92369177608216)) (node (lf 127005875298467) (lf 663631) (lf 17248821441) (lf 126455380754476))) (node (node (node (lf 42332338626565) (lf 15301640271) (lf 42332338626565) (lf 42332338626565)) (lf 132503030833297) (lf 15101305037) (lf 3522881)) (node (lf 1237015) (lf 35738222026781) (lf 62129454227497) (lf 3408249)) (node (lf 53328528793629) (lf 97926681115943859833552900) (lf 13577312605488510795824) (lf 10201530392)) (node (lf 96768366002312) (lf 62128917192721) (lf 3383707) (lf 131953610063926))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 1507476) (lf 140202699612375) (lf 3342667)) (node (lf 18143619768341) (lf 69823216705567) (lf 16040943787) (lf 10200743943)) (node (lf 123705863954585) (lf 12101532530700077023240) (lf 17114783959) (lf 126454307012636)) (node (lf 129205167022243) (lf 121510599237829) (lf 3211543) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 123709622509781) (lf 3375401)) (node (node (lf 11879456905) (lf 17046683768) (lf 11879456905) (lf 11879456905)) (lf 31339772715033) (lf 15839568068) (lf 3473761)) (node (lf 120409073868947) (lf 9371810785588483047582) (lf 15906676909) (lf 14362402902)) (node (lf 30239321546787) (lf 5436448837) (lf 141304358953151) (lf 139649252048936))) (node (node (node (lf 40133852209157) (lf 15033172040) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672337) (lf 53332555816989) (lf 3522871)) (node (lf 15944596496389) (lf 106115288604825) (lf 62129454243941) (lf 3285391)) (node (lf 990879889489035404) (lf 565315) (lf 140203907735783) (lf 105563317338136)) (node (lf 57727112241189) (lf 1712335) (lf 3195139) (lf 102266795671606))) (node (node (node (lf 42334217674757) (lf 16107044943) (lf 42334217674757) (lf 42334217674757)) (lf 1532083) (lf 14832738461) (lf 3162439)) (node (lf 30238650343447) (lf 1564735) (lf 66528037642313) (lf 3506553)) (node (lf 35736342732825) (lf 1630279) (lf 141303419347121) (lf 100066027552796)) (node (lf 32438613270563) (lf 1008921229322190992) (lf 3178765) (lf 13087752250))) (node (node (node (lf 1433759) (lf 14362280022) (lf 1433759) (lf 1433759)) (lf 1396149973103861798) (lf 53332690051153) (lf 3244369)) (node (lf 10330428896601853558792) (lf 106115691405495) (lf 62129722662957) (lf 11274616839)) (node (lf 123708011454621) (lf 876621) (lf 16577650871) (lf 94569274638376)) (node (lf 90671650296583557193433100) (lf 990910679573217476) (lf 3424537) (lf 116561118134336)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15435874371) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452267) (lf 123159866671256) (lf 3195179)) (node (lf 7674638256168252833928) (lf 66524816023593) (lf 61029942616103) (lf 3391845)) (node (lf 1286173) (lf 11806208975238779568176) (lf 62129856929895) (lf 15435874311)) (node (lf 56628540153895) (lf 7315628109) (lf 1153061708313116862) (lf 13087637548))) (node (node (node (lf 40134926082057) (lf 983112) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446929) (lf 12839352759550854397980) (lf 3195197)) (node (lf 10268876947) (lf 1414164371881811994) (lf 66528037642343) (lf 3408241)) (node (lf 10671579287) (lf 1728707) (lf 9372026984762097385646) (lf 10201194520)) (node (lf 57727112224777) (lf 1712209) (lf 3326211) (lf 12214403126))) (node (node (node (lf 112160656195725) (lf 17046683727) (lf 112160656195725) (lf 112160656195725)) (lf 12282388643) (lf 69825498701915) (lf 3375433)) (node (lf 84023517438318590189256710) (lf 69823350956091) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 53330676293661) (lf 98531217821735768159698950) (lf 2023635) (lf 13087506460)) (node (lf 10994736874783114616866) (lf 14698602707) (lf 3244303) (lf 117660227125306))) (node (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 105015777091751) (lf 1585320401457348640) (lf 3359063)) (node (lf 119309428007061) (lf 140200686117047) (lf 132507057873125) (lf 12214919222)) (node (lf 1335331) (lf 12175328519692063703106) (lf 17248919773) (lf 11274838056)) (node (lf 130303739125901) (lf 990910679573102740) (lf 3195163) (lf 126456722931776)))) (node (node (node (node (lf 581639) (lf 983107) (lf 581639) (lf 581639)) (lf 1450033) (lf 14967087323) (lf 3457327)) (node (lf 14161191059) (lf 12416639145) (lf 1612349146718330918) (lf 3506535)) (node (lf 85837127537679366701088780) (lf 11806208974138999439392) (lf 69826572574767) (lf 1106040)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 17249067201) (lf 116559775957036))) (node (node (node (lf 92369178402950) (lf 14362001487) (lf 92369178402950) (lf 92369178402950)) (lf 106114751783081) (lf 14832853149) (lf 3408193)) (node (lf 117108525703317) (lf 104466155454618) (lf 66527500754985) (lf 3506545)) (node (lf 14966579351) (lf 46734143692805) (lf 62129856716849) (lf 123155503644696)) (node (lf 89464347826477860678582280) (lf 53331750395921) (lf 3449251) (lf 117659958689846))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 1507506) (lf 105785658223678075989245982) (lf 3539273)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 7449960491) (lf 3441023)) (node (lf 53330676293649) (lf 44535120437257) (lf 991333) (lf 116558702215196)) (node (lf 129204227498147) (lf 1531274456545656852) (lf 3375377) (lf 131953878499386))) (node (node (node (lf 3288473609) (lf 131956697071716) (lf 3288473609) (lf 3288473609)) (lf 9076653869361651925142) (lf 9445746397716005191888) (lf 3539287)) (node (lf 32437539397651) (lf 105015911309471) (lf 130307900350637) (lf 1597575)) (node (lf 11476983971) (lf 1925325) (lf 1933532) (lf 13892911144)) (node (lf 129754184654988) (lf 188022327394326) (lf 3522845) (lf 589891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bdc37e828d0e3d 0x224e2ac825e9123 0x225626184b11109 0x225443e84b710fd) (w 0x10bc22a8476912b 0xef421a847a912f 0x35422d83fc9133 0x66c28e849e9137)) (q (w 0x22760cb849e8337 0x8e42e986d30c41 0x1894138423980c6 0x227e2af88308c43) (w 0x16de00085b90b6d 0xddc2d886c30cc9 0x2a413248a18002 0x2296281848c9147))) (q (q (w 0x122a33ac6d70ce9 0x171432348a78736 0x16c62d985b08c8f 0x1b542ea45b38002) (w 0x22a600080630b5e 0x48402680ff01fa 0x1b2c32048ab8246 0x1892457c6c9115b)) (q (w 0x22ce31e88b18db6 0x89c0cb831504de 0x158441b48b58512 0x22e636d8698916f) (w 0x72a45dc24d0ab9 0x1584415408d811a 0x22f606082628397 0x18fa45fc24d0542)))) (q (q (q (w 0x141c24648c18dae 0x18c2dc85dc8a0f 0x99a2eec6550b73 0x231606088c3855a) (w 0x100a463c0c304c9 0x1b6c31e48c987a2 0x23361e9855c9197 0x2004286824d0716)) (q (w 0x1b2c33c48cf9052 0x18a2468c6df0cf3 0x235636f88d38d96 0x235e12982510019) (w 0x2366381880104be 0x233a46dc44d0afd 0x12342b0882b09fa 0x53c18f48cf906e))) (q (q (w 0x237e22c847691bb 0x8cc470c51b0a89 0x13ac281883511c7 0x1b242df86b9091a) (w 0x20e441984bf0aea 0x1dec46785690ada 0xa7414f88370fd2 0x19dc1fe48cf850e)) (q (w 0x1b1422c88e58b8e 0x169c2ba8839105e 0x1dec15884d10b3e 0x20dc3db80d1050e) (w 0x42c21448e78e6a 0x114c3ac87d111d3 0xc5c2c5814f058a 0x16fc31e86df063a))))) (q (q (q (q (w 0x9c431286290b8e 0x190418f462985b2 0x1d642f782cb0b7e 0xfc405480c301da) (w 0x1674417841502ba 0x1fa411686291072 0xf4c14388e70552 0x1cd43db882d01a2)) (q (w 0x10142b5835a91cf 0x16a42078461080e 0x20042c18629018e 0x8b41e987031052) (w 0x37a314c8350fd2 0x1572475c1370142 0x18a441c856711ae 0x1edc14387031002))) (q (q (w 0x1b12314c73507a6 0x146c2ba849f1172 0x1dec41984d1032e 0x167c154856b1072) (w 0x30447386290aba 0x233c3db828704ca 0x143c3cc8503106a 0xe2c1e988d7106e)) (q (w 0x15dc414850d09fa 0x20aa314c8010e06 0x18a62468629116e 0x1b2245bc0c104c9) (w 0x157c41b48cf8d96 0x97a314c6291062 0x1b2c36f48d7849a 0x18a446c469b8d36)))) (q (q (q (w 0x236614a831c8c53 0x11da473c6db0db1 0x18ba476c43302ae 0x156c131462f8b8a) (w 0x1b6646586d891df 0x2ec13048cb8b12 0x239c35a48f184a6 0x23d61e8840891e7)) (q (w 0x1914348c6930d21 0x15f247cc47711ef 0x94c13248fb889a 0xfc247fc0bb11fb) (w 0x22cc1384901888a 0xfca481c0d10632 0x156413149058672 0xa0409e80e0920f))) (q (q (w 0x1b54331490984fa 0x242e03183770baa 0x189631286db0bd5 0x1ad2486c2e30b15) (w 0x94412f490f8db6 0x241e06089069223 0x992489c13b0225 0xe6c2c0491584a2)) (q (w 0x24662868493122f 0x22d248dc8e70d15 0x232c18b48b585a2 0x24762b385909197) (w 0x247e15582ad0ee9 0x32490c59d0fe5 0x29a3e7c7cf0df2 0x20f403a492387aa)))))) (q (q (q (q (q (w 0x202400649258e1a 0x249e127825e9013 0x185a460c8c10bf9 0x143c2bd46178daa) (w 0x24ae05b82609253 0x2ec491492d84a6 0x186e36b861a9247 0x179c2fbc6d50bed)) (q (w 0x24be457831c8bcf 0x1a32498c567080d 0xfc22dfc47b0b7e 0x142c2bd493387a6) (w 0x1a5e36b8696926b 0x17fa11fc23f00e9 0x156414145ff8b8a 0xbce17980748507))) (q (q (w 0x7e40fd83a300ad 0x68412b8280926f 0x24ee2d3832c9273 0xc5249ec8af063d) (w 0x170c366493f85a2 0x250629785928b87 0x245a4a1c1a50391 0x1b5c2fe4917873a)) (q (w 0x2516287848c8bfb 0x251e1e885670811 0xc6a34cc90f0d31 0x13740ec490f859e) (w 0x162a0f7c1ef03ea 0xbc417944dd88b2 0x11341e883f085e7 0xafa4a5c0bf1293)))) (q (q (q (w 0x774161494d859e 0x254617187fc929f 0x1d24a9c18d0301 0xaf2181c303060a) (w 0xb4415b42fd85fa 0x25563318376860b 0x150a4abc59f0af5 0x76c17e49598a36)) (q (w 0x41417f82be83b7 0x24fa082c1db00ea 0x168c49a41db851a 0x24ee0b9893a85fb) (w 0x11aa49fc2e304e1 0xc724adc13b084a 0x227203ec07f00fa 0xaf203fc51b0976))) (q (q (w 0x138c29a821d042e 0xafc212859892bb 0x8dc1e3854a92bf 0x16b43308376846f) (w 0x24410880748b5b 0x9bc24b85888423 0x1d6426787688cc3 0x157c3b2848d0a06)) (q (w 0xf4c1fa49618aea 0x1764357863892c7 0x259615589268c73 0x26c4b3c4230225) (w 0xe84272838a92d3 0x19de36d867692d7 0x6ea4b1c43d12c5 0xd2a25ac4b5032e))))) (q (q (q (q (w 0x74139496d87ca 0x65c137496f8036 0x134c1e0836692e3 0x25d6126828092e7) (w 0x17ba4bbc1e103f9 0x1a4c2f94979915a 0x3b44bdc6cf0be7 0x25ec077497d8aea)) (q (w 0x9ba4bfc0370aea 0xc5a16fc19305be 0x61c0e04981858a 0x26160d0827c9307) (w 0x5444c3c03701e5 0x262e19e83de9313 0xc624c6c15d01d9 0x19941bb498f829e))) (q (q (w 0x263e163898e8ccb 0x18424c8c3c108f5 0x70418e88ad915a 0x265605889889327) (w 0x97a4cbc0bd04c9 0x1b2c30849998552 0x22b645681c08c23 0x15d24cdc28704bd)) (q (w 0x26760ab893d927a 0x170e2ba85c30c25 0x171e2e380d10c41 0x220a309c0c304c1) (w 0x267e44786218abe 0x26724d0c3510939 0x18a4d1c299045a 0xa6449e45d58baa)))) (q (q (q (w 0x17142fa49a5845a 0x17d62af888e8b8b 0x12422f7c6cb0bdd 0xd4425043eb87d6) (w 0x26a60688270934f 0x1032484c1a11211 0xf041b449ab88a6 0x33c06588a8935b)) (q (w 0x26c645989a8935f 0x26ce14582d1062a 0x1b224dac68d08f5 0x16fe1e085750b7e) (w 0x26de131855b07e5 0x9924dcc2271279 0xf0c1b349bb8ab6 0x26fe21e8428937b))) (q (q (w 0x15fa4e0c44d07e1 0x93c13249c389d6 0x199e3338376938b 0x25aa4e3c2a904cd) (w 0xcdc2be857b0842 0x27262b2855c92d7 0x1b2636486cb0d71 0x19324e5c0d101dd)) (q (w 0x16ac000464d8d86 0x7740c045ab8da6 0x273e27381e8939b 0x101a37cc6f900e9) (w 0x14bc25349d1818e 0xf042a549d38aca 0x275e33b86c493ab 0x92411f49d987fe))))))) (q (q (q (q (q (q (w 0x1dec25f8832847f 0x135425e878893b7 0x14542c449db93b6 0x12dc267883293bb) (w 0x278621182be93bf 0x18a2ecc6af0bb1 0x9ba176c2ed0c72 0x155c2054639831a)) (q (w 0x15ac2534405880a 0x174c36986008817 0x12b2300c06302c2 0x159c2cc46af8ad6) (w 0x279608982be93c7 0x13942c985590579 0x78415e49e789c6 0x1f4c37c49e984aa))) (q (q (w 0x27ae20f85948df3 0x1ab24f6c8e70d89 0xddc29386630daa 0x42d885f886ef) (w 0x77c0c045b18206 0x198e0ee82bc8bf3 0x8f6123823d00e9 0x18d2123c6db0c61)) (q (w 0x114c2cc46318c92 0x146411a890a8c6b 0x21fa356c5430a96 0x6f24f7c4cb09a2) (w 0x16bc00049f1832e 0x27ce0e682b48b5f 0x16624fac0d104e5 0x176403149f78ad2)))) (q (q (q (w 0x27e628d849e8bb3 0x256a475c02311d5 0x49c4b4495b8766 0x25a610b89ce824f) (w 0xd6a01fc021007d 0xcd41ac435b866a 0x11a61d9846886b3 0x14d229bc3b50a6d)) (q (w 0xccc1a64535876a 0x11ae1d9846a869b 0x14ca0d4c0250351 0x940d54533876a) (w 0x37e01180de8357 0x382071c02301c5 0xebc1e640e18046 0xf3e1d783ce879b))) (q (q (w 0xd2a010c0210079 0xed4108403d8666 0xd2e18089f68423 0x36206bc01b01ad) (w 0xe9c1e540d98036 0xd4e00f83528797 0xd5a1aac01f06a9 0x6401c4357803e)) (q (w 0xee00c803a8073 0x117a1a3c32f068d 0xeb4293445f8756 0xd1619783448a4f) (w 0x14a21e4c3a70791 0x740ce4529875a 0x67e00e819e833b 0x25b24bbc50112ed))))) (q (q (q (q (w 0xf4c4df496d8666 0x22d616288b4937f 0x25724bfc29b12fd 0xb2c4d1495d876a) (w 0x16fe26785be9347 0x4121bbc3ad06ed 0x6c4d7410584aa 0x22ae16488aa935f)) (q (w 0x5a000c5b50001 0x170400b45b58b76 0x5e2de80168b77 0x18a2dec5d700c5) (w 0x176c03145c18ba6 0x174e2ef808880c7 0x2222ebc5e30111 0x18140be40898bc2))) (q (q (w 0x82e30f820a82fb 0x10721ccc6690731 0x1a94270441d8d02 0x177e35484e08bb7) (w 0x5f2270c6a709c1 0x1af432d417d8db6 0x178e35e869c8bc3 0x16ea302c6bd0d75)) (q (w 0x1af404445bb8d7a 0x82e35e820a8113 0x19722efc6bd0bbd 0x1a4c33e461f8d26) (w 0x175e34985d68cb7 0x1072319c6d70c65 0x1b5c2ed441d8dae 0x196636586588bb7)))) (q (q (q (w 0x187200bc6cb002d 0x192430a461d8c92 0x1926369864e8c2b 0x17422e0c6d30b81) (w 0x1b542f245d18daa 0x18de36a86368bcb 0x1a12325c6d50c95 0x1b54355464f8daa)) (q (w 0x16be36a85ae8cbb 0x194a334c6d512a9 0x1b0c30446538d86 0x634480008c13) (w 0x1732031c68900c5 0x18ec30145cd8c76 0x183631d860c8c07 0x32199c3330019))) (q (q (w 0xcdc006437b86f6 0xe1e1c3800c866f 0x3219ac3350019 0x200c0064385870a) (w 0x19f6402800c8c77 0x32340c8010019 0x1de400646858f2e 0x1a4e412800c8d13)) (q (w 0x3234ec8150019 0x206400646a58eae 0x1aa6406800c8d4f 0x32355c7e70019) (w 0x208400646bb8f6a 0x1b0e399800c8d7b 0x32365c8110019 0x241c5400d903a)))))) (q (q (q (q (q (w 0x2e005838a8013 0xd4a1c5c6ff0715 0xcc41aa43538662 0xd5e198835686ab) (w 0xd521a9c3a906a5 0xea41ab43558752 0x19f6384867c86af 0xd621adc3b106b5)) (q (w 0x9c19a43598762 0x18ee383863a866b 0x1a021c5c7090715 0x1bcc34246818e06) (w 0x1a2637886888d0b 0x1a72349c7230d25 0x1bb4352469d8e2a 0x1a9e38c86a68d4b))) (q (q (w 0x2022354c70f0d51 0x1bf435546d38e1a 0x1aee37b86ba8d57 0x1b0a35ec71f0d79) (w 0x1c4436546c38dd2 0x3638d800c8d97 0x1aaa36ac4d512fd 0xccc1fa46d78012)) (q (w 0x1bb600486d28db7 0xfd237fc10f0709 0x96c16147078ab6 0x1c362ac82be8e13) (w 0x1c4612a83010579 0xfd2399c6ff057d 0xe123abc3a1073a 0xd6a3bcc25d04b6)))) (q (q (q (w 0x101e20284070ad6 0x1e5e12082af064d 0x7023dac19304dd 0x63c13747e78312) (w 0x1572400c7b5135e 0x73c15a480387b2 0xb1c1658792900b 0x12341ce803c9013)) (q (w 0xb143a8480d8922 0x1c9a3a6c8090e9a 0x152a404c2890516 0x17741ab4811845a) (w 0x60c0de48158752 0x184435c4819831e 0x26d2410c54b103b 0xffa412c3c10bde))) (q (q (w 0x24fa316c62d0cb6 0x26ba4aac0ef0c4a 0x22c4400497f831e 0x22aa4dac031005a) (w 0x1ed4091818f0092 0x17b445885fd04de 0x2435e48ab8bd6 0x64c4bf49cf8016)) (q (w 0x1bb600586ec92ff 0x20024fdc03712e5 0x2002407c80f1086 0x11ec1ef83a7065e) (w 0xb4018880f0866 0x203e05880f301da 0x27f600580090d49 0x27fe00580090f9d))))) (q (q (q (q (w 0x19042f78987106d 0xb44058814f131e 0x218c3a387e10ed6 0x94c12f4a019012) (w 0xa3c400893e9407 0x20944ca480185c6 0x2602412c1510866 0x22c44b84981844e)) (q (w 0x281e128855c940b 0x35a504c4eb0a95 0x35e04c81030bce 0x1a122f3c515094d) (w 0x75a505c0090016 0x242a506c0010c32 0x2e41304a0f877a 0x2e435e4a1184a6))) (q (q (w 0x280448882671427 0x280613483130562 0x16224dac9b501e5 0x64c28f826f11aa) (w 0x1fb400586d6942b 0x285e004869c8daf 0x11b41478151101d 0x8a402481f4901f)) (q (w 0x5f60e7817c9433 0x3cc0768031135d 0xf5c2ae4a1b851e 0x287e2b18880943b) (w 0x242a510c7ab0a1e 0x162428c845d078e 0x11ec46984570dbe 0x1a2c407889908ee)))) (q (q (q (w 0xa3c50a85eb0ce6 0x15fa339c43302a2 0x134c0e0480f9442 0x288e41b8a21806e) (w 0x152a512c60f051e 0x1b7c0db858b08e2 0x20044d788d312aa 0x61c0c18a1b02b6)) (q (w 0x2854429881f144a 0x1ad42f5822b051e 0xc40ad8088836f 0x117433385bd077a) (w 0x234c36f858b08ae 0xf1c2e944718c56 0x24fc40080e701d2 0x16cc23845d3851e))) (q (q (w 0xaec0e781d10b6e 0x3ec2e986270c66 0x2cc09781290082 0x207c0db80a9015a) (w 0xa3c50a88530e3a 0x5c1cc40ad8456 0xef4218804f0686 0x20042dc802d0cce)) (q (w 0x5e147893f019e 0x22402580451141 0x56c1e380f30be2 0x5a022c22b0062) (w 0x32c0228801030e 0x11ea00bc28f127e 0x199c04484310d1e 0x20042db8041078e)))))))) (q (q (q (q (q (q (q (w 0x2cc07380e9025e 0x115c28c80170152 0x162c2c480cb031e 0x22c4473893f04de) (w 0x214c38e881f015a 0x5e115828f142a 0x19cc45589b501d9 0xb2405881510866)) (q (w 0x11744854045851e 0x270c00b404f88ae 0x207c40780450ed6 0x169444588530e3a) (w 0x169c43c859f111e 0x5e43187470ff6 0x17ec0eb81030575 0x11603185d90c32))) (q (q (w 0x22609c81410851 0x15f200bc0170af9 0xb8c44780ad8b3e 0x1f8450087fb002e) (w 0x2ce32c86b8802f 0x5062de865306a9 0x19a20dbc51b0b11 0xf0439a41cf8a32)) (q (w 0xf0c1dc804e83af 0xc5c36c81b68687 0x10c4333439985ae 0x23441fd43b9885a) (w 0x12ac10d853488e3 0x1a4435f421b894a 0x2c00486ba8b67 0x53c3b145d38f76)))) (q (q (q (w 0x138c29945fb82ba 0x189e16b84dc8c33 0x26542f686751315 0x16f2319c0b10866) (w 0x32339c2db05ba 0x2132407c0090016 0x31c14248ab895a 0xb5c4c748d1831a)) (q (w 0x262e287857e92ab 0x574447859d10f1 0xa544c0831f05ae 0xe6444349b5858a) (w 0x28062b4856d111e 0x26d432086111445 0x7ca50ac2950466 0x69c0208181039a))) (q (q (w 0x109c19980c50256 0x13f42ae89cf013e 0x1244246839d09d6 0x934132871f10aa) (w 0x16e406485b6813f 0x147428b84190cce 0x152c2a289cf077a 0x143427e8237131a)) (q (w 0x16742bf887909d6 0x221c25d8399111e 0x207c13280a9013e 0x93442a88530e3a) (w 0x19042f7863f0c36 0x28044da86430c0a 0x60c14a8233058a 0x27e3a38a15030e))))) (q (q (q (q (w 0x1eaa064c4fd0afd 0x27e3f0898b013e 0x287a1ccc8f30a89 0x27e3e48863013e) (w 0x273a2dbc50b0afd 0x215427c8509143a 0x189c437856f0afe 0x89c4da863d11ce)) (q (w 0x21e444785b70f56 0x27c44585a30b36 0x1f2412687e10e8e 0x199e14e825e813f) (w 0x1f24126809f0ff6 0xb9c2c5409f8afa 0x263628d858685cf 0x6da00bc017013d))) (q (q (w 0x24344409f85ae 0x1e324dac77f0016 0x147c2c44017802e 0xef40e74a0185ca) (w 0xb9a0e7c54b0a8a 0xf1c2eb42e788ba 0x161a2ebc031046a 0x175a50ac3ad0756)) (q (w 0x169444645d782b6 0x166c3fc4a1d8b3e 0xc5a511ca1d0ffa 0x213a512c22305a6) (w 0x199a421c8430b46 0x169443b4667849a 0x167c3f54a278b4e 0x540e04a2990ae)))) (q (q (q (w 0xeac23c4a2b805a 0xcdc2ae4a2d874e 0x28c64678574945f 0x1344119892f0ae9) (w 0x28ce287887e925f 0x28d61c8838f07bd 0x28de1d383ad0a91 0x28e62ce859b10ed)) (q (w 0x28e444685a310f5 0x248649087fc9473 0x28ee2cf85a710f5 0x994133824d0561) (w 0x93414e8260947b 0x6c00c80f0947f 0x10b621684769483 0x2602521c3131479))) (q (q (w 0x52c4974a4585ae 0x2672523c29705aa 0x3c0df4a49858e 0x55c18c400f8376) (w 0xf1c2ea4a4b858e 0x11ea0e7c54b039e 0x143c2494a4d82aa 0x29460548a3c949f)) (q (w 0x294e17582e90ba9 0x1e5252ac561002d 0x24f252bc22b0466 0x134414d823302ba) (w 0x1da4281876494b3 0x1ea428187a494b7 0x28ce2858a3294bb 0x2124284800b142d)))))) (q (q (q (q (q (w 0x21444074a1790fe 0x297e281850d101f 0x29862858511101d 0x298e018814d01e5) (w 0x299636b85090ff1 0x285a114c2290381 0x140c2bc4a1794be 0x10dc20c86ec94cf)) (q (w 0x193c2cc845308ee 0x15142ea83bd0a2a 0x144428082370a96 0x1ef42bf856909d6) (w 0xb4416986910c0a 0x1b3c366879f059e 0x15d416282c7125e 0x8cc52c815d148e))) (q (q (w 0x166c3f7885b10c2 0x20f4385859f0b3a 0x1bb211bc29b1076 0x28c432046ed907a) (w 0x73a523ca451463 0x239c3028a0105ce 0x216c2ba86c50d9a 0x106452387ef0b4e)) (q (w 0x1e7c43086ed0456 0x32428785030a1a 0x1c2c275855f10ba 0x219414d883b100e) (w 0x8de3ea857f046e 0x20aa523c15d0631 0x217211bc23709aa 0x114c2c54a598abe)))) (q (q (q (w 0x1cec11b857c94d3 0x9c211bc01714aa 0x61c0284a5585c2 0x6fa535c1f103e6) (w 0x5e40df4a6d833e 0x5642de41798382 0x62e303818a94df 0x181e137897f04e1)) (q (w 0x25fe0c1818f0375 0x26924c1c02d1305 0x15843c04a71829e 0x29d6267877a94e7) (w 0x29ca53bc8af062d 0x242a00bc017046e 0x29e642388130e26 0x29ee1d383ad0a85))) (q (q (w 0x1aea53ec96f0de9 0x2e43654a7f84a6 0x14642c44a818ec6 0x148e29185889507) (w 0x94c542c2510019 0x9443494a8784ca 0xaea544c26504a6 0xb8c2c442bb85c6)) (q (w 0x2a3612886c29517 0x2a3e12982510f9d 0x992548c15d063d 0x9b40df4a8f951e) (w 0x1bac3aa890a9527 0x2a5e2968590952b 0x7040c5c5ab0315 0x29560678a548b57))))) (q (q (q (q (w 0x1a9a54cc0b90da5 0x1fa254dc7670172 0x13544184a9d89aa 0x94c2ae4a9f8996) (w 0x23540db4aa187b6 0x26a2551c2e312e2 0xb8c46ac4dd11aa 0x94c12886bc954b)) (q (w 0x237611988dc954f 0xea451b80b306cd 0x93413140b3874e 0x2aae05c82649553) (w 0x261a316c62d04e5 0x2ab614a80b1029e 0x161a557c28f1549 0x17bc3464ab188b2))) (q (q (w 0x2ad647985429567 0x3044e24ab78b0e 0x1a8431789709573 0x13040cb82890942) (w 0x12d4502860e9577 0x9641994abd8312 0xa841404abf84ae 0x2bc0794ac1849a)) (q (w 0x28c07140af805a 0x38e1a683ee8147 0x12740ca85dd06a5 0x93413e45dd893e) (w 0x2b160bf81e89587 0x2b1e12e8107057d 0x2b12331c25b0cc5 0x17bc0794ac58426)))) (q (q (q (w 0x2b2e30286429593 0x1f7a566c44b13fd 0x2b3e3e884cf114a 0x101a456c8ad063d) (w 0xcca568c0c708a6 0x98c4db825304a2 0x18b61a8862c936f 0x1f4c27e850d13fd)) (q (w 0xfc41cd834c95a7 0x1a3e2f0868e95ab 0x16ce23d85b30a95 0x2b5e1298251070d) (w 0xc7256cc6410629 0x1f6a56dc9711166 0x2b763ea8563101a 0x2aea56fc5030af5))) (q (q (w 0x239c26e4abb86a2 0x1f4c21e8acc95c3 0x2b8e1e8855c959b 0x1d341168acf1279) (w 0x53c14c89450f26 0x22943ef89990f9a 0x1d4439687cf04a2 0x1f5406180c10176)) (q (w 0x1f842af85610fb6 0x161423c47cf951e 0x19043468549063a 0x3cc2f885ef0c0a) (w 0x8cc01b83c109a6 0xdc564458582ba 0x29c63a68a708be3 0x1f6436885c51311))))))) (q (q (q (q (q (q (w 0x1f342be85a70aea 0xfb428187df14e2 0x124424687930ea2 0x1f444a280c309aa) (w 0x158414d87db0faa 0x2a3c05487e10abe 0x2b723e7c7cf0ee6 0x2a3c3e7872d0182)) (q (w 0x15f42808acc8f9f 0x55c2d947e18af6 0x16122d9c4330782 0x8742994585852a) (w 0x1a7c32d83fa94e3 0x57446c469f893a 0x2a3e21e857c91b3 0x1522564c4ef0a89))) (q (q (w 0xc72566c3c109a6 0xf1c50748f791ee 0x2b3e21e83f0941f 0xc72238c35108e1) (w 0xf441f74add82be 0x127445c865695cb 0x173c0284ae786c2 0x13f424640518b82)) (q (w 0x2bae1e0847895d3 0x95c2b681a70509 0x2bbe06183f095db 0x128a4d0c51b1341) (w 0x12e44ac4af1831a 0x25e407849598782 0x146448549798632 0x11544854af38a3e)))) (q (q (q (w 0x146c1cc445588b6 0x2a4c0784af5836e 0x2a4e14785c50c2a 0x24021ccc3990b11) (w 0x31c20349018186 0x3441a883fe95ef 0x162c48d847695f3 0x2bee32d8af89237)) (q (w 0x37a316c0d10c59 0x63c454413f827e 0x18944d448a98326 0x2be633b8af88c4b) (w 0x71257ec52b094d 0x15fa57fc24b0552 0x2502580c44f0a12 0x16f24a0c59b0aca))) (q (q (w 0xa9c4a14b038c12 0x1f863f087929287 0x2c16217845708e9 0x90615782411275) (w 0x11da49dc3c108e9 0x10a2583c42f08ae 0xada1edc3db0136 0xaac4954b098592)) (q (w 0x8640c0492b84a6 0x13e44e74219842a 0x273a585c8550a12 0x2c3642a84fd0a1a) (w 0xf44207844301c5 0xd4422c869e961f 0x9ee141827a8d3f 0xafa141c75d13f9))))) (q (q (q (q (w 0x23c0e449fd849e 0x95c19a408f838a 0x2c4e23185949623 0x261a070c13701c1) (w 0x164209bc15d052a 0x162a58ac3b50766 0x2c5e52985d508ba 0x7a258cc4e503d1)) (q (w 0xa2c3e54b1b842a 0x2ec1994b1d8ffa 0x6da58fc3f107de 0x8b43d34b2185c6) (w 0x10ac2be4b238fee 0x1aee12886ba964b 0x14942c44b2784be 0x284070452585b6))) (q (q (w 0x1a6634c854481c3 0x24224c2c2571309 0x29fc12f490984ae 0x94c35d4a7f9222) (w 0x8c01282808d77 0x2b5656a83f29653 0x74628b81d109c1 0x9f2270c5630e81)) (q (w 0x72209ec281027a 0xd0445040218042 0x12cc4d34b2b8676 0x2cb61e18478934f) (w 0x2cbe1ec80dd0819 0x860d0808f0041 0x2422047c34d07e9 0x93c3e74909800e)))) (q (q (q (w 0xa2c1438a7e9663 0x2cce0d184a694ff 0x266a59ac2871221 0x29fc59a86ab04a6) (w 0xd6601383589337 0x38253fc4fd0af5 0x2ad42c64b358ade 0x2cde2158474956b)) (q (w 0x2ce6177825504f9 0x2cee15f89670afd 0x2cf61a8867707fd 0xe243998b1b0585) (w 0x43e087825d000e 0x1cce43183d110dd 0x1a4a46ec29511b9 0x28465088b1b9222))) (q (q (w 0x216400580090d25 0x18b60cb862c967f 0x12325a0c5010af5 0x78416144f789ee) (w 0x241605489049687 0x6ea312c62501d9 0x6aa5a2c4bb0466 0x9c1ad4b4782fe)) (q (w 0x273e42a89ce86b7 0x282a4ffc7d313fd 0x28cc52e4a0b8f3a 0x248651d892094bb) (w 0x298251dc4fd14bd 0x30c54c4a5f8a02 0x2a66281848a94c3 0x2052597c56f165d)))))) (q (q (q (q (q (w 0x94c5554815803e 0x18b6147862c9557 0x2422257c4af1341 0x6b411b4909800a) (w 0x26863ad8a94846f 0x13a497c297125d 0xa2456d404f8756 0x22a600e88a8952b)) (q (w 0x283a22ac3ab08a9 0xeb45794a0f874e 0xd0e1d5834295b7 0x181a579c32f1655) (w 0x29ec3564607851e 0xec41da84a88d5b 0x9401384a894f7 0x43e001810e9657))) (q (q (w 0x15e25a4c24d0d75 0x14ac2744b4b887a 0x179a27dc1e109f6 0x13343f345e7831a) (w 0x273612d89cc8fcf 0x98256cc61115b1 0x8541864b4d817a 0x4f609e827d0302)) (q (w 0x15d210ac4591235 0xdc0784b4f852e 0x220c16c87c296a3 0x17642f480d896a7) (w 0x17a612788c681b3 0x15ea5aac25104c1 0x139415e4b5789f2 0x2d6e08582be96b3)))) (q (q (q (w 0xaf25aec29b0ee1 0x1ac20f2c2f103ca 0x2cc413242f180c6 0x2d7e0f387088d63) (w 0x15f201fc03f012d 0x27b426e40978892 0x2d86192801693db 0x115c2c3853b08e9)) (q (w 0x11d40ad804e96c7 0x2d9629d851f08f6 0x1de60858779129d 0x174e21e844b0ba5) (w 0x9ba4a7c24f04c1 0x22c02c4b6785c6 0x26f202cc129025a 0xe842be408b806a))) (q (q (w 0x133441a412d8af6 0x140400549bd90fe 0x8641874b698a22 0xc0c3848139020a) (w 0x1412d805505e6 0x3445a8405583ba 0x1e141198876820b 0xbce0d189cc8433)) (q (w 0x22a02ac0550cc5 0x2da40fe408b86ae 0x143bc81dd00aa 0x7f64a9826e80ab) (w 0x20d2181c0bd04cd 0xac412f47098c5a 0x254e4de878a8ef3 0x2c524dec2a91221))))) (q (q (q (q (w 0x26f43f649cd8b3e 0x2dae2cf859696a3 0x11242424b6d85ea 0x2c520b7c5a702de) (w 0x41c33e4b158aca 0xec425241078256 0x9ca095c3b50ada 0x2ec33e4b6f8196)) (q (w 0xc3a5b8c24f04ca 0x53c4d94b738b06 0x2dde14f88d696eb 0x16625bcc59710b1) (w 0x93c1614b7b859e 0x2dfe06089c696fb 0x1ce25c0c56f1191 0x104c0a18841020a))) (q (q (w 0xecc23f8485081e 0x1aba082c443075e 0x25c4137884d031a 0x99a242c3b1076a) (w 0x65c13a4b838542 0xecc2078b8084eb 0x93c4cb4b818762 0xafc0938264932f)) (q (w 0x292a5c2c24f00e2 0x26c1324b8785a2 0x934150825e9713 0xecc1da8b7a9717) (w 0x2e361a8882896f7 0x157c42488a510a1 0x2b8431e484990aa 0x12144d4884090a3)))) (q (q (q (w 0x2e460bf81a8971f 0x22aa5c9c9270f9d 0x9443dd81a90c5a 0xec403983b5049a) (w 0x22ae12f8559035a 0x12b25cac24f0c25 0x9bc426818d0aca 0xa5c1d883b512e2)) (q (w 0x2dc0894b9790aa 0x34439c8265017a 0x21040cb894d04e6 0x15942b389ff109a) (w 0x2e5c5bd82d10ab2 0xe04038838306f2 0x15d25bdc855052e 0x2dec5cbc8b10d8a))) (q (q (w 0x215414b884909a2 0x2e66268857496f7 0x2e6e42a82971092 0x21025cec56110a9) (w 0x1ce415888291156 0x110c2408413081e 0xc740a18b9d107a 0xecc5cd86d10c8e)) (q (w 0x8cc18981ad075e 0x9a442a82971092 0x55c49748ab85b2 0xe0c1bc88fb0506) (w 0x211442a88490702 0x2e7e2b0883c9737 0x16a416c88551736 0x14e45bd88591156))))))))) (q (q (q (q (q (q (q (q (w 0x15f2455c8490626 0xb5c4ff8b7b970a 0xde45cdc8590b52 0xc4c29c83810706) (w 0x1b4432388d9059e 0x134442287390aea 0x21544248233052e 0x1ce446c82cf13ee)) (q (w 0x211411983b3076a 0x13442ba86d10c8e 0x236642a8849052e 0x27de1d983b513ed) (w 0xe0c1bc82cf1736 0xc4c42485390702 0x2e8605e8b829737 0x2e6c18e81570506))) (q (q (w 0x15d4368864711b2 0xe041c18379108a 0xa5c424823309a2 0x231c11b48d990aa) (w 0xa0c12684491742 0x50c3238317058e 0xde42ba892f0da2 0x8cc26883810706)) (q (w 0x236442a82971092 0x2e6e3e988ab0f76 0xecc2408443173d 0x12060a18855075e) (w 0x104c5cecb9d1079 0x2364424892f0902 0x2c0c0cf448190aa 0x1c141d2851b0a3e)))) (q (q (q (w 0x6fc0bc85891092 0x239c30a8829006e 0x1b14368814902b2 0x120439c8575125e) (w 0xed45cd834b10b2 0x212411984d10766 0x22ac3dd8855052e 0x67e518831682b3)) (q (w 0x1ce42b088bf1079 0x2bb45b8434b90aa 0x13ac2a2851b109a 0x110c5c0857f01c2) (w 0xafc4fb88591092 0x1b343028b9d04aa 0xd2c07282970aea 0x27dc42c82d713fe))) (q (q (w 0xb3c1c1838106f2 0x2154268823311b2 0x22ac3dd81591092 0xd2e22c83fc82b3) (w 0xe9613e8b3504f5 0x12060ac86670fd9 0x46e08e811b08ed 0x20a436885c50209)) (q (w 0xa4442484d10aea 0x169c42a84810f76 0x4165ce81590fda 0x216208ecb8f0e71) (w 0xed416782e316d6 0x167c58a47058766 0x213442084dd10b2 0x22c43828971090a))))) (q (q (q (q (w 0x21142ba86c511ce 0xa4442484d1020a 0x5643f684810f76 0xed4357448590aa) (w 0x27e442646af8762 0x9cc06888410d5e 0x15d436288b91162 0x2154148884909a2)) (q (w 0xed41d98b6d10b2 0x2e443dd81590fda 0xb3c03981ad057a 0xde424289ff049e) (w 0x20f624083830702 0x2134357834b1081 0x1b1433b819704da 0x134408288450aea))) (q (q (w 0x216442a82911092 0x1fb41da83b316da 0xaf45c887bb02b2 0x93c1678073035a) (w 0xe041bc848513fe 0x41641e84810706 0xaac4958b4d0225 0xb3c15f81050e72)) (q (w 0x93c0ac87ed00e2 0xe041bc848513fe 0xc8449341058706 0x4144b2811c84db) (w 0x1b14458848513fe 0x12043dd82910aea 0xe0c1bc81590fda 0x212442a84d10702)))) (q (q (q (w 0x4764548272820b 0x56605e82ab04cd 0xecc1da82f50b31 0xe0c1c0837913fe) (w 0x12161a883fa8903 0x12b2095c12b1099 0x4143bf483d834a 0x1dfe2b788ba820b)) (q (w 0x4141d883b51079 0x4141518ac2907b 0x23665c688409157 0x128c46c8b2f0cf9) (w 0xec41d988ab031a 0x12dc4c286c51172 0xa8c41e884d0a36 0x21244fb8859020a))) (q (q (w 0x44c0b784168947 0x101420683d907a2 0x1c41d783b311d6 0x103241ec3b10702) (w 0xafc2ad825d01be 0x37e1d880710766 0x37a455c70504dd 0x27d442040df907a)) (q (w 0xa4c45587d301be 0x20f60c687bb0e72 0x22ae4de892b0cf9 0x1b144588105107a) (w 0x22ac082483d8946 0x16640db88589157 0x26a442086af109a 0x1c1445587390526)))))) (q (q (q (q (q (w 0x22c442483b3076a 0x128c3dd86c511ce 0x37c4204705907a 0x236639c87bb01a2) (w 0x1c143e985a716f5 0x26141a58844930b 0x236433b80df1082 0x1c143e9848110b2)) (q (w 0x1e5a06fc6c50946 0x28c20181e901ea 0xafc160855b04b6 0x1cc03883830766) (w 0x1522051c1050762 0x12dc28d88290782 0xec41da84ad109a 0x2114193821f1092))) (q (q (w 0x284089816f02d2 0x1c41d783b30146 0x28608282af0702 0x2d440b4879703d1) (w 0xecc20683d90226 0xe0403980710706 0x28e18981050762 0x4141208ab11089)) (q (w 0x212428d86c511ce 0x3d45a881e881eb 0x4140398383109a 0x28c4208a7b0626) (w 0x96c12e867c8147 0x2102051c0a3057a 0x10340f4884d01ea 0xb042ad825b095a)))) (q (q (q (w 0x37c05080a3057e 0x1c143e9848110b2 0xecc1da84a3107a 0x18141d880730706) (w 0x266408240a18d9a 0x28605085590147 0x28a06fc8ab0e71 0x1cc1348311049e)) (q (w 0x28e03880a10b06 0x28c3dd81b70255 0x28416786c511ce 0x71408240a39092) (w 0x4ae14989a881eb 0x37a0b4c3c71499 0x1eec2b388410256 0x28c42c82f7139a))) (q (q (w 0x1b1445880a1059e 0xb5c4fb88588143 0x167442c40a3859e 0xecc1da89e281bf) (w 0x10342b385a882df 0xecc20283d1081e 0x71642485390762 0x2dc409381dd16f9)) (q (w 0x243a093c071138a 0x1e745c2822d0596 0x55c4248127824e 0x1d743f68443108a) (w 0x28c3dd4241889a 0x2de2051c1db0636 0xecc1da82cf05ae 0xabe12687ba83b7))))) (q (q (q (q (w 0x292c143828d04be 0x15dc12087d303b6 0x1d743f68443108a 0x15c0ff41db889a) (w 0x28c10f822d0f3a 0x1a41bc87d3058e 0x76c093875d1092 0x110c3ae884502ae)) (q (w 0x2e7c42487ed089a 0x1a605086d10c8e 0x28e14682d1062d 0x2382093cb770209) (w 0x2b1453d884d096e 0xe0c2c1830f057a 0x1e74116807300e2 0x21020edc8490fda))) (q (q (w 0x3b416780d102de 0x1674422815d063a 0x99405481db10b2 0x1714323879d045a) (w 0x212436686050da2 0x93c3f687bb051a 0x249c156873909d6 0x71420b41db820a)) (q (w 0x31c0688841080a 0x1674422815d01da 0x1b442e283b10766 0x71639c87ed051a) (w 0x26c0898125020d 0xaf415f866303ee 0x271405481c5061e 0x15f449382ad03b6)))) (q (q (q (w 0x1cc038824f0afe 0x49c3dd81050702 0x97c2ac84ac820f 0x21040958739055a) (w 0xed404f884d0d5e 0x212447381050762 0xa34168826f031a 0xb1405141259162)) (q (w 0x37c04b41c5845a 0x1ce40ae8845024a 0x2aac08a8129017a 0xc7416381430eba) (w 0x1b141c080710146 0x41c3e982d1051a 0x1fb403481270f76 0x25e36886470142))) (q (q (w 0x494420816f10b1 0x244415687391352 0xa344588aab0cfa 0x37e08287d305a2) (w 0x263c39c82ad01e9 0x25c10f80df0eba 0xc2c168826f031a 0x1eec14681070fa6)) (q (w 0x2843f68069024e 0x22c4082807300e2 0x215436886470d8a 0x1c647381b680d3) (w 0xa4c3f686670f75 0x20a426785750532 0x1ce42a884900d2 0x1fb4131828d055d))))))) (q (q (q (q (q (q (w 0x15d414388ab0182 0x1cc39c8829099e 0x2e7c42a884900d2 0x954140406990aa) (w 0x13cc1b784f480e7 0x1eac2db888a812f 0x10f422582828143 0xe4423c40df889a)) (q (w 0x11343b540f588ee 0xf5c474410590c6 0x456064821a820f 0x49621e844b139d) (w 0x25aa03ac06900e9 0x1a411e412780d2 0x2e034800a82df 0x152004c0690011))) (q (q (w 0x1a45b4405580d2 0x1a6034823e83b7 0x7de23d841b08bd 0x124a09fc13f0805) (w 0x112c36b41ff87c2 0x8fe1168a90847b 0x1bb2120c2cf04f5 0x11243af4281887e)) (q (w 0x9413d42af90b6 0x9c204427b8046 0x134449e430b8046 0xc6e2cd8a668623) (w 0xc9e26a84d11069 0xd2e3fc84f914c9 0xc421b7c00b0d01 0x10f44e743118466)))) (q (q (q (w 0x15e21bcc57d025a 0x2c35343818a1a 0x2c19943838012 0xe461a4838b0012) (w 0xebe004800b0d95 0x103c2ae8abf15c9 0x1aa21d8c44307a2 0xe021d9c0090016)) (q (w 0x9645884381888e 0x112c21e8b3e876b 0x6941da84aa87c3 0x133c2618830876b) (w 0xc0412a82848807 0x21fc264883488bf 0x112c1d744818806 0x13262cd857c8947))) (q (q (w 0x124a1dac3b50ab9 0x113c4e744f389fa 0x14440f444f5887e 0x19f628089ce8b6f) (w 0x1642354c4cf06c1 0x8cc56646af8b3a 0x7260d081c88e0b 0xeba39cc0950aa5)) (q (w 0x1a723aec7a30a02 0x1b0a3cbc0090016 0x13d43b5479d8012 0x245c04a83ce8f77) (w 0x25654c85510aa6 0x5c60b8816500e9 0x124a2a9c4d5169d 0x140c04a44ff89fe))))) (q (q (q (q (w 0x1e76005879c812b 0x2ec51747d38896 0x20a606189488fdb 0x69409ec24d0279) (w 0x256c597483d853e 0x29e1ec80dd014e 0x189a06ecb0b0afd 0xb5c1ecca4b0db2)) (q (w 0x16cc275857a8db3 0x222c2d4823309a6 0x1af22d9c8790ff6 0xf454c4841816e) (w 0x52e0a58476807b 0x2a6427e85a90af5 0x2a642d48928908b 0x15fc28585a89093))) (q (q (w 0xe7e1cf834c909b 0xf2426c84d0af9 0x2126424839b8736 0x16f433982230639) (w 0x2126424898a8ce7 0x21562ba88af1495 0xfea0a0c3a90281 0x554596485988b2)) (q (w 0x22be2b0885a9157 0xc7a46cc56110c9 0x20e2470c297044e 0x135441748e989aa) (w 0x84c0d5490f8aea 0xaf20d5c285057a 0x10020bfc28502fe 0x2672200c01b003e)))) (q (q (q (w 0x6aa48bc2cb044e 0x113c59f41ab82fe 0x15f428185a89293 0x2164405496b8afe) (w 0x84c5a348598662 0x2736113879e930b 0x216c2b1880d10e5 0x27de2b0888e93eb)) (q (w 0x1b6a053c259014d 0xd441b24259866e 0x27e62af887c8db7 0x30412682a704c5) (w 0x236646c888e854f 0x6aa216c4570859 0x10ac4b541ab84aa 0x293606f875e93ff))) (q (q (w 0x2382532c08708f1 0x225c48548e18596 0x15843f74a7b81ea 0x2aae2af88729523) (w 0x212649488490b51 0x8f2539c0c114e5 0x22f4457423d887a 0x270605f89c0957f)) (q (w 0x15f42bd8b5909e9 0x22042b0885c9587 0x2c462af888a9607 0x218a58ac55f110d) (w 0x2c0c2b18b2d8abe 0x2cd62b08860965f 0x221c5a3c56110bd 0x2d3e45c849e969b)))))) (q (q (q (q (q (w 0x1b325a8ca1f10c5 0x27143d745e18bc2 0x2dae16c82d716d3 0x1e325b6caa704c9) (w 0x1b125b8c7810ac2 0x15843de4b79940a 0x1f0a5bdc7c90f7b 0x2a443fd4b7d8abe)) (q (w 0x2e0616c8b789523 0x1b4a07bc0f704c9 0x2a9c12882530ac2 0x63425440f781ee) (w 0x29925c6c515170b 0x13e44da40838106 0x2e3e127855c94cb 0x276c44384c1106d))) (q (q (w 0xece27d83b29737 0xc0a4c0c6471301 0xa5c3e440f781ee 0xa443fd43038512) (w 0xcda181c3030f62 0x245cec00b0716 0xd345cfc96307ea 0x25ac1d185a909f2)) (q (w 0x3e42bf812f11f6 0x99c1d1c44d017e 0x2dea05fc0f7017e 0x141c4e640f79716) (w 0x24bc3238861063a 0x21742a981570da2 0x15842af882b0ebe 0x3dc16c8b8b0606)))) (q (q (q (w 0x141c3d549cd817e 0x15ac31c84a69747 0x18f444385151162 0xb2c18e8a951196) (w 0x2d445d182d9044e 0x2e2c18188370b66 0x1dac0ab886301ee 0x21ba2d9c0bf139a)) (q (w 0x10cc0ab85b3042a 0xb644e688630ed6 0x1d7a10ac0bf01ee 0x158c3b245b38ac2) (w 0x8545b84563901a 0xb2c18b42159522 0x54c18e4639844e 0x22cc5b341538462))) (q (q (w 0x85610a89f48463 0xb644e6c9ed0aa5 0x1dac3a587610eb2 0x25ac5be4a958e9e) (w 0x1b3c34884770856 0x1efc3db84590aa6 0xeca5d1c1570f92 0x1e84426843d0896)) (q (w 0x191c52586390fae 0x21b45bc86d110d6 0x55c437892f0aa6 0x27b42ba43b385b2) (w 0x2baa5bccb9b110e 0x49247bc23311ee 0x1f3c3d580a109f6 0x21444458a4b0c72))))) (q (q (q (q (w 0x55c16c845911ee 0xecc55d8b79139a 0x27fc41843b385b2 0x20b422c855f1236) (w 0xc0c0ab83b3106e 0x2fc54a8ba305b2 0xece5c582150822 0x157c48d89ff0f0d)) (q (w 0x1e0c16c845910a3 0x55c1d987710f1a 0x104405f8b8b152a 0x211436b43b3842a) (w 0x25ac1f3843d0896 0x21160cb89a687cf 0x1b5c26c85271561 0x10ac21e844b1276))) (q (q (w 0x1fac2dc86b308b2 0x2b1425448f78df6 0x21342d484f90a9a 0x1fdc47b857d0afe) (w 0xaf41f387f5108a 0x239c45c87f10f62 0x15d436786910d8a 0x93c18187fb09aa)) (q (w 0xb8c17582e90f9a 0x1a444558ae1059e 0x11642ba86c50d9e 0x1fc43f4830309aa) (w 0x1ec43ba87530ff6 0xd6405f8b8b0766 0x27ca1d9c2150822 0x14ac3ec84e9058e)))) (q (q (q (w 0x14042bd85a909f6 0x128a1f3c7f305b2 0xf9c42684a3887a 0x1e8c43a86c5048e) (w 0x1b4432382d90c72 0x1fcc43c82890aea 0x13542ba86c5140a 0x21e441782d90512)) (q (w 0x1f043c287f30ec6 0x2e2c05f82150766 0x156c4e88270817f 0x1e7c4c086d0842b) (w 0x20ac42487d50aa6 0xb6452c8303132e 0xece07b85611716 0x2dc41d980bd16d9))) (q (q (w 0xf9e58585a88767 0x16cc3b548458afe 0x1e7a1d9c3b30b67 0x2184323850711c2) (w 0x20ac2a9892f0da2 0x158452c82d902ae 0x1eaa424c3b301ee 0x23b247bc639128a)) (q (w 0x102c44348ed88b2 0x9bc4b88515031a 0x1a44476886f0b12 0x18f432288b111ce) (w 0xb64424886311ee 0xecc5c5830301ee 0x3de5b8884916a2 0xece23d807b023d)))))))) (q (q (q (q (q (q (q (w 0x44a07bc0f71521 0x8c452548498272 0x2b6c2c442318f9e 0x23de28d8b4e91db) (w 0x22c44738a690429 0x1b142b58ae3042b 0x26064a589610ece 0x292c4cbc0c10d61)) (q (w 0x12324d3c6d10c8e 0x2ae411849cd9476 0x1f2416c8303032e 0x85431e42318ed6) (w 0x15745c787cf1496 0xb6411888870ad6 0x252c1e887c90ed6 0xd0c23d42158606))) (q (q (w 0x239c348852508ee 0x15ac36286cf0f8a 0x13643db855d0aa6 0xfc435d842b0ba6) (w 0x1ecc3a780c102ae 0x8c64a583d10dea 0xd4c22e86530ce5 0x54c50a858b003e)) (q (w 0x178c31e86df0942 0x18ac45888d302ae 0x2e044b8855312c2 0x54e16c8197097e) (w 0x15ac1858ad70ab9 0xfcc21e83911066 0x269c2a980c107e2 0x94434e430b87a2)))) (q (q (q (w 0x21f42b5855d04a6 0xb640a989810616 0xc0c10a855f0462 0x252c1e883f91716) (w 0x1e1a0a9c0f7017e 0x112c4da855f15d2 0x1e3406083f1087a 0x3dc1e880bf02a6)) (q (w 0x856568858a82a7 0x8c645888e704e2 0x1b7c46785530f6d 0x189c5b4430b8f92) (w 0x1dc43df80c10616 0xc2e0a980f71716 0x1d82313c44d12d5 0x20b2315c96113da))) (q (q (w 0x239c46784dd0aa6 0x1f3c525863d0c82 0x304313862b138a 0x18ae5c5830305b2) (w 0x64c0a081b115b9 0x226c1fd85530aea 0x196c467826f12e2 0x1b8c36f86470c5e)) (q (w 0x1c4c22c84dd0dca 0x3dc2af862b10d2 0xc0c18582d902a6 0x21142be462b9716) (w 0x19ce4e0844d07a6 0xddc35983bf0b71 0x265a35dca0f0a4e 0x21bc339876b07b2))))) (q (q (q (q (w 0x2fc5c583030c56 0xc2c16c815301ee 0x16a42848a6487b3 0x11341e9857d0afe) (w 0x55c428462b9382 0x1e0c22c862b0e96 0xc2c16c83d90f1a 0x54e0a980f7017e)) (q (w 0x1e92185c25b0ab9 0xb0a1ecca0b0192 0x99a315c2bd1092 0x85449f46738182) (w 0x15d411886c4842b 0x1bf43d887e909aa 0xf445c583030ff6 0x1bd64e287cc8463))) (q (q (w 0x30411887bf85c6 0x1dd45c587b1017e 0x15d205fc0f702a6 0x1efc5704231953a) (w 0x1fc406082310d8a 0x1fec3d880f7017e 0x2e2c0a987750606 0x3de22c893a817f)) (q (w 0x27d20a9c56110f1 0x2e5c4b84231817e 0xa2416c87bf897e 0x21e43c28b8b0f82) (w 0xd62419c0bf0fe6 0x63425384a90ad6 0x232c458851504de 0x1d8c31c82cb0c7a)))) (q (q (q (w 0x89c2af88730c4e 0x2e2c3e0828905b2 0x1fcc43c82310f0a 0x189e05f883310ea) (w 0x15ec2d485071555 0x1e8c42684a30a02 0x8c405f88790c4e 0x55c1658318817f)) (q (w 0xeb41d5858c8463 0x20ce05e88c28c4f 0x99a422c8a516a1 0x98a420c9111082) (w 0xab44204849954e 0x1b4a428c0bf0ac2 0xab444dc911125a 0x214605f88511197))) (q (q (w 0x57c18e808708f5 0x52e22e814a810f 0x131427783c11021 0x2f448886a482bf) (w 0x214205bc267016e 0x26da408c0bf118a 0x90c02b48518e3e 0x14040f0897703f6)) (q (w 0x234e1e98ace8487 0x24444a5c92d0d95 0x260612886ca92ef 0xf24cbc1971689) (w 0x204446c403d9602 0x2c0427c8b3e91b3 0x16a41d188d30afe 0x30422688fb04ce)))))) (q (q (q (q (q (w 0xb1c4e287e28747 0x3043fe83a30eda 0x27062a98838934f 0x784211844b167d) (w 0x93c15e89fd0afe 0xb4444687e30a16 0xc643d68233059e 0x1b4432388e1063e)) (q (w 0x1db40ab828d1382 0x1e3c46c89a70746 0x21ec4478b8b0f96 0x1a4a1d1c8110ffa) (w 0xab446cc911125a 0xe8e40883a3134f 0x20461c983970911 0x1af24e0c4570b15))) (q (q (w 0x11ea4e8c055158e 0x14442bf49ed8d2a 0x176a4ffc44f13e7 0x1e722edc90b15b6) (w 0x2b6a502c44f087e 0xef423d4a6588ba 0x7840fd44318862 0xe6c54c4a698a02)) (q (w 0xa40e3439b94ce 0x17bc13780f3031a 0x71e31e86411162 0x29962c48a650b15) (w 0xf2401d85cd0ce1 0x3cc0408a3506be 0x15fa01dc3df08f6 0x203427045cd8a1a)))) (q (q (q (w 0x93413244e18746 0x41e21f8106952b 0x155254cc5610e39 0x170254ec5890a2a) (w 0x19b433586690a46 0x158442245238792 0x37608380dc8cdb 0x13d2083c8d70f91)) (q (w 0x23b2422c57d1682 0x239c0a5847b078e 0x1a44218842d0c7a 0xc74592815d0c8a) (w 0x41a218c22d02ba 0x10c4083c2870516 0x1c7444588450f56 0x19b42d48561103e))) (q (q (w 0xd7c291443189c2 0x142c10f8a9c8cdb 0x11ec1db831d0f56 0x21163b5815d0866) (w 0x80c11c8037106d 0x1f448d858908ba 0x211434a85c501e6 0x1c74429815d063a)) (q (w 0x1dac21984e10162 0x1f629c85610862 0x11ec0408a350cd9 0xf7c079842d0296) (w 0x191433a85ef0d22 0x57403e863f0c82 0x2c438e881f10a6 0x15843b5843309c2))))) (q (q (q (q (w 0x170203ec5390862 0xf2401d866b0446 0x21c0088a3506be 0x3cc1ef814b08f6) (w 0x171433a8691063a 0x1b9436e86e30c8e 0x214c0ae853900fa 0x10cc27080b10e3a)) (q (w 0x4621885610ed6 0x16a43d5892916a1 0x148a008c5610022 0xe54024835f14ca) (w 0x3cc216814b08f6 0x17bc348812307be 0x191447385fd0cea 0x8c431e863f0c82))) (q (q (w 0x214c0ae80110596 0x1384058871d103e 0x10c42b0876b0866 0x462708561020e) (w 0xee31985071101 0x17fc0578053023d 0x173c1e489ed0b8a 0x1262dc85c10ce2)) (q (w 0x17bc2fe868d0765 0xec0248a630bda 0x16a429c8b770f1a 0x1dac1c6812d0162) (w 0x3ec21184f508a2 0x1eac4f489fd109a 0x158442987c90f9e 0xb7416b82d9059e)))) (q (q (q (w 0x57454c801105b6 0x12f41ab403b89c2 0x1daa024c36306d2 0x15843e787ab13a2) (w 0xb5c167803b0866 0x2304090403b8022 0x1af2029c2cb063e 0x16a458089cf03ce)) (q (w 0x1dac5618ac70216 0x3ec0ae88a300a6 0x1e3411382bd13fa 0x1f243e7824d16ee) (w 0xb5c16c82cf0ac2 0xee01d84e10022 0x14e126829f04c1 0x2b0c2bf810b07cd))) (q (q (w 0x1f3c3b5824d13fa 0x10ac21985610f92 0xb5c16c82cf0076 0x2ddc3c6403b8022) (w 0xa54040c7c900fb 0x4416c803b0532 0x93c451401189c2 0x21e12986848077)) (q (w 0x1d62058c6270c0d 0x440a9411f806e 0x48e22785cc8023 0x4200dc01b01b1) (w 0x462c1831307ba 0x1b2a06cca130ed5 0x2454132814b84a6 0x2d9c2f3858882a7))))))) (q (q (q (q (q (q (w 0x2792101c8b111ce 0xcc424e42238712 0xd5e25888308473 0x15841ee880d143d) (w 0x18ac21382c286c7 0xc0c3c64395971e 0xecc14687708767 0xa3444343038606)) (q (w 0xc4c18143df8f8a 0xf9e07d84288607 0x15f421d8b0b0af5 0x10b65bb87c88847) (w 0x10c650a88f3146d 0x672227c037037d 0x29b2270c2b502f6 0x52453744f582f2))) (q (q (w 0xdbe004836e8293 0x18aa291c50d1415 0x139412782c31712 0x173e0f585cd8a26) (w 0x179e0db869b095d 0x17b656d80cf04e1 0x29d22ffc8d101e1 0x15b4443462789a2)) (q (w 0x1d1c26887268cdb 0x19d65d0876a8ce3 0x231a109c2131721 0x121c52e469b84a2) (w 0x117e2b4845e908b 0x128a1c0c59d0701 0x6b45cd44a38886 0x50600f81409183)))) (q (q (q (w 0x265a468c2c716e9 0x168c21142898512 0xed62b683b48847 0x5fa41ec56d1079) (w 0xa1c5c9417f84ae 0x90e1bf824291af 0xe52476c1ad16c1 0xeb435d4395849e)) (q (w 0x23ce15688488d77 0x29ea4cbc51916c9 0x169456f49d1945a 0x74627681d093cb) (w 0xec2188c2970621 0xac449343b18ade 0x1ed645887b493db 0x287a270c4e116cd))) (q (q (w 0x2c5174a0b8ac2 0x285652889869427 0x1384293860d0d65 0xad42c4820909be) (w 0x22c412388e716ce 0x7c00e84a08413 0xd5e25e835689c3 0x2fa293c0bb0d85)) (q (w 0x152a306c5830826 0x181424481c106be 0x190432186970c22 0x70627781890c7e) (w 0xc4c1d1841310a1 0xd8c43180c10b06 0x23cc3c6435f8e8e 0x2146221857c8d67))))) (q (q (q (q (w 0x1e720edc1db0afd 0x15f4225843d16ae 0x28be4dd83f091e7 0xc4c1d180c10886) (w 0x1d1c156860d0b06 0xc4c1b1835f10c6 0x18362d18a6686bf 0x99c12f825114c1)) (q (w 0x299605d800c946b 0xd9a536c8f10d49 0x22b2347c4790d1e 0x22c410a4a6f844e) (w 0x24141b2421591ce 0xdc2f78659026e 0x7c00c8366920b 0x12e425d877a803f))) (q (q (w 0x29d605d86ca8973 0x98a245c5050915 0x19ac1e543eb87d6 0x231c3b543cb8b82) (w 0x6245374505829e 0x6e45c288c094df 0x12920bcc18302f2 0x1af20dcc8870cda)) (q (w 0x2a9c463466d8176 0x103c48048c18ed6 0xc6443c814f0ed6 0x10a2480c35f148e) (w 0x2a662068a7b91d6 0xb141138ad90fcd 0x2a7627282c28fcf 0x2aee1a18af306c1)))) (q (q (q (w 0x12be257851b0d31 0x1f2434cc2d90b8d 0x6340df81b90c1e 0x8cc25788870952) (w 0x15fc4ae888b09d6 0xd64437824f0846 0x13341af8037052a 0x110c44088370f1a)) (q (w 0x6fa0dcc58316a2 0x239c3088589171a 0x1c1a257c63d0c82 0x1414061812f073e) (w 0x263c18e876b0286 0x8cc2f38887095e 0xa541ac886f1116 0x1e34266835f006e))) (q (q (w 0x2d442218881106e 0x108c0dc87cf05ae 0xc4c52885848373 0xd7c3c6883701ca) (w 0x1dac0828aee895f 0x148434683c313a2 0x1a7c2ab89050d1e 0x207c44381ab06a2)) (q (w 0xf7441b80370e3a 0x1e341af815d08b2 0x2bb43f68a3c8357 0x1f2407081ab0ada) (w 0xb6416e82db13fa 0x1c7c0728313059e 0x386127835f10de 0x6ae11381891325)))))) (q (q (q (q (q (w 0x15544f482ff02dd 0x1f243478515076e 0x221c31683510d3e 0x1e3426680370e3e) (w 0x13ec22c8881106e 0x1eac050850b024a 0xdc14a80e10356 0x39420a8881099a)) (q (w 0x20dc5a884af1116 0x21e41af815d10de 0x1eaa050c78d0372 0x1b643f38105109a) (w 0xc4c05087cf05ae 0xdc14a888110de 0x2d441ee88370f1a 0x6e443c815d0b06))) (q (q (w 0x26c418e40a186be 0xa7c3e482d9050e 0xe12070c86f06be 0x144413289cf0176) (w 0x93c38f82f30a02 0x6e62f4876a82df 0x1eac11680e1029e 0xb642f3888702de)) (q (w 0x97c2bf829f0f92 0x222c1b188630886 0xd7c437824f0846 0x5be0508881106e) (w 0x22c431e898f1181 0x41c5bb87c91352 0xb5c050886f06be 0x5be5a8816f0f9e)))) (q (q (q (w 0x2ddc3e482d911a9 0x21e416dc35f020e 0x286050886f02de 0x1e32083c10706bd) (w 0xc7c07086410be2 0x1dac054814f0596 0x8b449385e904ca 0x218c221898b0f56)) (q (w 0x93c211888b06c6 0x41c050883706be 0x89c16d878c81c3 0x27a43d582cb063e) (w 0x191c16782d90f92 0x57422c84770d2a 0x29a43d5416f86be 0x5bc18e8231043e))) (q (q (w 0x41423b86950c8e 0x218c4b5842b024a 0x21e4008815d08b2 0x160c189810701c2) (w 0x386050835f10de 0x6dc50084d309e9 0x5bc306888a82df 0x33422180010c16)) (q (w 0x5e44bc89b310c6 0xdc1138aad015e 0x21bc1ac871d103e 0x18442f780a1106e) (w 0x239c2c485150c82 0x53c08383190c7a 0x3843e782d706be 0x446880808003))))) (q (q (q (q (w 0x1f3c162886f06be 0x108c445822d01c2 0x5be0728a428003 0x30c0b785c70859) (w 0xc5c31e80010ed6 0x21bc1af82c5045a 0x41c07087cf05ae 0x108c445836310c6)) (q (w 0x44c587aa8003 0x2841b188630886 0x5e6082896a8003 0x443c80110db2) (w 0x2842c1886f0626 0x608380e10f9e 0xfbc587839d0afd 0xfe4399840f0886))) (q (q (w 0x2861b188630002 0x11844df88eb080d 0x28406483910762 0x1ccc221840f07de) (w 0xd7c072836310c6 0x28600083f90e3e 0x14840cc80cb1575 0x24fc25985250936)) (q (w 0x162c458820916ce 0x218a070c8e70b12 0x16a20ccc0a10022 0x93c561895b01ba) (w 0x1f3c3b5810513fa 0x6ac16282cb059e 0x29a06ec31314de 0x23c427d82b106b6)))) (q (q (q (w 0xb0c31585a90136 0x113428081e10af6 0x93c426843d024a 0x19042f78a148137) (w 0x26c3e78955014f 0xf7426680dd0f56 0x41c3c68837006e 0x2840cc887902ba)) (q (w 0x160c1af80e50002 0x30c51e409b8626 0xc4c440809b0ed6 0x26e0cc835f01ca) (w 0x93c2ae856f0ef1 0xf740bc40dd87a2 0x5e4053898e82f3 0x26c06e87cf05ae))) (q (q (w 0x160c189878d0332 0x574000883701ca 0x41c050887906be 0x99405481c68137) (w 0x5742be857f0a9e 0x41c1af80a110f2 0x26c5bb87c905b2 0x2bdc07640a7849e)) (q (w 0x9941e880a907d2 0x29c215847708a6 0x1814348815f1116 0x190432186450bde) (w 0x574000871f0462 0xd7c41b80a110f2 0x2ddc3e482d9020e 0x29e04d8199049e)))))))))) (w 0x1eac42682430249 0xc4c0dc8117014e 0x66404d80a10b06 0x14f))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117656267980865),(4,128657491853459),(5,128657491853475),(6,131952268165232),(7,89464347826477860678582277),(8,123153825833025),(11,8117522257819062239384),(13,212949262803023434589264822288),(15,1477237857751474183),(16,828762948092846232),(28,9740205143287027277828),(29,1531925),(30,132506520813725),(31,62870636630567371377090700),(34,234972378682401629920674220171352545369729375154601990),(36,812187197690007472002594013192),(39,2576128492272046993798200480104454),(40,1582216129874555527191914881269764),(41,12282306708),(42,102815948365981),(44,8117486221324723634324),(49,14942214005766452543494),(52,869292046204256390),(56,1860056472676524094),(57,9076640358562769715350),(58,95668115996806),(62,12281905192),(63,13208440776058034642985),(64,8053506088),(65,1585320401456996369),(67,98417834737708),(68,990912328639176863),(69,6653437518339196849661775695912977),(70,828759099802132625),(71,8412706206641659936916),(74,1153054011731779808),(75,1639371844329701420),(77,92367500542017),(79,14093884491596093202491),(80,123703581933633),(81,96718529974003136775774256),(83,842242957360537665),(86,17114562753),(87,84626873593025476553809925),(88,63476924660163584491142427643201323012),(89,4169432578455213834248),(91,12349284380),(95,9371954901325375021183),(100,15772459228),(107,27204003916433218269806615),(108,89070442053660),(111,128657693253660),(112,11402790374961759150377787085436921427617990107165328451597425897512312838),(113,8412706208291128754380),(122,1585320401457225760),(123,106390158108042179981795401),(130,121504088621084),(131,69827041959993),(135,120409074008211),(138,76775866424604137224896710),(141,12986944728736519659541),(142,421963096293700297373998323740817594908676),(143,702584083737419785),(145,15369609373),(146,128657693253752),(147,17181597867),(149,11437526309087750840345),(150,2097357),(155,84628386370172851560062996),(158,628947895979266974345510305955),(159,4990007617582793537179848369430674),(160,3763460089245669244944),(164,119686534126683053747281926),(165,123157316124768),(169,15033598048),(172,12953297049),(175,111225344823623436009480237),(180,12987016787981905403921),(183,92368909377561),(184,869290396399902854),(188,76775239163238138973716508),(190,15237276342003666550819),(191,9076653871010919243926),(197,247607956756579826726766428164),(204,116556756353089),(205,13208377720715449131055),(206,10847144907794660253730),(207,36573843258877928788131888),(212,819750800968704162),(219,1720444884228038718),(224,6510933288656862583106005081890857),(226,96718530190178667668627501),(228,828762948092846216),(229,14228070472),(231,33615953909756450349072306871418365109981552033798),(232,15495773987504701005869),(235,684609272277508120),(237,120960910205091),(242,1058452027854962863),(247,49852094148566569341403767552728121356),(251,7140274776597630169522229465055262),(254,93698318826725552651960375),(255,1062975420973621459),(257,1022612829910598160056230281271),(261,128452426897000134244384806),(264,1076457628526428294),(265,100067035119783),(266,68625776815248361142013301327202287671),(268,8855446054062535483441),(269,9372054006909886062790),(273,71031402507378471101235346),(276,732891937394493123879929782280),(280,96717644530288698027515933),(283,8117522257818525302825),(284,1612349146718330947),(286,1053963823135326272),(287,792315780876008606474164346905),(288,828762947891413055),(291,3383611),(300,8117526748223207784582),(310,141300197744827),(314,93695551328666912121233430),(317,104465954168967),(320,8634071638575643074644),(321,1053962173263609884),(324,89464680079549716725309476),(339,117110270664857),(343,995412072324562972),(349,11585127267881558818842),(367,11437247068867953811497),(371,1720444883153936415),(374,2555776748051376657561661292544006),(376,13540261456164526620678),(377,1040434329870999715),(382,16175079597),(385,100066832949305),(386,11584848045254686203930),(389,135254024609955),(392,4464621008333759127584),(397,140203907653852),(403,131949516365865),(409,108312768168070),(410,13355991186),(411,116009349562502),(417,2576128492272047016320048250077190),(418,11953940565911115726917),(419,11953940565911115702276),(421,1067472971340054592),(422,15302492357),(425,179226167279687),(426,179227241021511),(427,125352446599271),(428,1753287),(429,1884359),(431,69827041959960),(433,85),(439,128657491853384),(443,277332120402588647808542720046),(444,140753193574520),(445,112710814679174),(448,140203102314701),(449,1053968771273293926),(450,120407396073606),(451,129203489095814),(453,128657491853447),(456,1053968221517553861),(458,1107988324080124050),(460,38387564232380474274070576),(461,140753663467732),(463,15302434957),(465,139653010686105),(466,57430765657770610398552216),(471,1053965472738410592),(473,864791195288535097),(474,127007687368873),(476,123314344747336099095494722),(484,12396716465226405969936),(485,2271867584580155762065474714730502),(486,131956429430988),(487,123159329734800),(492,8117549289312699056172),(493,999920078253367443),(495,1035927976698978361),(496,1144042963045359742),(499,999920078253867035),(501,1031443625975152818),(512,188022797295623),(513,125352446664809),(514,999917878962077846),(515,8191327264458147020934),(517,130857387614374),(526,1878052727834763290),(536,572019282062991408),(551,732891938021731965830582026265),(554,2150175607069896720337866078683142),(559,1148520721598955670),(564,1008928926708973726),(565,1144037465621479582),(568,1724935288440676425),(576,131956697145449),(578,1540287703718486089),(581,132506520756420),(593,128657693253728),(602,732891636823294734149783724068),(604,92366560895079),(612,17114734812),(622,1720444883154165822),(624,196819561537543),(633,15772459204),(634,49187399129987718734583328971937882120),(635,16175161573),(639,129207985799341),(643,16175112365),(657,8744810659159844683820),(659,959355791273533464),(660,13503584177088541573166),(665,1080995317913796782),(666,1144046262788374702),(667,1144046262788341934),(681,1693419985244266537),(689,116558702223388),(725,27038940065495941614445933551864455114072625561604),(726,14352044320389790793794),(727,14499438098204019703812),(728,1825580282690812405835944039596036),(729,14228357148),(730,124521868339641412000743429),(731,8744810645962752352418),(732,15089787958356128956422),(733,128450877253388956818538501),(734,14610172612439680614406),(735,36574175444402937182748704),(736,14351918195407746891782),(737,163285597749304),(738,3547417),(739,15237402452140289875993),(742,594282856124491893223240073372),(743,594282856124491893223239942189),(744,3219725),(745,1053963823135244342),(746,14462598659850004201478),(747,129661463554701342867070988),(748,14794640053176776130566),(749,38091802674082340252070311267312570887706863861766),(750,487302628425351562695454515688255405555718),(751,1914090322020622378),(752,3088713),(753,3481959),(754,3219733),(756,14295720093),(758,28318010474432425447076633509355547654285974175750),(759,3449113),(761,3514649),(762,17046683749),(763,3219739),(764,1058443780578132131),(765,1008892082800304153),(766,3416349),(767,46527969795707083714542525142395985928),(768,1582186419313723367543556622385158),(769,3350817),(770,3481969),(771,6287740115727710018373574700695556),(772,3252519),(776,3449129),(777,117110337847453),(778,3547433),(779,3219755),(780,1080995318115123374),(781,3416365),(782,3547437),(783,3514697),(784,139653278580857),(786,215420307252143246413494665236),(787,92367097831529),(788,2105416),(789,8043622687135627444370),(790,3800421132487614603289),(791,3547447),(792,3547451),(793,250093207523047756379608817689),(794,1148553160883159135),(795,3219773),(796,96716463925153882460987421),(797,10872832079),(803,3547457),(804,3187015),(805,3219781),(806,3252549),(807,3219805),(809,3252551),(812,3449161),(813,3514711),(814,3219821),(816,945879886450996593096080687159),(817,104466155413667),(818,14610298737421724516418),(819,1581239),(820,14499618272979467206722),(822,117108861214840),(824,756688307866116120),(825,14295695513),(826,100615582580764),(827,3383639),(828,3449175),(830,1067472972145860728),(832,10872832072),(834,94568872820780),(836,92369849565224),(840,3514721),(841,139648849559678),(843,3416421),(844,124826276740054089982205977),(845,14295523485),(846,125355198398564),(850,89070912028700),(851,126454710026342),(852,99136381829416173294895172),(853,105563989098560),(854,33615953909756450349054972688480033772165342150662),(855,1148553160883445982),(856,1212474),(857,84122572619816),(861,18445188629502782599727253331441336326),(862,10872832120),(865,89070643593240),(868,3088753),(869,123156175143008),(873,116559105376340),(874,4464440851152175808532),(875,1053962173263904832),(876,38386973832963681618952221),(877,99135754595085519187116040),(886,1053962173800874068),(890,105563048902714),(892,837765198806908986),(895,986391133604241542),(898,111225344864155832655814697),(900,72539681711468855488225305),(902,135802438246554),(904,140200283398314),(921,116006530498644),(924,9445818464107209826449),(934,837764099160416317),(939,1067470223769706644),(942,8744765617115316879404),(959,14430126263),(971,1053967671761666148),(974,1053962173263577112),(986,15237289858851003555881),(989,128657692491804),(990,116560447348790),(991,4464575970687949660201),(999,1523770),(1001,8634071641874781896728),(1008,1153038615077929004),(1014,9076757448853137039494),(1024,51510160895823749418672850371321397252),(1025,135254360080531),(1026,11584834534455804010531),(1028,756688304644497463),(1030,1876180),(1031,1080992568060772464),(1032,13134550210374026240036),(1034,3763523139640452431888),(1036,732891937394538162075562434568),(1038,3023145),(1040,10957874945921974403120),(1042,279803768465896882977187799065),(1044,118761685950621),(1049,11342684313),(1054,76775312806084401725513891),(1056,12349284472),(1057,141294761148495),(1058,130307496738860),(1060,12349243512),(1062,1144037465419940013),(1064,17181712597),(1066,299612925157333125248382861341),(1068,1540348728828502083),(1096,105565331185721),(1097,2023608),(1098,1080990369707925609),(1099,12986944727088997072925),(1100,12987016787980898795549),(1101,116560581828692),(1102,13208364209916567019561),(1103,15301812296),(1104,2150158270771006118228631549427716),(1105,1458197),(1106,1974501),(1107,129757741818061),(1108,1582191373794258791636246970105860),(1109,12986944728737324965905),(1110,2109531549120834369277268628602888),(1111,123159530381408),(1112,3383607),(1113,2629943),(1114,31132238197548901095252000),(1115,14295646361),(1116,3383655),(1117,16510501047),(1118,117110337847449),(1119,14295687321),(1120,14295171100),(1121,11342651540),(1122,14295572633),(1123,14295646365),(1124,9076798002144061595846),(1125,116559575195732),(1126,135254628802738),(1127,3449209),(1128,26296534919090384597655577),(1129,120411020501140),(1130,38386973832962032150175769),(1131,475193),(1132,139650326012030),(1133,15839436957),(1134,96718234826097956214775833),(1135,12987079838376689066016),(1136,96718529973994889230417949),(1137,911162256478263253401684418601),(1138,227055460081686),(1139,3383679),(1140,1143983582705688617),(1141,100065961246871),(1142,636367678935053050150688849961),(1143,14161477780),(1144,14295695507),(1145,1153054010053427224),(1146,9076770979996407218326),(1147,15237582624166152822822),(1148,1445708813008863264),(1149,17181614237),(1150,1212563),(1151,1745043),(1152,53173481076887350052408658624738983992),(1153,215421214167891417464180047897),(1155,135803981725849),(1156,74356833941526190025367704),(1157,2150158270771006118235229424582662),(1158,1720444882952609847),(1159,13872960416273010196521),(1160,1507491),(1161,1004422574141300882),(1162,1335444),(1163,299612925157333121948908331037),(1164,17181745357),(1165,4685909895569302077472),(1166,1153061708313116887),(1167,101715093749800),(1168,141295700672576),(1169,959364587500781715),(1170,954858789118541908),(1171,1532088),(1172,17181745325),(1173,12953264275),(1174,12349284499),(1175,4464621008333893345312),(1176,9408839395470833500310),(1177,990912329042010260),(1178,17181843629),(1179,792728653582794896),(1180,9076626847213192241302),(1181,12987016787982040137801),(1182,36573843258876829008003104),(1183,11437553315291949621270),(1184,140203907670206),(1185,1040432130579177608),(1186,1876141),(1187,9408812373323179147414),(1188,9371999953267922804862),(1189,1008907482473635936),(1190,102816283836479),(1191,12550865044),(1192,9371810715761507786807),(1193,1080989266169692265),(1194,96718751334931471333040153),(1195,17114693825),(1196,111225861386506744732852297),(1197,139653010940059),(1198,9372026984762566992050),(1199,77078097870493995576549554),(1200,1693439229918904348),(1201,120410819035284),(1202,12953542809),(1203,995382389537726610),(1204,131403183644834),(1205,1144040214467674304),(1206,116012168552597),(1207,170428060852231),(1208,11437445230550160171049),(1209,99136086609449551411879944),(1210,1107986675685179542),(1211,123157651595360),(1213,3088665),(1214,36573843218329037118291988),(1215,732891937394538163725098360867),(1216,123157315993696),(1217,732891937394506636878170759173),(1218,126455314186407),(1219,84627500849882925092773908),(1220,693275741144415467583658205204),(1221,15369732269),(1222,1720444884228038750),(1223,96716463925155532466528281),(1224,12987016787981905764384),(1226,693275741587213894793495289881),(1227,479138676411301582944081574749974846185478),(1228,12953469097),(1229,105565330546713),(1230,299612925157333124148669841437),(1231,17047519358),(1232,386269332112014665571836854288),(1233,299615645498825792032363225113),(1234,299615645498681674095508324377),(1235,139649319379070),(1236,11437373172956122243097),(1237,9076766473646993752159),(1238,99136086640987943144554504),(1239,1582191373794443236556237485244420),(1242,1053962173263708200),(1243,972894629849628806),(1244,299612923976718983233360175136),(1245,1728660),(1246,12953395363),(1247,122060489269402),(1248,1720444883154198590),(1249,1802349),(1250,1532052),(1251,12953395348),(1252,140203236409522),(1253,84628017358724685071810568),(1254,15369715824),(1255,128657491853432),(1257,140203907670182),(1258,111225344855152483302449200),(1259,3088727),(1260,207263780880406),(1261,126455112474729),(1262,210022760964158),(1263,126451958292585),(1264,995415926924337330),(1265,1148548761763111102),(1266,16175112385),(1267,9445881513952169935035),(1268,1058450378587562157),(1269,9445881518899032973502),(1270,864793945007521944),(1271,1080989263015518249),(1272,732891939128536614101445804040),(1273,14765629613),(1274,15034122336),(1275,17046683733),(1276,126459139006566),(1277,99136086609449551411879961),(1278,12752216218),(1279,13758734493),(1280,1720444884227678255),(1281,1507475),(1282,1053963819376902168),(1283,16510501027),(1284,13577871053491303743536),(1285,1867861),(1286,2150098839976533167854894152990724),(1287,2292174757820739162940200003551238),(1288,139650326044798),(1289,74357571964423071213961350),(1291,1067481769177907300),(1292,742796666782169733297973993489),(1293,381129212263185203158231723975436505612292),(1294,141300197212272),(1295,15301804117),(1296,732894658104826098746225098777),(1297,141295700803648),(1298,96716463916148333211934761),(1299,141300197097568),(1300,141295700533312),(1301,732891937874158013240905506821),(1302,193520556695584),(1303,120960776315028),(1304,176479737282616),(1305,130303738642532),(1306,12349317204),(1307,1657386792259280944),(1308,141295700803680),(1309,130307497607280),(1310,105564391800980),(1311,12953510036),(1312,1261038684137005063),(1313,92369178492993),(1314,96718751334931471333171241),(1315,96717644530288698296041497),(1316,299612925157333123598914027549),(1317,96717644530288698228932637),(1318,1053963819309236252),(1319,15369535661),(1321,118479416146543790589607942),(1322,11437247068867953680409),(1323,864785694038827049),(1324,125358553636948),(1325,1067438881110786076),(1326,130299644903468),(1327,130306759041136),(1328,89070979162196),(1329,84626873593023827017891857),(1330,1080981019430133872),(1331,140753663467740),(1333,408383371633673373053801974378318516158480),(1334,959367886572584988),(1336,1080995317913796799),(1337,756688860037980200),(1338,1008923425392205920),(1339,13909137799641668452400),(1340,564532698138107373520033136656),(1341,67103500542408130729017495),(1342,170436516577287),(1343,17181794533),(1344,1008895386972848156),(1345,1720444884228071486),(1346,131953409015920),(1347,16107339888),(1348,17046863998),(1349,1720444884026351671),(1350,98416492429336),(1351,17181663445),(1352,14228652096),(1353,8782540868951955669640180626825224),(1354,1499284),(1355,9445881518900375281886),(1356,4990022474374754354231350314582168),(1357,1035916984737120284),(1358,1067482316853887130),(1359,125352446599209),(1360,16510574739),(1361,38387564200828335626313769),(1362,38386973832960382882734105),(1363,1466488),(1364,12349530260),(1365,125359358943328),(1367,38386973832960382815510553),(1368,1720444884026662999),(1369,2892057),(1370,314470926191660845255333904446),(1371,38387564232380474274332752),(1372,14295720089),(1374,255046175757382102974789427241),(1375,8264970105220118814816),(1376,1107986124788408470),(1379,104466155282579),(1380,111225344864159682825420845),(1381,3023169),(1382,111225344864155832655675433),(1385,1067479020399444026),(1386,1026939476592181396),(1389,2576145827663652890332513010057222),(1391,17181843685),(1392,1860056471602651198),(1393,135254360367282),(1394,990910679707459780),(1395,33249297426084380874948676),(1396,1925349),(1397,12987016787982039982112),(1400,13208620918393929523270),(1401,2150185509078721673959301611405318),(1402,38387564223371075928965168),(1404,15237474523479364001817),(1405,15827770333838069653529),(1406,1108018015256764582),(1407,132504104542374),(1409,15302557796),(1410,12987079838376621899805),(1411,12987079838376621506589),(1412,11584834533905108541466),(1413,132507057733752),(1414,130307497607288),(1416,16107044965),(1417,9445881518899301408958),(1418,15435874405),(1419,7951650389208442629143131976761350),(1420,1067448780742549666),(1421,139650325954686),(1422,9371810780636921667609),(1423,8117540287063797284998),(1424,14093884491596093153335),(1425,8486367059600433004593),(1427,101167284764726),(1428,1107986675685277831),(1429,15973802119),(1430,14227906644),(1431,1867988),(1432,1466426),(1433,1108016365720379555),(1434,131955623403632),(1435,1585388571379613776),(1436,9076667381809868628134),(1437,71333633962282128394911890),(1438,1860043276791914518),(1439,1144042962843959422),(1440,17181794477),(1441,1058448728716058778),(1443,126458065264742),(1444,1466422),(1445,140753327841493),(1446,15436775526),(1448,15302557816),(1449,9371972910221762240575),(1450,12349366420),(1451,17181843691),(1452,1067482317055287474),(1453,986392784549593245),(1454,6715371514091954159641),(1455,129205166956698),(1457,945892580172138578800318054491),(1459,11437553315291949621286),(1461,819736504565243967),(1463,11437233557518174855187),(1465,7084410011900531949695),(1467,1499305),(1469,14228570166),(1470,125356540370998),(1471,117110941753497),(1473,12282175636),(1475,96717644530287048760156189),(1476,11946647699),(1477,1499289),(1479,16510501051),(1482,117110539223197),(1484,1693419987928547369),(1486,1053962173733765266),(1487,8634067135525771837588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c0af845701c1 0x190c47386590c0a 0xb14480863d0c82 0x214c38e881f06be) (w 0x41c0508879106e 0xb6400083d1035a 0x26c0cc8b770f92 0xda2000c0a70f9e)) (q (w 0x226426285ed0056 0x3845798343141a 0x32c0bd820509be 0xad42c58589160e) (w 0x1964348893f16ce 0x1914458824711ce 0xb1c4aa863d0c82 0x2132015c2d902ba))) (q (q (w 0x43d5802b020a 0x160c18980a70f9e 0x214c38e881f06be 0x41c0508879106e) (w 0x2ddc3e483dd035a 0x13ca000c09b0332 0x25ac132812507da 0x10ac2bf402b849e)) (q (w 0xd0c4df847b161a 0x81407d845309be 0xad415b858b0b12 0x91c473869116ce) (w 0x255431e86451162 0x5e401587cf058e 0x1f2416c80011102 0x41c04d819916ee)))) (q (q (q (w 0xc4c050887902ba 0x1c7440f835f0b06 0x23943454001906e 0x26e116878a8057) (w 0x1b0a050c0d110dd 0x24b400640a78006 0x41b18a5881bb 0x4162af800081c3)) (q (w 0xa0a083c80d01c1 0x1094489417989f2 0x6ae193878a8333 0x5f60c1819102f9) (w 0x6e626381890375 0x71e1c580091425 0x82627382170a65 0x4b42bd84e3038d))) (q (q (w 0x85e2c9857d13d6 0x18d2121c8a312f9 0xb6e2a484790a2a 0xb763ec82d10f81) (w 0xbfe594829f0de1 0x67e11984d1033d 0x158a17fc24d05fd 0x13e443f432787ba)) (q (w 0x21da1a1ca3b142e 0x2a621afc3af09f2 0xc621d7c3d708ce 0x166c49a43b191f2) (w 0x1eac4a28a1e876f 0xfa65bb87728787 0x57a211cb4904c5 0x99a216c23f1596))))) (q (q (q (q (w 0x12343d2426794ca 0x13365ab8378895f 0x122a269c9ab15d5 0x2d041bc448b8722) (w 0x13ee288867c86f3 0x297a282c0d10c49 0x14862bd857d087a 0x14a2292c2d10255)) (q (w 0x9f2178c3ad05e2 0x128213ec24d053a 0x1c9a294c351097a 0x1cba2a7c299052e) (w 0x153e2a787750536 0x1b6a04dc2270135 0x9344634555806e 0x161616889708ac7))) (q (q (w 0x1fa2f3c0bb1389 0x8ac0dc407f9172 0xfec06a81408373 0xe2428945ed87fa) (w 0x81c2c445f186fa 0x1cd2172c2e5056a 0x2ba41c8460b8aa6 0x1896286879c8c1b)) (q (w 0xc7a31ac4630d5d 0x1a360ab867d8596 0x2c4a347c43d0fa5 0x4ba31ac63514e2) (w 0xd8c39d46958186 0x15741288b1e8d3f 0x237a357c56b07a2 0xae0a880d10056)))) (q (q (q (w 0x113a361c3d3171d 0x295408e444f8982 0x1c1e40e844e823b 0x6fa10ac2e30429) (w 0x1d5c3cb4779846a 0xfd43ab834c8fa7 0xccc19b83ee869b 0x1d5e1c5800b0012)) (q (w 0x1f9e3fd855f0fe9 0x8b42ba86c90a95 0x16862d08ade91cb 0x60e0c181871141) (w 0x6a47cc1970a51 0x144a00dc815032e 0x15f45af81dd0b46 0x2406128857f0586))) (q (q (w 0x1a6c482c2530d4d 0x244e1b1885f118e 0x94c4bcc2510d4d 0x30c5a6499384ca) (w 0x1fb40ee87109357 0xb1c13287a70fba 0x166c44283110596 0x55c2b4824d0e32)) (q (w 0x1e2444385630ece 0x1fdc1b1885f16ee 0x24bc27c88848623 0x85c21e82cf0706) (w 0x85e2bd857d025a 0x1c4611389db1339 0x15a412682170f11 0xd8c42f815d110e)))))) (q (q (q (q (q (w 0x85e444874316ee 0xc4410b88bf1699 0x1a9a10bc7f71112 0xa7c02980bb1222) (w 0x85c236801110be 0xb2c38843118fee 0xfb42bf47118f12 0x1c443d3850f149e)) (q (w 0x93413289ab0ece 0x1d0c14c89f9110e 0xc44008885f0746 0x85c3fb846d0b06) (w 0x9dc15e4217910e 0x1e9c49381dd0302 0x9344aa88e10fba 0x9de4438299029e))) (q (q (w 0x190446789db0ae9 0x1a9c444878904ee 0x1d0c14c89ab0ece 0x1fdc4438a950182) (w 0x8614f802084ef 0x2a5406086a704ee 0x9de44487f7020e 0x217c13b80bb1529)) (q (w 0x18d41c1427786c6 0xe0418d857909fa 0x85c43a84430b3a 0x221c4fc82770ad2) (w 0xe9210bc667169a 0x27f415e8b77130a 0xada13bc24d1716 0x159c2c940fd81fa)))) (q (q (q (w 0x2444482825e8623 0x33c0a280ec8703 0x5040c98272828b 0x298c0a286d507fe) (w 0x29fc1c1414181a2 0x169c2be84470876 0xe9458a887c874b 0x18d62258b46874b)) (q (w 0x13f41c1843d168d 0x4b42be855f10fa 0x1a9a36ac8870af6 0x2a6c1324711958e) (w 0x15fc215847702a2 0x93c15e8b5903ce 0x85c3e2890d0fba 0x1a4436288e70642))) (q (q (w 0x221426885750d9e 0xa1c15487890b4a 0xaac3a183a510ea 0x241636a8381110e) (w 0x265a3dac2e90f69 0x8ac0e7854909e2 0x7842bf87a70856 0x212c12782bd16b2)) (q (w 0x181436786910642 0x1b143da8a0f0d9a 0xaac3a184d10aea 0xa1c1548789110e) (w 0x1c5c10b87c50702 0x1b542d2888508ae 0x241422e84d9102e 0x260a4c2c3a510ea))))) (q (q (q (q (w 0x200402289978456 0x32c171815102b6 0x26c65b3818f127e 0x1ab43d381891021) (w 0x324275850110fa 0x26c423d842b0afe 0x1ed450789850fba 0x1814482845708ba)) (q (w 0x91c30a86970d22 0x1b1c36786cd1162 0x13442ba86c50da2 0x205c38b85a5110a) (w 0xaa43c482871096 0xe9443a82170f8a 0x1b541558743110e 0x2222408c4d90702))) (q (q (w 0x204636a88110b3e 0x76458382cd14d5 0x174430b86370cd2 0x11cc28c8801162e) (w 0x152c2a283c7077a 0x11ce115897f1306 0x1b5419086630e21 0x175c02245d18702)) (q (w 0x63c22b80410a32 0x243434a85890196 0x2954171893f16ce 0x1d9c2e887dd11da) (w 0x1b3c192884b0e2e 0x1ed447382471162 0x15d4362859f1112 0x1d0c1d2887509a2)))) (q (q (q (w 0x1e2444386d50556 0x1f141c082870552 0x1ab2020c7a7042e 0x11652a890d08de) (w 0x1f7433185e70d4d 0x10cc217885f008a 0x1e9c02081511132 0x212c40b871708e6)) (q (w 0x239c45883210626 0x1a4436886150c3a 0x1ed436686050d9e 0x15d4362859f1112) (w 0x1d0c1d2887509a2 0x1e2444386d50556 0x1f141c082870552 0x7ca020c42b042e))) (q (q (w 0x14431b81cd059a 0x294c12782bd02a2 0x2c43ee847705d6 0xef428c8801009e) (w 0x260c2a58545078e 0x212c40b87170456 0x239c45883210626 0x1a4436886150c3a)) (q (w 0x1ed436686050d9e 0x15d4362859f1112 0x1d0c1d2887509a2 0x1e2444386d50556) (w 0x1f141c082870552 0x176a022c041042e 0x11ec23b83c708ba 0x1d9c0a88899160e))))))) (q (q (q (q (q (q (w 0x93c15e85d1039a 0xc8442588170e2e 0x1ed436786910d8e 0x15d4362859f1112) (w 0x1d0c1d2887509a2 0x1e2444386d50556 0x1f141c082870552 0x1143d38041042e)) (q (w 0x26c435d847a808b 0x24342c484570a32 0x1143ee8a5505c6 0x212c40b87170082) (w 0x185447382471162 0x1ed436786910da2 0x15d4362859f1112 0x1d0c1d2887509a2))) (q (q (w 0x1e2444386d50556 0x1f141c082870552 0x1a0c21b4041842e 0x22842d683dd015e) (w 0x11ec215839711da 0x115c26d853b1362 0x24342c480cb031e 0x2954171893f16ce)) (q (w 0x212c40b87170fba 0x171447382471162 0x1b3c34886d10c2a 0x1b142cf88890f6a) (w 0xa1c3a184d10aea 0x278431a8382808b 0x13ac022824f0afe 0x1f1415487890082)))) (q (q (q (w 0x221c1d28875042e 0xe0436a83210556 0x169444240419022 0x1d9a020c6d50082) (w 0x94c49140459226 0x25e40c086a680a3 0xadc0e680fb00a2 0x9bc063818d056a)) (q (w 0x217c458824704e2 0xb1c52585610c7a 0x1f7414682d1008a 0x1043fb82170f8a) (w 0x1d9c207882880a3 0xb44095898f10d6 0x1fdc10b87c5051a 0x191c36288b10082))) (q (q (w 0x234c30640b18da2 0x110c20980c107ee 0x277c45288848303 0x1d0c05881f38aea) (w 0xa342af887d0302 0x1043fb82170f8a 0x1f740288875168e 0x83c49b4051910e)) (q (w 0x77409c830f00ce 0x167428889010cc6 0x15f42bf898b0d4e 0xd8c42f84430176) (w 0x93c020821704ca 0x27e2058c91300a2 0x221c16587a71316 0x4e602280410fee))))) (q (q (q (q (w 0x1e9c0f085e70c55 0x11341c187670596 0x2d3409c843d0896 0x14402087f7049e) (w 0x18ac0f386a68273 0x11341c189930176 0x144127843d0896 0x22144ef89a28303)) (q (w 0x1e9c44380410fee 0x83c28189f8841f 0x1440c0857f03ba 0x3043a180bb0d4e) (w 0x22c40fe420f910e 0xaf416783190c7a 0x93c05d86a7041e 0x1f1402087f707be))) (q (q (w 0x1d9c0288139042e 0x14602889c51356 0x1fdc02881570089 0x233c0f940458082) (w 0xc5c082864110fa 0x222444282d91646 0x21d4058859d0b46 0x1f140c0857d008a)) (q (w 0x1fdc10b83df110e 0x221c5a381390082 0xf4420883f08083 0x51c56d8586808b) (w 0x116421a84791156 0x1461e08b0501ee 0x1c12d8199057d 0xb0412e81988163)))) (q (q (q (w 0x16540588969057a 0x1c243e340b18b26 0x4e63a2878b10da 0x15fc4268b5903d1) (w 0x1b3c34888df0856 0x1bc415e84bf0aea 0x10412a806d16ee 0x1c8c13d82870ada)) (q (w 0x1c7c011802508be 0x1aac0ae856f0e1e 0xa7400280030d96 0x1ac032806d0df2) (w 0xe8a0a3c6f704f6 0x117c0a386e9054a 0x1ac032806d0df2 0x1bdc13d8023004a))) (q (q (w 0x9ec15086e8828f 0x2d642db838a8303 0x1446d82bd16b6 0x238c38d419980da) (w 0x259c2bf82fd09d6 0x53c470868513fa 0x1ac00280030d4a 0x1b3430286d10c8e)) (q (w 0x15520f9c4bf0aea 0x29841fa87030672 0x1b3c30f81f3088a 0xa7c37884bf0aea) (w 0xc3558363124a 0x1b40358065000a 0x8c012845f0e46 0xa1c2b680410aae)))))) (q (q (q (q (q (w 0x1c3c38f818104f6 0x9ec0a3829d0ade 0x1ac032806d0df2 0xb2c1d841478dee) (w 0x9e449341818de6 0x19403686f9028e 0x24920a3c6f700d6 0x2b020f9c3630bd2)) (q (w 0x7ca0fec023004a 0x7ce032806d00d6 0x15fc281855f0e29 0x11645a18180841f) (w 0x10f422586cb038e 0x83c215844312ce 0x53c17f892f0e36 0xd8c49281f30d4a))) (q (q (w 0x19438781fd014e 0x1cc143806d00d6 0xbbc3558001059e 0x140018255050a) (w 0x8c012845f0e46 0x21340f482c280e7 0x256c2358389083e 0x23d41e8840f081a)) (q (w 0x1940138363124a 0xa14177806d00d6 0x9422f800504aa 0x1be40a380730046) (w 0x1bdc036806b00ca 0x2d2414e8b28804f 0xc35e40738dee 0xd8c3694147800a)))) (q (q (q (w 0x7ce17f86f68303 0xa1435282cf131d 0x8c0538b490ac6 0x191c01386f7004a) (w 0x7cc26a85750da2 0xc38182870d56 0x8c5608147000a 0xc0c086f7004a)) (q (w 0x940118975000a 0x1bda011c0730dee 0x169449a4073853a 0x29c14d8574828f) (w 0x10438f84bf000a 0x60637b80230ada 0x1ce03988930045 0x291442288db0d49))) (q (q (w 0x239c323809f131e 0x1bc40c086c50da2 0x2494150829f014e 0xa1c2af85610e2a) (w 0x1aac18682d704f6 0x10438f872300e6 0xacc011856d0ad2 0x1400186f7004e)) (q (w 0x8e036806b00ca 0x6dc013c8a50e35 0x1ce473855f0e2a 0x14540398b2b0e31) (w 0x239c01182d90b12 0x2c8438d40738d8a 0x944cc8aff1662 0x140c59d40258046))))) (q (q (q (q (w 0x2cc428d81990e36 0xb3c171849f0df2 0x1bc44b88197097e 0x1c540118003004a) (w 0x1ac2b089250abe 0x22e4458806500da 0x262c0f4402591ce 0x66411182bd12ce)) (q (w 0xb8c37c8b3113fa 0x1940028003059e 0x27e011806d00d6 0x27c2c485151655) (w 0x1cc37e80250e32 0x1584492855f0e2a 0x239c032806d00d6 0x2dfc37840258d8a))) (q (q (w 0xa4c44882910dd2 0x1584492802304d2 0x1ce032806d00d6 0x4b427e843d0715) (w 0x1a4c2cf89570afa 0x1c0a04fc0050006 0x15ec2cd871b0b7e 0x1b2c1c5815709fa)) (q (w 0x112c221843d0d4a 0x14001842b089a 0x1584492855f0e2a 0x1cc032806d00d6) (w 0xb0c08586a4814f 0x1b2c37c8b310d1a 0x16740e2822d0716 0x1c6c37981e90a1a)))) (q (q (q (w 0x262c064857f0afa 0x191c01180a70992 0x27c35586930da2 0x15844928073004a) (w 0x1c54032806d00d6 0xe00280030abe 0x1c5438184cf004d 0x1cc00185750abe)) (q (w 0x1601b89f08007 0x15c2001c0030e3d 0x12541ad4023892a 0x9e24a8536804b) (w 0x2252032c52f0081 0x1294020406b892a 0x1ce255804080db 0x10204fc4a70081))) (q (q (w 0x12b402040a78952 0x66624a85328303 0x1020f4c56d0081 0x159402041f38ad6) (w 0x6960d2804083fb 0x102107c52b0081 0x69c02042178a62 0x68e0d18040834f)) (q (w 0x102111c9430081 0x2bf402042559282 0x86e10d804084f3 0x10213dc2f30081) (w 0xed40204115822a 0xb0641e8040854b 0x102166cb330081 0x102c02042038406)))))))) (q (q (q (q (q (q (q (w 0xbf624a861885e7 0x10217fc9d30081 0x1abc020430d9392 0x82624a82088083) (w 0x1a7213bc49504ed 0xc199855f0922 0xd6e154832c861f 0x1c209fc13f0811)) (q (w 0x90659e80c70482 0x273a1c0c22b0a89 0xdec1c28387061e 0x68c053430f8006) (w 0xd4e1a984a086f7 0x321c1cb351115 0x1d212ec25b04ba 0xc10840758006))) (q (q (w 0xe2e00184068423 0xe1a19bc003066d 0xc1c243878006 0xcce0018332870b) (w 0x26da1cbc0030dfd 0xc58f43a58006 0x1a600180688763 0x5c21dac0030fd9)) (q (w 0xc12c41718006 0x856001821484b3 0x203a001c0030081 0x2142020c44b087a) (w 0x18aa1efc877144e 0xe245c4825d118e 0xfde12e8a9d09ca 0x101e1e881f30ab9)))) (q (q (q (w 0xfa204c2ab1179 0x78c0868075079a 0x17a415e82bf00b6 0x244419083250646) (w 0x11b412e84091332 0x43c006857d07be 0x21fc51983430a1a 0x1fe41fb80411622)) (q (w 0x154315425d8fbe 0x6fa02ac00703ba 0x1d20f6c1bd03da 0xcac10681350122) (w 0x11606080448123 0x90203bc07700e9 0x146c25b835115e2 0x4cc2c5420d9172))) (q (q (w 0x25603280948483 0x7a412bc2570ab9 0x3bc0a689ae87bf 0x83c274414d81e6) (w 0x31447886ca87ef 0x271c4a58a81022e 0xaa450182a9137a 0x157c45288728817)) (q (w 0x10f41af444590ee 0x28e4264857b025a 0x26921afc87710f6 0x1d8c2fd845f8596) (w 0x231c34d814a88d7 0x133c4c587a308d6 0x216c57484a3105e 0x102c3f9873f06c6))))) (q (q (q (q (w 0x26020a5caab088a 0x2afc0a582ad125a 0x216a0a5c14b055a 0xc4c1588363172a) (w 0x111603285908817 0x11be3b185fb11c1 0x252239c56313e9 0xb740cf40958b36)) (q (w 0xa5c0608b8306be 0x22bc2c1814b0f0a 0x1efa24ac7d9058a 0x67c43b44a5852e) (w 0x1f0416e84a5012a 0x21cc0a58785052e 0xb763ec82c50abe 0x25443b84d108d5))) (q (q (w 0x157c439814b0f0a 0xb7423984950e7e 0xc6c0ff855c812b 0x15a412688770a06) (w 0x11cc04a84bf08d6 0x1e1424a873f05ba 0x22bc2af88730296 0x11ac2b1840a812b)) (q (w 0x2541af84d101ca 0x52c3c288af0b06 0xb7445b873e85bb 0x2564578095049e) (w 0x243a16ec4d50ae9 0x11342378641119e 0x21cc3c2829712d6 0xc4c05f873f0abe)))) (q (q (q (w 0x21ec008885b0296 0xa844bb4011812a 0x2fe16380a2812b 0x4a43ae81090d95) (w 0x2454457844d11b6 0x1d8c0a189ff017a 0xa5c16880bf063a 0xe8c1db82190f0a)) (q (w 0x1e8c18980950f82 0x22ba008c14b0022 0x28c400887d91572 0x1e1441784d5052e) (w 0x52c52140118296 0x1b3c16e40958022 0x30c2fd80f30be6 0xdc42d80950152))) (q (q (w 0x20bc008873f06c6 0x460a58785052e 0x1fc203814110cd 0x1fe14d86771162) (w 0x25600886670fe5 0x1b1436885c500fd 0x94406187630152 0x2484060873f14ea)) (q (w 0x1e1400887f3144e 0x243c04a87c10296 0x1e14060873f0536 0x13f455540118296) (w 0x442be857b0946 0x4643c88af02a6 0x184a03fc6150511 0x68c17f40958552)))))) (q (q (q (q (q (w 0x4a60f48b38817f 0x249a0a0c4bd12f9 0xb8c101414b8552 0xea41d6849c82a7) (w 0x80e0ae8a2c8347 0x2b9a10cc3631075 0xea41d384b3067a 0x17841b04289875a)) (q (w 0x2c004863a85ff 0xd7e2d38010867b 0x421d1c59d0021 0x110c00843b78b46) (w 0x104e20980108817 0x42221c4490021 0x111c008416b82d6 0x11062208010888f))) (q (q (w 0x42224c4650021 0x11f4008446388c6 0x103e207801088cb 0x420b9c1730021) (w 0x10ec00844398872 0x118623080108877 0x420b3c1670021 0x120c008446b88fe)) (q (w 0x11a623684688023 0xf3a1e6c46d0799 0x11b42d443cf88da 0x1056236841488df) (w 0x105a228c46d08a1 0x102c157441788da 0x11b6226898a855f 0x12239c37d0915)))) (q (q (q (w 0x13140e040058982 0x6e1d4801a8383 0x15f208ec28f0239 0x10ec19e447d8816) (w 0x120e2be812d08ff 0x122e11689450f35 0x156412983870435 0x12564f28999137a)) (q (w 0x12341ce84fd0679 0xdc402f8a790922 0xdcc02e806106d6 0xe9c2678ab6873b) (w 0x20ea24ec3ab075a 0x15fc21e84a38ac2 0x2294427849d09d6 0x29e4429839d104e))) (q (q (w 0x1841b5837100be 0x1cda1cec37300ba 0xa643dc877d054e 0xe742af8852893b) (w 0x1cdc11187b8873b 0x154c101828d0efa 0xa446786910aea 0x28dc05986b90d7e)) (q (w 0x133c1d18a290916 0xe7442b859b109e 0x157c42340b3904e 0x88a059c0b30447) (w 0x15f421e833d09fa 0x128c059812d0af6 0xeac24240b390a6 0x68a19ec0b3107e))))) (q (q (q (q (w 0xcf433d839d8bc6 0xcf641380b3097a 0x122e14b828d0939 0x17425889e514f1) (w 0xdc41b5806100be 0x12dc42780b306e6 0x12f4413449d8166 0xcf619e8852894b)) (q (w 0x129e05984c1104d 0x150c42b84eb12ad 0xeac1d683a7131a 0xe7437044a98166) (w 0x1a4459b439d8166 0x12a451486bf0afa 0xeac1d3839d131a 0x2cc3f5877d094e))) (q (q (w 0x215c2d082228953 0xeac1d6839d0b0e 0x213c429877d094e 0x68a111c7eb0952) (w 0x129c2ba86c51172 0x214c11182970166 0x12942ba41a38efa 0x20cc3ad42238166)) (q (w 0x28b410181570e6e 0x68c11186cf0d22 0x24e4401863a8407 0x1cdc2b7824d01b6) (w 0xa1c14682990f72 0x214c0d1833d0406 0x18ec47884a281b7 0x36c3f582a9137a)))) (q (q (q (w 0x247206dc8530346 0x255c224848309c6 0x36c1af833d10ae 0xd7c5ab84828347) (w 0x111c2c0420381b6 0xeac1ce898c8447 0x213c0d18853093a 0x2ad20d1c0b30406)) (q (w 0xa7c3dc82d91386 0x10c4119877d1222 0xf44205840f0762 0xeb41d383631076) (w 0x1fac06d833d0756 0x80e05984b70346 0xbf42bc840b0945 0x11242ca8591043a))) (q (q (w 0x80c42b85670746 0x2cc06d833d0a72 0x36c223847e8407 0xcf4207821885fb) (w 0x299c53c421981b6 0x17c02e883b0512 0xdcc1b8836b00c2 0x213c42188270166)) (q (w 0x5d202ec0db0406 0xf4441483f10182 0x94202813500ba 0x2cc008846b0126) (w 0x210c10c81a3067a 0x15d202ec0db0406 0x12f41d483a705fe 0x2b942458339104e))))))) (q (q (q (q (q (q (w 0x1fac19e82190166 0x112442b81070346 0x68c3f5833d00ba 0x112454b405d81b6) (w 0xbf408388570ace 0x213c421805d0816 0x1fac06d833d0406 0x261a02ec8530346)) (q (w 0xf44186405f8536 0x24e14d82dc80c3 0x2ce28e82210a91 0xc3a06dc4270ab9) (w 0x2052083c0090016 0xf041b08369006a 0x1b1201aca0105ce 0x1744d7413582a6))) (q (q (w 0x68e02e880082eb 0x16f2101c05d1435 0x174332421980ba 0xb7602e85c08513) (w 0x1752031c05d00c5 0x1742ec42fd80ba 0xcf602e85b885ff 0x242a1b4c05d0cd1)) (q (w 0x174529436b80ba 0xdce02e860686e3 0x17720e7c05d039d 0x174176439d80ba) (w 0xe9e02e88a885db 0x18021d4c05d0771 0x1740a443ab80ba 0xeb602e83ca8293)))) (q (q (q (w 0x60a1d8c05d1141 0x17408e418380ba 0x17602e814c823b 0x1b20a6c28f1545) (w 0x8cc18f43b98a2a 0x77c28081fa8797 0x1016060891483bf 0x268a213c64d0511)) (q (w 0x9b415f4431896e 0x2c62235c24f04db 0x44e089862b00de 0x11fe06481230011) (w 0x1572222c1fd0889 0x28f2241c24d03d2 0x39406188fb143a 0x122e1b18865035a))) (q (q (w 0x48607f80ab0241 0x12764468a2315bd 0x11062208439167d 0x1652251c2af0af9) (w 0x226a252c5670892 0xe8c25144a78556 0x12a6596885c8947 0x12a2255c2a91469)) (q (w 0x4041d844ad8a1e 0x232c39d40ff81fe 0x130640684a88967 0x24b2272c40b0af1) (w 0x79c3154511855a 0x157c57488828a57 0x223c4fb886507c2 0x23c458d452f8afa))))) (q (q (q (q (w 0x12f42ba45318552 0x53c22f87ac8a67 0x20a425b876d1316 0x102c51c840f0006) (w 0x229423745378e92 0x1ff4297899f0a6e 0x269c4fb88650a62 0xec3f14537911e)) (q (w 0x22c42f7852501da 0x21c4068863d0c82 0x1ff458e888f0a6e 0x1f2c4fb88650a62) (w 0x188201dc9a70e92 0x14bc447846f114a 0x14ee4fb88650a62 0x1db42af846d1105))) (q (q (w 0xb440e2898f0f5a 0x344261824288db 0xec23687e3049e 0x223c29b88711472) (w 0x14bc29887fd163a 0x14ec4d387490f96 0x19f2121c9f710ca 0x17a43d6876d045a)) (q (w 0x1f8c12188831316 0x1ff43e5803b08da 0x269c3a48531163a 0x27dc432840b111e) (w 0xee297853b1472 0x1f8c29288b308d9 0xec0a7876d0bd2 0x14c458e87fd0f96)))) (q (q (q (w 0x21c444789a70e92 0x28e44fb88650a6e 0x240a01dc52f0a76 0x84187424385a2) (w 0xd8c43280530176 0x23a010c03b134e 0x10fc4a4403b8176 0x140c46d803c811f)) (q (w 0x4fa01ec5f51106 0x1de209fc55b04a6 0xfb4544446d8062 0x143c2bf83e109fe) (w 0x1c84176837287c3 0x248449442ed9046 0x8ac40a87ad12e6 0x20e401b81bf044a))) (q (q (w 0xd4a1b9c0210f1e 0x34406782190ca6 0x15841f0886486a7 0x3c11587ad0987) (w 0x11041f7400f89a2 0x1eb41e8840f09fe 0x28ac19f822b10ca 0x6c1b289730672)) (q (w 0x185430f800f0326 0x33c5cc86d10d9e 0x21c4268802d0196 0x130c441400f81a2) (w 0x6e11587ad030a 0x5d400d85c30009 0x20e42688823044a 0x9d409882ec8037)))))) (q (q (q (q (q (w 0x65c4118b6f023a 0x4e07780f10026 0x1954024853f093d 0x33c00d833d002a) (w 0x89411988b10026 0x187c002844f08da 0x1b3c45c85c50c2a 0x18b45cc86c50da2)) (q (w 0xdc2688721032e 0x3c31040059072 0x187c1b9400f9072 0x6144418b990d9e) (w 0x3c0ba85c3037a 0x208c11282350466 0x1441c803709a2 0x163e580d1019e))) (q (q (w 0x4a2007c2531005 0x2baa009c2a3034a 0x244453640159566 0x1c94153874a8037) (w 0x12622c8082805b 0x33e0df81ed0475 0x5541c980b50b69 0xefc07a804708ea)) (q (w 0x75404b85de808f 0x46c08c82b703de 0x10e21b80430b6a 0x246c042c08508e9) (w 0x19740218368812f 0x11e2021c64f0c2e 0x2d42dd807900f6 0xd1404b8043085e)))) (q (q (q (w 0x192c2f285af008e 0xd5405386510a2a 0x34c2f683fb069e 0x1a4442c83fd0ac2) (w 0x239c318861d0cb6 0x137437286e30dc2 0x6c40d784cb0366 0x11641fc84d109aa)) (q (w 0x63400e829111aa 0x760c78193032e 0x258a021c6a309ad 0x244447880c10666) (w 0x1d0442e8797055a 0x15fa023c55f0f0e 0x83c02380798a06 0xab44834047814e))) (q (q (w 0x21843a2878b022a 0x11e2af804710fe 0x12542f684cf0f15 0x15f429a846f0402) (w 0xfec1a780c900f2 0x1d04462885c80f7 0x160c215807b0f0e 0xfec1a78499014e)) (q (w 0x7422c86e30cb6 0x18bc137818d0aea 0x15842af84dd0dca 0x2d646a8ae10d8a) (w 0x15041de85df06d1 0x194432486a309ae 0xd742f68355040a 0x157c34580b508ea))))) (q (q (q (q (w 0x741fc88590dc2 0x12641a780a70a2a 0x1164371865b07f6 0x18bc137818d0aea) (w 0x2b8436284dd0dca 0xc4c0808160816b 0x15ec161846f0f9e 0x139c039855901f6)) (q (w 0xf2429c853509c6 0x195432986030cde 0xd742f683550402 0x160c48d8475083a) (w 0x9c406a86dd0d16 0xfec1a78499014e 0x15d422c86e30cb6 0x1b94317826f031a))) (q (q (w 0x235457086c509ba 0x1d02069c0b506da 0x1ec06ac7871066 0x34c215842f12c2) (w 0x12640538583016a 0x1b8c32d83fb069e 0x6342ba801d08b2 0x1374372862f04de)) (q (w 0x235457086c50abe 0x13ac1e3854680f7 0x354091857f008e 0x11e2af80a70a2a) (w 0xd541e386490085 0x10e0aa88ab08f2 0x10ac021804712c1 0x126403d80970092)))) (q (q (q (w 0xfec0c6801d069e 0x1b8c317865b04de 0x15d42af84dd0dca 0x1a2c35a86c50ac2) (w 0x11642c188d515c2 0x1d04496869c803b 0x1e02021c4951222 0x10e02187270ce6)) (q (w 0x304023cb550d55 0x1dd439787ef0a22 0xfec1a785830086 0x158426e86e30cb6) (w 0xa4c14384590abe 0x10e00e828d0522 0x1dd43c589e50f0d 0x3044e387e88093))) (q (q (w 0x146c02484b30e6a 0x178c1fe826b093e 0x1b8c37084710cb6 0x15842af857309ba) (w 0xa3414882930086 0x1cba00ec459003a 0x10e49382a9123e 0x10c39389650ee9)) (q (w 0x1cb45bf87cc8087 0x10e02187730faa 0x1c9c3c084090ee9 0xb6417180428093) (w 0x16944794043803a 0x10a03dc73b0e8a 0x102425340438ac2 0x1f3c3f4807b049e))))))))) (q (q (q (q (q (q (q (q (w 0x19dc47b84850ac2 0x65c25f85750d8a 0xb6422c80430522 0x2ac2021c01d05c6) (w 0x1b7c1398575092e 0x19dc33c862f0d8a 0x34422c83fd0cfe 0x16ba021c0430526)) (q (w 0x6d411d81871032 0x1441d58aea80f7 0x2164367869111ce 0x1b1433b840107f2) (w 0x1b1433b85ed08b2 0x21423b405188b2 0x1cbc1548726810b 0x27841a14097923e))) (q (q (w 0x1da205ac57d0af6 0x236c3a2842b0056 0x218412e84090afe 0x116412780b50b4a) (w 0x1fe445287f48057 0x2d6411e402b8056 0x11bc127857d0af6 0x24a408940b58fde)) (q (w 0x1bb4005879711f6 0x27842bb83a10012 0x34e1278b5913fa 0x26004800b0225) (w 0xc9403a83cd007d 0x16c48881e30646 0x24087810d070a 0x143c28685e9049e)))) (q (q (q (w 0x2d6415e89fd1332 0x1d9201fc24f0812 0x1e1c23c809502a2 0x15d455884d10a7a) (w 0x19e434586c50dbe 0xa4c06883fd0cee 0x1164204803f0e82 0x2d4069857d049e)) (q (w 0x15842af802b0a72 0x1f3c2c182cf05b2 0x15d201fc01d05c6 0x34426883fd13ae) (w 0x266439d87810526 0x5444b0405b894e 0x19dc34586c508ee 0x25614980d107fa))) (q (q (w 0x14436786910109 0x12433882910aea 0x25420482e905d6 0xfc46d857f0856) (w 0x14e405a824f00b6 0xb64021802b0b06 0x1f3c2af8561059e 0x271c22c801d05c6)) (q (w 0x25434781e70a4e 0xfc46d857f0856 0x93c15e805b0812 0xac29c80b508b2) (w 0xb3c16c85610abe 0x7417187cf0b06 0xae1bd8384803b 0x1a9201fc55f0ec9))))) (q (q (q (q (w 0xaac496874b137a 0x12606085b28087 0x24541328253061d 0x1b12024c04900a3) (w 0x1c9414989610d32 0x13f42e6405b8092 0x10ec14184f90a02 0xd7c096857b0afa)) (q (w 0x1d4400e805b0ea6 0x258436288b1127e 0x12439280d10526 0xb6414685c68093) (w 0x145424b82f280b7 0xf5419b4085831a 0x27e271809e812b 0x130205ac41f08d1))) (q (q (w 0xa5c0cf40d38ac2 0x4061ac818081ab 0x15f2086c6270355 0x103c00141138746) (w 0x244433689c68007 0x148a08ac78d0552 0x23c4342411989fa 0x47612886848237)) (q (w 0x46a094c5610f55 0x1eaa08dc29f1222 0x12443d241558abe 0xdc1b2833902aa) (w 0x1b3c30f811b0ede 0x22fc39482990aea 0x15bc25e87a106a2 0x1e643d588bb03d2)))) (q (q (q (w 0x46e3ca81290f3e 0x98c06089090769 0xf442ab824d053e 0x4640ff857e82c3) (w 0x157c3d2418587a6 0x1eac08d8185030f 0x1eaa08dc1290f3e 0x103c5724129830e)) (q (w 0x67e24d8704830b 0x11f20d2c59f0259 0x199c08d41ab86be 0x24604883288237) (w 0x1ca2043c251010d 0x103c20987a115f2 0x1eb20d7c11b0f22 0x299c18d83b7003a))) (q (q (w 0x6c608d87910f56 0x4a602287a10252 0x6ce27583b90a85 0x6d620980c111a5) (w 0xd841a881fd0365 0x1b3c366861f0c0a 0x167c3ca828d0aea 0x6d400e83c10f5a)) (q (w 0xd242be83d90afe 0x1e8408d87910672 0x1ea4267804506b2 0x5543d287ab0252) (w 0x258c08c84928253 0x5543d281290182 0x184052811c8253 0x159c21483af004a)))))) (q (q (q (q (q (w 0x46c094841508ce 0x2942ae406187a6 0x118c2148a070d0a 0xa4c2ba40a587a6) (w 0x1eac25e811b0f22 0x5540d786c482ab 0x24cc03080a503fa 0x552030c1290e52)) (q (w 0x1e84068835113b2 0x46c3c881fd0ace 0x157404e811c814b 0x4a43948061014a) (w 0x133c2ba406187a6 0x22c436281b10f52 0x1e443d582931352 0x22943d4409d8236))) (q (q (w 0x1eac1498575099e 0x1572052c11b0f22 0x1ea2043c3d3010e 0x1e840f981b700f2) (w 0x46c3c882e3013a 0x1ca405286c511ce 0x23ac1c5409d8252 0x25642078461137e)) (q (w 0x27b208ec3d30046 0xd6400e802b06be 0x257408e81f30f42 0x15f408787a909d6) (w 0x2743c980790afe 0x1eac05286cd0c0a 0x4a4394811b0f22 0x21c2ac80610f5a)))) (q (q (q (w 0x118453d838a8057 0xe42030c3d3081e 0x1eac0c384910056 0x21e22181128057) (w 0x1e7c21e802b0f31 0x1eac08c84fd0ac2 0x1eac2af84ae8057 0x1eac2af87a50056)) (q (w 0x27645c819a8057 0x2961e8840f07e1 0xbe418880b50b2d 0x4ec234406f80de) (w 0x80a089c425021f 0x104c1d24119815e 0x476155811b8182 0x4a614981510b7d))) (q (q (w 0x23da09dc10b08d5 0x9ca0aac4d1032e 0x94c12c4187874e 0x231c061869b089a) (w 0xfd423f8b9c8337 0x6be22680c912c6 0x95a0d8c8eb0819 0x208451041b38ade)) (q (w 0x231c1288258836b 0x6bc02c83910212 0x113406481230186 0x4261438a3480b3) (w 0xa020d7c4ab0fdd 0x7562be812314fe 0xa2402786530115 0x10ac5b180f71276))))) (q (q (q (q (w 0x146c27584f10afe 0x2b342a585190a3e 0x239c30f86910c0a 0x15d436286cf0d9a) (w 0x219443083c10456 0x7542cf85a506be 0x1e0443184d50952 0x201c3858109035e)) (q (w 0x22e015819b0fde 0x22c41b41099056 0x1d2400e873c8337 0x22c02c889e835f) (w 0x402045c19b0212 0xe1a080c1a703d2 0x1ce41e7410984a6 0x2c2440280fe8337))) (q (q (w 0x103c10a40ff8592 0x75620d8478834f 0x11ea0f1c4570b0d 0x103c46441d583aa) (w 0xcbc213834683db 0xbbc13b801283df 0x10c39240138546 0x69e1e881a68087)) (q (w 0xcaa021c2930085 0x5ce155817306be 0x22720ffcb4904bd 0xb8c15a42019172) (w 0x81650785428407 0x210210ac5070055 0xd64053423b8556 0x96613c820f03e6)))) (q (q (q (w 0x9ae21d8447139d 0xe7204fc1f3013d 0xf041e3845908ba 0x239c2c384bb0a36) (w 0x15fa13ac51b1172 0x10f400442778816 0x279c2be85590e1a 0xbd42cf81a50162)) (q (w 0x4143a4400992ae 0x15f453f868e8163 0xc4c237869f034b 0x262c01542798b06) (w 0xa261db8a668503 0xa8e082848d0e81 0x1ae446788d70ae9 0x146c57a854505ae))) (q (q (w 0x90413842eb8002 0xf1445888e715b6 0x23941cc86c50776 0x1cac14682d90aea) (w 0x1cd426782eb0906 0x41c116841907a6 0x13f4287850d0056 0x1b9c39882a309d6)) (q (w 0x1d0414487450002 0x41634f840b020a 0x41a120c55f0e81 0x9e2138c4f90a12) (w 0x160c0588741114a 0x158439d40b1820a 0x166c5ab8a0484f3 0x111c3ce42a38992))))))) (q (q (q (q (q (q (w 0xbae2be8a7f0876 0xd7c3a481050e5d 0xbac12041058746 0x1d1a082c747020a) (w 0x95c29342eb8abe 0x158439d816100a6 0xbbe0b0855c85db 0xbce18982ed0a9d)) (q (w 0x1a3432088cf0c15 0xaa18dc105044e 0x1c9418d8323926a 0x2c43a4859b0546) (w 0x1c942b182788547 0x18140eb82da84f3 0x15d436786cd0d22 0x2c43a4872d0602))) (q (q (w 0xa8c3a282330ce2 0x55c176872705e6 0x9e4524810504f2 0xa8c3a286710466) (w 0xbcc08282ed0e4e 0x75c333872e83af 0x9e61158ac883af 0x1d1a151c0b10e5d)) (q (w 0x43c2cc41d783ae 0xafc15e820912be 0x15745508a8c821f 0x1d1a176c42105b7) (w 0xf5c16d42418482 0x75c3958747035e 0xb6e17680ad020a 0xbac3a084fd0c49)))) (q (q (q (w 0x13ca175c2db0afe 0x1e742ae826512da 0x3c54682db0482 0x255c0828747035e) (w 0xb6c120879d09fa 0x229a0d7c1d70e56 0xbac12081af0a1a 0x9061c0802a835f)) (q (w 0x1d143a481550d89 0x6942d2859f0aea 0x15842af873b0e82 0x1b120aac4bf0522) (w 0x12fc14885750402 0x8061488574834b 0x1ba16dc9450055 0xca40b881650422))) (q (q (w 0x167c05682ab0656 0x13ac287824080df 0x5c647e86aa82cb 0x15fa0fbc1f708f1) (w 0x251c3fe42118686 0xaac33942418fde 0x220c28184e485d7 0xedc2b0855f0982)) (q (w 0xbce2af887e85db 0x254218dc2cf02e5 0x3443b0432f85a2 0xc6c4b843378e4a) (w 0xc6e14886c51162 0xc6c3f884850fd1 0x24842cb84530892 0x161433b81a50a2a))))) (q (q (q (q (w 0x22c44b882cf16ce 0xc6e0cb82910d8a 0xb3c18d8173065d 0xa4436288b112e2) (w 0x248425287f082e7 0xb3c397832f01a2 0xd7c23e80d28637 0x16140b9831b067f)) (q (w 0x25c40cb827316ce 0x5ce14886c51162 0x15ec59f84fd0c41 0xd8c260431b825a) (w 0x15f418d843d068b 0xdac1e081d48637 0x145c236889906a6 0xc6a0eac151032e))) (q (q (w 0x1d2441181d51446 0x1b4430a88b9034a 0xb7c2c286cf0d22 0x29f40cb827316ce) (w 0x22c44b882e104d2 0xa4425f81730d8a 0x11dc21580ac8637 0x165c229815502a2)) (q (w 0x1a440d285150b3e 0x22c44b882cf0d9e 0xc6c0b982910d8a 0xc440ea8a22815b) (w 0xcbc3f280d10fe2 0x145425f80ad0e5e 0x1b4430a88b9034a 0xb7c2c286cf0d22)))) (q (q (q (w 0x29f40cb827316ce 0x25c417082cf04d2 0x5cc14886c51162 0x11b45758352815b) (w 0xea451a41d5832e 0x3ac0df853f08ea 0x145c236833d03aa 0x288c15887e50ea6)) (q (w 0x65c0d682690b3e 0x20c549431b85c2 0xcc425040838062 0x185418d81a48663) (w 0x161436786910da2 0x29f41398b6705be 0x12fc45c897104d2 0x65c36288b1015a))) (q (q (w 0x1fc218dc1730522 0xc6c22989e30b3e 0xb3c2c281a50a2a 0x22c413980d112e2) (w 0xc6e0cb82910d8a 0x40c01b80cf0571 0x17dc1ba84df0792 0xbf417886230cd6)) (q (w 0x20c0ea806305ba 0xb8430a847901ea 0x23ec19b4083832e 0x11d421580170622) (w 0x6f4311807b0a7e 0x3ac03182fd037e 0x114c041814302b6 0x6b45b7831b0b2e)))))) (q (q (q (q (q (w 0x91c15981a50a2a 0x1b3c34886d10c2a 0x9cc5b382df0b0a 0xb84167826914fa) (w 0x5cc14888b112e2 0x65c36288b90662 0x1cba00bc0ad097e 0x22c42c2801702aa)) (q (w 0xd4a00bc6c50522 0x18e0cb846d0782 0x7dc0758005037d 0x11b417f868700c6) (w 0x1a4436886150916 0x9a453e82df0d9e 0x12fc45c897105c2 0x9cc06880ad0eda))) (q (q (w 0x22c45b380170e92 0x5cc0cb82910d8a 0x25c4175832e800b 0x65c4588b6710ca) (w 0x1436282910ac2 0x1fc42088240802f 0x1fbc01287e911f2 0x9cc0638b670b0a)) (q (w 0x1b1445c82911162 0xb3c0378005032e 0xa4436288b112e2 0x158400b800502e6) (w 0x1625f82910aea 0xaa00bc51b0349 0x24a4015406383f2 0x26f453289c680df)))) (q (q (q (w 0x20e48880dc80f7 0x20a056ca8504c5 0x30c5434083855a 0xaa067c36310c2) (w 0x14cc41a40dd83f6 0x233c0298a650582 0x160c16b898f0c82 0x1da444582990fbe)) (q (w 0x2992075c7f9019e 0x3d60b0805304ae 0x934446856905dd 0x69c43640eb81d6) (w 0xb1c4c782430c7a 0x33c3b4814f0532 0x24c2081c2d11116 0x90c4364143881e))) (q (q (w 0x26fc1e988eb0286 0xa640728a3b08c6 0x102c2bc87df0f8e 0x556588887e8287) (w 0x40c4468a390286 0x222c07587c70207 0x1da40a787df058e 0x46c3a287f9019e)) (q (w 0x40c43040eb8706 0x1d143e38363029e 0xb1c07582ad053e 0x1fe406787690fbe) (w 0x20c3a240eb9116 0xe8c23e83828207 0x50e48882668237 0x9bc2c480850ae9))))) (q (q (q (q (w 0x190445888e7119e 0x745c3886d0c7a 0x222c0678769051a 0x1b64436408585ae) (w 0x4f43a2856f0532 0x14c53280c10342 0x223404287c7053e 0x3ac3ef80cf0ed2)) (q (w 0x3d2042c88b0ff2 0x3ec4df40f58ad2 0x21b44e682b708ce 0xb440ab82c70486) (w 0xa345c3863d048e 0x1da407a87c71116 0x30405640f5819e 0x3d43a282ad0a22))) (q (q (w 0x1fe407587df010a 0x21644582f30706 0xe0a056c21d0331 0x218203dc08500f6) (w 0x1ea042c3630286 0xaa43fc40eb924e 0x13f417940f581d6 0x222c2be857b0082)) (q (w 0x16c030886c8083 0xc64179863d1476 0x11bc13b840b01ca 0xa7c3e382d90082) (w 0xa1c0678769029e 0xd8c430831301d6 0x16e44580f50b06 0x16c165855f14b9)))) (q (q (q (w 0x2184020846f04ee 0x222c07a831306c6 0x16e2c180cf0ed2 0x288c1c185210011) (w 0x223403d80cf0ff2 0x43e571810e81eb 0x99405481411069 0x33c3b4814f050e)) (q (w 0x159c43680d1049e 0x3d414f87c7111a 0x3ac445805b00f6 0x93c1b18861021e) (w 0x16c03d888d0236 0x3d64e2807a81d7 0xc2c1e983e30421 0x3d45328155090e))) (q (q (w 0x218402080eb0b1e 0x1ec02d888d06c6 0x52c3fc40418206 0x3ae2af834280b7) (w 0x21842be857b087a 0x40e44580f586c6 0xc3424883e504c9 0xc4c020846f05e6)) (q (w 0x1ec127836310c2 0x1412087c1031116 0xc16c886d1146 0x40c087840b1472) (w 0x218414f824f0f8e 0xd8c14c814f010a 0x10406787691116 0x16c03d80830e8a)))))))) (q (q (q (q (q (q (w 0xc4114400380f6 0x16e122802a8083 0xaa03dc50f0055 0x77401540838a16) (w 0x33e0f58512810b 0xaa081c5010055 0x27a4015410f83c2 0x4f60f589688237)) (q (w 0x295a0a0c1eb0e99 0x198c015414383d6 0x56e27d802a82ab 0xaa0b9c3790055) (w 0x76c01541998bf2 0x6f6527802a8343 0xaa0a3c1470055 0x9ec01541bf9682))) (q (q (w 0x15602a802a83ab 0xaa0edc3e10055 0x77c01541dd895a 0xae4f9802a83bf) (w 0x22a02cc1eb00b1 0x7ac2f8408b83d6 0x260f5800883c3 0x149a0f5c99b0e55)) (q (w 0x20240f541f78182 0x15404a41eb8626 0xf4c1f181a0812b 0x7e61da82648343) (w 0x1b5a0b8c91502e1 0x15f40968a7f0876 0x846001878a83f7 0x3b210ec2ed111d)))) (q (q (q (w 0x2672066c0cd0156 0x1db4165822711d2 0xa6c29c803d093a 0x223c10e80210f1e) (w 0x220c10a85f51106 0x27543ac403d8bea 0x4b420f8178843b 0x166c22284c90af6)) (q (w 0x10c09a896082f3 0x1dac024876103e6 0x1d641e086a88087 0xce427e821b069e) (w 0x1da43b58491091a 0x1243b0413583e6 0x1dac0fe81f30eda 0xc9c00d875e8437))) (q (q (w 0x90605d830e8453 0x1dac14b8a7712c1 0x47c27a4245844e 0xa8439281490c12) (w 0xf2c0518a250e9e 0x1b4430a86470dd6 0x1dac268828712c2 0x2454352411f8466)) (q (w 0x23fc0de828107da 0x1dac01f83270ebe 0x27140ea82408293 0x29615780a4837b) (w 0x94419384070ebd 0x1d3c14f874a83ab 0x191c16281c5023e 0x1dac14389610da2))))) (q (q (q (q (w 0x124080874e823f 0x1dac251895d0eda 0x99e3b08251064e 0x31c19b817f0e9d) (w 0xc7407681fd059e 0x15f4133815d08de 0x1b442e286470afe 0x754054822d12c2)) (q (w 0x304392876b050e 0x47c3a883270ebe 0x1d4c11487690292 0x293421e852a82ff) (w 0x1d44193875f02fe 0x1d4c3b48149023e 0x9941148251000e 0x904132417f84a2))) (q (q (w 0x5fc133c24f03ab 0x1da40a4811f0ea2 0x8a4193875f0ea6 0xc9c0ea875e823f) (w 0x1d8452380a48293 0x1d440a082d10a4a 0x1b144588149049e 0xa1c4b086d10c8e)) (q (w 0xc9c3af82410ed6 0xa7c3a782ad0e4a 0xb5c12a876c814b 0x1d440a08245059e) (w 0x1d7c12089c50283 0x8a4052874b064e 0x1daa052c753023e 0x29410a87650abe)))) (q (q (q (w 0x86c0a940a5823e 0x2fc3a787510eda 0xc9c3af829f037a 0x1dac14389610d8a) (w 0xc9c202875e8293 0x4de09b875882ff 0x245419180a9076e 0x5243a5817f0e4a)) (q (w 0x258436885c50ea6 0x47c3b58229050e 0x37c2bf4149814a 0xe54093820f0a9a) (w 0x1d3c0f484830202 0x1db420387610092 0x1d7c3a9814102f2 0x1c08f876b064e))) (q (q (w 0x1e0a480a504a2 0x86c16c89dd0599 0xa7c05f874f0eda 0x47c05280070e96) (w 0xa1c4b086c511ce 0x1e3a9876b0452 0x1b12052c3270945 0xa3416c896100e2)) (q (w 0x1c600387530ed6 0x1dac14c82970059 0x1512016c3270ebe 0x258436686051386) (w 0x146c038874f005a 0x12dc11680a50eda 0x1dac15782890ed2 0xb63a98007064e)))))) (q (q (q (q (w 0xa3439288bf0e9d 0xc9c3af876b0532 0x1b442e2813680e3 0x1d4c054807112c2) (w 0xc9c3af80c10e4a 0x722052c76b005a 0xa4052874b053e 0x904392815d01e6)) (q (w 0x1d7c54a80a90182 0x1b442e2802d064e 0x1dac3a9807112c2 0x1da404e81748053) (w 0x229425e802f0066 0x57407980ed0eb2 0x304120872502ee 0xc9c3af87550152))) (q (q (w 0x1714362802d000e 0x1d4c03889610da2 0x1e014874f0ed6 0x22943a881c50ed1) (w 0x1b443238265049e 0x1d4c3b5807112c2 0xb6c00380290e9e 0xa602a81d4800f)) (q (w 0xb60ef81c30331 0xfa038c3d30129 0x6a003c76b000e 0x6e193875f050e) (w 0xc9c3af80bb0d49 0x1c14e8a3f1222 0x2761af84e4812b 0x268457581310b19)))) (q (q (q (w 0x167c3b681e3009e 0x13c411782210af6 0x133c1e085430a92 0x1b1447387550dd6) (w 0x1b3430286cf0d22 0x2743b5801b12c2 0x296193875f000e 0x1d6405289e50ed1)) (q (w 0x136416d84e90a2a 0x1a05dc00709fa 0x4d43b040bf93ca 0x1db421580f70a36) (w 0x1a4430f80090192 0x27400d89610d9e 0x136427e80a5000e 0x1da4193875f05b6))) (w 0x76c76b017e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(1,16107511920),(2,544992183720534057),(3,12886179868),(4,9408798850427923955757),(5,128657491853475),(6,131952268165232),(7,16510541971),(8,9445732885817342558304),(9,106115422937257),(10,10367579129515283652640),(11,4686017992406457573417),(13,10469449756),(14,572023679639806007),(15,1477237857751474183),(16,17047036030),(17,1144050109400924263),(18,1630311),(19,1144046262787883111),(20,981901829305942060),(21,14765629484),(22,8670802978442430406700),(26,4259888804488535894190497617481600876199501865),(28,9740205143287027277828),(29,8412706206641659936915),(30,139654150995993),(31,125354795540508),(32,732891937394493123879929847825),(33,477892007957054150972377727004),(34,120960709206169),(35,864792293458198592),(36,5755956174676348559388),(39,2576128492272046993798200480104454),(40,148),(41,12282306708),(42,981887535050678316),(44,125908376854573),(45,132503030800428),(46,381127218218367429747647387086494875320324),(47,84629271813875194875027476),(48,66499000721099919480520800),(49,96768432898092),(50,140203907735654),(52,106114751733918),(53,1080989263015518311),(54,135255903748198),(55,17181745196),(56,959382731657461804),(57,135253219131494),(58,11678236816),(59,11678236689),(60,16175112412),(61,15906676780),(62,12281905192),(63,130870389401350765958996004),(64,8053506088),(65,16175177772),(66,102815814148140),(67,17114046560),(68,990912328639176863),(69,86317300449325),(70,828759099802132625),(71,1144042963044900990),(72,9445602264933326971031),(73,1693419985244069913),(74,12282200092),(75,101709120864280),(77,1080956273908129837),(78,129756667846752),(79,1067482318732836966),(80,963836294646145047),(81,96718529974003136775774256),(82,584354850819124075186585182236),(83,130855172620390),(86,1080995317913477223),(87,84626873593025476553809925),(88,83571407069208),(89,111225344837137533896089645),(90,1004424227301081185),(91,12349284380),(93,1058471817923231772),(95,132506520354844),(100,15772459228),(102,84628017358712040956567571),(103,8855504637150434525229),(105,1736825),(106,4464621008333893500969),(107,27204003916433218269806615),(108,89070442053660),(109,135254628515995),(110,129754184630316),(111,128657693253660),(112,125358553686081),(113,8412706208291128754380),(117,130306758615152),(118,8671001141772963880988),(122,140753595474032),(123,106390158108042179981795401),(126,11584834534455803895837),(127,52174348958162770623602810949646467076),(129,15906725932),(130,10201333784),(131,15705260236),(132,15772049570),(134,131952670613609),(135,129205167022124),(137,122609909063777),(138,117110941351976),(140,381127218218367429747905664025373840711700),(141,1058450378587562028),(142,117110941622368),(144,703177749821822151431014260755),(145,15369609373),(146,128657693253752),(148,299615645240548861401010249753),(149,11437526309087750840345),(150,2097357),(154,6653259296081703626257545271451676),(156,72543445203088799530090599),(157,1157545513711001757),(158,131403116462125),(159,74356907868122320521814168),(161,864753254150807593),(162,84626873656075321581182996),(163,16174817324),(165,12953542825),(166,38387564200828335559090201),(169,124830667245307959116759095),(170,104466155331628),(172,12953297049),(173,130306758606892),(175,111225344823623436009480237),(176,117112149827753),(178,111229920192623266858074153),(179,88521357598816),(180,12987016787981905403921),(181,88521223381088),(183,92368909377561),(184,12886114368),(185,140751783526444),(190,15237474508084322050083),(192,1108016363505762406),(193,2150158270166174178968100162125830),(194,990910129817288800),(195,51508923614365239728020930173142695940),(197,247607956756579826726766428164),(205,77380144857966262898753633),(206,10847144907794660253730),(207,7464206539726112064183526400270375),(208,959382730046611500),(209,6287861433851449305176072557559812),(210,544996034964021289),(211,1022603460071413378718280122423),(212,819750800968704162),(213,14295769184),(215,135252883472408),(216,609133602644441523650286543000),(217,118211594346659),(218,18777536198214840466400313523868827673),(219,1720444884228038718),(220,89464680070537568997154854),(223,17181794348),(224,794791661102189346211097845801),(227,1108014165824995506),(229,14228070472),(231,4103509998749566693001990584835884055947100166),(232,15495773987504701005869),(235,135252212383768),(237,1144040213728706604),(238,130306355658796),(240,1080994217999425581),(241,1720444884026663003),(242,1058452027854962863),(244,16577388646),(245,819747501359243321),(246,9076798001594171441248),(247,32040223973972566092587012),(249,16577650790),(251,117108861214744),(252,135254225862818),(253,1153047411573915712),(254,17114783846),(255,1507382),(256,1693419987324559401),(257,11585127268431583174698),(258,4103490942438558626982569219207300248569626630),(260,131957435752551),(261,128452426897000134244384806),(262,8377090783555639170393068859482185),(264,16107044904),(265,100067035119783),(267,140203773485158),(268,1783450743219552262),(270,911171021190455459462798245916),(273,140753327726688),(280,96717644530288698027515933),(283,8117522257818525302825),(284,1612349146718330947),(285,12953264248),(286,1053963823135326272),(287,792315780876008606474164346905),(288,14295515285),(289,215421214094099937569714470937),(291,3383611),(299,135254024577187),(300,132506923090022),(302,8855504625597776658490),(307,14295720098),(309,128657692491872),(310,1157531219657113754),(312,16175177946),(314,1022576860013924956294701457414),(315,15839436896),(316,111225344864159682825396265),(318,1107991623957405862),(321,1053962173263609884),(337,105563317854232),(338,115461003223142),(339,117110270664857),(349,11585127267881558818842),(365,1876012),(366,1751925545827958790),(367,11437247068867953811497),(370,14094726672420107149359),(371,1720444883153936415),(373,14295769241),(382,1765436344710070278),(385,100066832949305),(386,11584848045254686203930),(389,135254024609955),(391,1327250),(403,10469679132),(409,13221773458),(410,13355991186),(415,12953002080),(418,212),(421,1067472971340054592),(422,8744783632613942902932),(427,125352446599271),(428,1753287),(429,1153027619291472032),(431,17248559200),(433,85),(436,1769972933713297474),(437,262470491963644309505084358662),(439,128657491853384),(440,14462819345579271913478),(443,277332120402588647808542720046),(449,16107864176),(450,14698168466),(451,15771910290),(456,1053968221517553861),(459,120409073926299),(461,140753663467732),(463,15302434957),(465,17249067104),(466,118761551495316),(470,277327586008310771481005129734),(472,262470491963644302907209203716),(473,864791195288535097),(475,17248952416),(481,8053760044),(493,999920078253367443),(495,115461003173990),(499,999920078253867035),(500,102266862780456),(501,1031443625975152818),(507,1085497268340342886),(513,125352446664809),(514,14295523481),(515,118211795632230),(517,14832803936),(519,119311441764448),(521,119311307055200),(522,119311374155873),(523,119311239938145),(529,12349243446),(534,2292162378419719047778052985954329),(536,299615645461932303884944121881),(540,121510733455456),(541,14832853088),(548,140202699579488),(551,732891635790277062173288349721),(552,8154442781860312612961),(554,2150175607069896720337866078683142),(559,299615645498681665848298676249),(561,140202699612256),(562,141301808111712),(566,732894659248524227467725185041),(567,1157564758318645345),(569,1085496168426414285),(574,17181614176),(576,131956697145449),(577,14094360678),(578,1540287703718486089),(602,732891636823294734149783724068),(604,92366560895079),(608,1736788),(614,140753663336568),(617,58491021819676489522521343176452153376),(622,1720444883154165822),(624,196819561537543),(626,140753327792224),(633,15772459204),(635,16175161573),(648,11342651539),(660,13208413748961638686758),(679,864783497633407033),(681,1693419985244266537),(725,27038940065495941614445933551864455114072625561604),(727,14499438098204019703812),(728,1825580282690812405835944039596036),(735,36574175444402937182748704),(738,3547417),(739,15237402452140289875993),(743,594282856124491893223239942189),(745,1053963823135244342),(747,129661463554701342867070988),(752,3088713),(755,14295720083),(756,14295720093),(759,3449113),(766,3416349),(767,46527969795707083714542525142395985928),(770,3481969),(772,3252519),(776,3449129),(778,3547433),(779,3219755),(781,3416365),(783,3514697),(787,92367097831529),(788,2105416),(790,3800421132487614603289),(793,250093207523047756379608817689),(796,96716463925153882460987421),(803,3547457),(812,3449161),(816,945879886450996593096080687159),(819,1581239),(822,117108861214840),(826,100615582580764),(832,10872832072),(836,92369849565224),(838,96717644530285398955761693),(839,1053963823134998552),(840,3514721),(843,3416421),(846,125355198398564),(856,1212474),(857,84122572619816),(862,10872832120),(865,135254628802747),(868,3088753),(877,99135754595085519187116040),(890,105563048902714),(899,913630881525942582308560486425),(921,116006530498644),(939,8634067138275356352716),(959,14430126263),(971,1053967671761666148),(989,128657692491804),(990,116560447348790),(999,1523770),(1001,586854309194414905551309930596),(1008,1153038615077929004),(1011,15302393920),(1034,3763523139640452431888),(1038,3023145),(1042,279803768465896882977187799065),(1060,12349243512),(1066,299612925157333125248382861341),(1097,2023608),(1099,12986944727088997072925),(1100,12987016787980898795549),(1106,1974501),(1110,2109531549120834369277268628602888),(1112,3383607),(1114,31132238197548901095252000),(1115,14295646361),(1116,3383655),(1119,14295687321),(1120,14295171100),(1121,11342651540),(1122,14295572633),(1123,14295646365),(1125,116559575195732),(1126,135254628802738),(1127,3449209),(1128,26296534919090384597655577),(1130,38386973832962032150175769),(1132,139650326012030),(1134,96718234826097956214775833),(1136,96718529973994889230417949),(1139,3383679),(1140,1143983582705688617),(1143,14161477780),(1144,14295695507),(1151,1745043),(1158,1720444882952609847),(1160,1507491),(1162,1335444),(1163,299612925157333121948908331037),(1164,17181745357),(1168,141295700672576),(1171,1532088),(1173,12953264275),(1175,4464621008333893345312),(1177,990912329042010260),(1182,36573843258876829008003104),(1183,11437553315291949621270),(1190,102816283836479),(1191,12550865044),(1193,1080989266169692265),(1194,96718751334931471333040153),(1195,17114693825),(1196,111225861386506744732852297),(1200,1693439229918904348),(1207,170428060852231),(1213,3088665),(1214,36573843218329037118291988),(1215,732891937394538163725098360867),(1217,732891937394506636878170759173),(1220,693275741144415467583658205204),(1224,12987016787981905764384),(1226,693275741587213894793495289881),(1227,732894659248524229666949767173),(1228,12953469097),(1229,105565330546713),(1230,299612925157333124148669841437),(1231,17047519358),(1234,299615645498681674095508324377),(1236,11437373172956122243097),(1238,99136086640987943144554504),(1242,1053962173263708200),(1244,299612923976718983233360175136),(1245,1728660),(1246,12953395363),(1247,122060489269402),(1248,1720444883154198590),(1251,12953395348),(1253,84628017358724685071810568),(1255,128657491853432),(1264,995415926924337330),(1271,1080989263015518249),(1275,17046683733),(1277,99136086609449551411879961),(1278,12752216218),(1280,1720444884227678255),(1283,16510501027),(1284,13577871053491303743536),(1285,1867861),(1287,2292174757820739162940200003551238),(1288,139650326044798),(1292,742796666782169733297973993489),(1297,141295700803648),(1301,732891937874158013240905506821),(1303,120960776315028),(1304,176479737282616),(1310,105564391800980),(1311,12953510036),(1312,1261038684137005063),(1317,96717644530288698228932637),(1322,11437247068867953680409),(1325,1067438881110786076),(1337,756688860037980200),(1343,17181794533),(1345,1720444884228071486),(1349,1720444884026351671),(1351,17181663445),(1352,14228652096),(1354,1499284),(1359,125352446599209),(1360,16510574739),(1361,38387564200828335626313769),(1362,38386973832960382882734105),(1363,1466488),(1364,12349530260),(1367,38386973832960382815510553),(1374,255046175757382102974789427241),(1382,111225344864155832655675433),(1385,1067479020399444026),(1386,1026939476592181396),(1393,135254360367282),(1397,12987016787982039982112),(1405,15827770333838069653529),(1409,15302557796),(1413,132507057733752),(1414,130307497607288),(1424,14093884491596093153335),(1427,101167284764726),(1431,1867988),(1434,131955623403632),(1439,1144042962843959422),(1444,1466422),(1445,140753327841493),(1448,15302557816),(1449,9371972910221762240575),(1451,17181843691),(1454,6715371514091954159641),(1459,11437553315291949621286),(1461,819736504565243967),(1463,11437233557518174855187),(1465,7084410011900531949695),(1467,1499305),(1469,14228570166),(1470,125356540370998),(1473,12282175636),(1475,96717644530287048760156189),(1477,1499289),(1479,16510501051),(1487,8634067135525771837588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2642d88a2b01ad 0x63c115803508ae 0x243449f8b670576 0x3dc173851b0086) (w 0x3243b6874f0856 0x3b43a88957012a 0x1d5437580a5099e 0x1b1447382471162)) (q (w 0x1a4430f86d10c2a 0x1dac00d89610d9e 0x13f404e84d905b6 0x734193875f000e) (w 0x1d6405f87690176 0x8ac268821c806b 0x6c4b086cd0c0a 0x13ac16d81ab0ed6))) (q (q (w 0x1c2bf848714b6 0xc9c3af803501be 0x1d644ac8134812b 0x4c3a780490ec2) (w 0x13ac52d80950e96 0x6ac2bf80790eda 0x1b3c30f80070012 0x6c4b086cd0c0a)) (q (w 0x37c16d84870ed6 0x26193875f006a 0x1d4402182a50e9d 0x15f42cf876d0012) (w 0x143414183d3000e 0x1d7c01a80df0afe 0x812009c74b064e 0x10e25b851b03a2)))) (q (q (q (w 0x4c11584d1039d 0xb9c50084190086 0x143452d876d0506 0x15f42bf859f09d6) (w 0x1c3aa86eb0356 0x181436288e7119e 0x1dac00d89610d9a 0xd406f82db090e)) (q (w 0x243a883270ebe 0x260e68202800f 0x1e3b58007007d 0xaac46c401382b2) (w 0xac448882408037 0x53c003403584ca 0xfe05480c300be 0x10ec0a885bf1071))) (q (q (w 0x10ac0478b3f000e 0x267c2be891914fe 0x1e3c01e888d0536 0x117a021c88f0042) (w 0x1640038049829e 0x10e021874880f3 0xd8c432807903b5 0x2234268899f0ffa)) (q (w 0x843c78749007a 0x136c0f74079911e 0x2b344d6842f0a96 0x20e401b85bf0782) (w 0x1c4c181511132 0x21940ed80590456 0x1b4430a899f090e 0x181436786910c3e))))) (q (q (q (q (w 0x1e41af85750d9a 0xf444684d10536 0x10c010878f0e92 0x4ec11b4095911e) (w 0xc94279808f167e 0x1c19c8a110246 0x267c01b8995135a 0x1b3c30f86d10b8a)) (q (w 0xa6c03c835f0aea 0x1d2401e888d09a2 0x223c02180210f1e 0xf641c809507ba) (w 0x102c517401b8036 0xf4021c0c10826 0xb2c4ce89f710ca 0x76c02c8227000e))) (q (q (w 0xa5c4fb886511d2 0x843c7801b0ffa 0x1a00dc99f111e 0x4b44da402182d6) (w 0x1662af8786807b 0x29cc1438aa90605 0xcca03cc3130a9e 0x2561f9808f940e)) (q (w 0x1a04cc8c7000d 0x43fd409d8186 0x89c0a187f8814b 0xedc23e84c08177) (w 0x158444040bf86c6 0x102c20987568187 0x12c425f878681af 0x3b6171812a81bf)))) (q (q (q (w 0x139428684fd01ad 0x3ce1e9848281af 0x13a207bc43f000d 0x4bc00341018426) (w 0x48e0608848823f 0x218c20288ff0d79 0x70434641278786 0x66c2a8412f844e)) (q (w 0xb142f487da826b 0x173a045c85d0116 0x17a458141378876 0x5062a988308277) (w 0x28e0518641119e 0x191c346813b000d 0x1f6c14881410da2 0x22a051c2270146))) (q (q (w 0x22e165800706c6 0x15f409681370af5 0x21e05f80870746 0x9a40438b5301a9) (w 0x22c05180bf10fe 0x1f6c16880d4810f 0x28c05f887f010e 0x244434e40878116)) (q (w 0x271c0608b028117 0x4de224801a8147 0x4ee28b851d141d 0x11ca0a0c2d104dd) (w 0x271c3c6414386fe 0x5661af857c8293 0x93413e809104fd 0x101c1ac4091853a)))))) (q (q (q (q (q (w 0x5d61d1801a82d7 0x6a015c44b0055 0xb5407e417988c6 0x5fe27e84e881fb) (w 0x254a03cc29700f1 0x13e41fb41998006 0x1c612780708337 0x1520acc43b02b1)) (q (w 0xc09c405584b6 0xee1ea803a8273 0x2e1a09fc559027d 0x131c13c41bd851a) (w 0x70e26789ac8383 0x90a07ec2c701f9 0x15a400d41c58516 0x73e2b3801a8393))) (q (q (w 0x6a0eac1fd0035 0x166c00d41db8b3e 0x7be180801a83bf 0x6a032c0650035) (w 0xbdc00d41fd8a5a 0x83e2c7801a840b 0x6a10ac2f50035 0xc2400d421b88ce)) (q (w 0x886183801a843b 0x6a114c2f90035 0x85c00d423785f6 0x90e2cb801a842f) (w 0x6a122c5930035 0x164400d42558b2a 0x6e2cc801a84b7 0x8a013c583004d)))) (q (q (q (w 0x160c23740238b06 0x42e085800684df 0x1a05ec0bd000d 0x113400340b98172) (w 0x5b60b6800684f3 0x442003c163000d 0x45c02b4111822e 0x31608b80c480af)) (q (w 0x95208bc11708a1 0x702056c25b015a 0x63428a81b9103a 0x312039c07300da) (w 0x249c3e640c584a6 0x7060f7801a82c7 0xaf212ac3d10225 0x7060f781c10412))) (q (q (w 0x29a104c4391265 0xe6c59740a780ca 0x1694266427b8b4a 0x3ac2d2857a84fb) (w 0x2a3c13d827d0a72 0x1c9a075c5a504f6 0x1caa13dc2910526 0x157213fc27b16ba)) (q (w 0xa643fa42818392 0xa343a342838e82 0xa264cd872f0e56 0x1d611b822900e9) (w 0x4de09b81cf03d9 0x21e3e180870fe9 0x1f6a004c2470011 0x23c418741ed8abe))))) (q (q (q (q (w 0x19842ba42a19222 0x190445888e7119e 0xa9616c80010c7a 0xb640008b7716f9) (w 0x2a5404e8b6a855f 0x2c2159c0e1013a 0xfe00080c1007e 0x7b616b81ed0001)) (q (w 0xb2c02c8a9f1371 0x53c54a824102aa 0x40f68b8b0162 0x2df415982cf01c2) (w 0x7b600082d9055e 0x5540878397020d 0xabe12789fd057a 0xfa133c26701c1))) (q (q (w 0x20c36888350b8a 0x53c2bf8575125e 0x101402a80b1087a 0x7b40708267122a) (w 0x18e202ac001153e 0x454f80551462 0x8b4108405583da 0xb2c1188317017e)) (q (w 0x1374203886884cf 0xd5c240855f017e 0x190447388cf0aea 0x38400082670c7a) (w 0x10f401442b3849e 0xacc12780830afe 0xa607081ed00aa 0x15ec5478103020d)))) (q (q (q (w 0x2ddc02c42b98056 0x18c02b806716e6 0x1b44323831d043e 0x53c2ba80850112) (w 0x40c058830f020e 0x102c13b88b70076 0xa424082b904de 0xacc038802b055e)) (q (w 0x4189824f00aa 0x1eba014c1ed01c2 0x25541f487d70256 0x1b1436888b10c8e) (w 0x104c20785750162 0x12041be83d301c6 0xee070840b0002 0x41a02ac10304ed))) (q (q (w 0x38401d80550056 0x9bc42a87e08077 0x38418984810076 0x2431e403b8002) (w 0x292c16387c301ba 0x1f6c150829f00b6 0x2fc041855f0f0e 0x2600080e10076)) (q (w 0x26fc0cd838d020d 0x3ec0e684df06ee 0x204c15a82e508a6 0x12042c4858b056e) (w 0x157c3e7840306ae 0x270416580e10aea 0x18f447382470002 0x241338641119e))))))) (q (q (q (q (q (q (w 0x2fc24085748077 0x99c32088cf0076 0x20d2004c0010012 0x292c16380bf01aa) (w 0x24bc3ef403b8fa2 0x104c058814f12aa 0x405f840b07e2 0x15e0d6816e80ab)) (q (w 0x743eb841115a9 0x15c1518b830f5e 0xfc4dd80551496 0x1b4432385c50076) (w 0xa40048a9f0aea 0x7b407080010626 0xa604e834c8013 0xf4c2be827104dd))) (q (q (w 0x38413c83130052 0xee07082790afe 0xfc41cf8465023d 0x9e423e89bb07ea) (w 0x24070803b013a 0x41468b7c8013 0xa6415180c100a6 0x403c80e10626)) (q (w 0x4040c040098012 0x24a01dc1d5042e 0xfe01b81c30bc2 0x66444084c5106d) (w 0x94418740558902 0x19412d405784a6 0x2bc4bd857480b3 0x14404e8b0280b7)))) (q (q (q (w 0x19e2df883080c7 0xc4c0d682810561 0xb0c10780da80e3 0x1e5c547808502aa) (w 0x6840388787005a 0xac12082511222 0x20e02880c10012 0x91c182821b07cd)) (q (w 0x2e1c0e2863d10d2 0x5d404187db058e 0x1f0c3cb8a8f087a 0x1c43c38b77005a) (w 0x94448881a1029e 0xac12087410506 0x2444083130182 0x146597805100c6))) (q (q (w 0x16202fc05f1061 0x27bc06f845303be 0x2448b84770392 0xa5c1898087035a) (w 0x55c47086450d22 0x166031842b00a2 0x77c27c81fd0269 0x19c43f40718896)) (q (w 0x18c0ab842b00e2 0x10f422587970012 0x1e1c15387c3051a 0x584140406780b2) (w 0x26a4571886880e3 0x15c18c863d1162 0x6c12a855c8107 0x1f6c15e894d09ce))))) (q (q (q (q (w 0x15c04182cf05a2 0x1ac024401b8012 0x77c5ab406b90fe 0x1f0c00d81d500d6) (w 0x10f4225879700e2 0x1d0414180570012 0x55c02c878700ce 0x14403182cb0626)) (q (w 0x16615387c28037 0xa0a00dc01b0815 0xc4c146807900b2 0xd5c053848080b3) (w 0x233c0a08575031a 0x6f431e86411162 0x22fc3e1894f0fb6 0x23bc1f8841306b2))) (q (q (w 0x1640048063055a 0x16600d80450182 0x1643c38b83010d 0x16602883130182) (w 0x21fc033c1df0af9 0x122004c0090036 0x1643a080090806 0x26597805100c6)) (q (w 0x220200dc9911061 0xf040da40098012 0x1660f0811680a3 0x242035c8f10115) (w 0x20c2038c2050392 0x27bc3c3408393f6 0x8d40c785aa810b 0xc40c3408788da)))) (q (q (q (w 0x2262f3869c8063 0x90c12281cf0225 0x20e40a80828123 0x29e219806b10b9) (w 0x1f4a02fc15100bd 0xec40f0855b09b2 0x2a4055857f04ca 0x8ac057897f00be)) (q (w 0x1f0c3c3815113de 0xaac14e82a90e82 0x10bc42e80a7050e 0x1c4c2158433086a) (w 0x243fa88811026 0x1b4430a85c510fe 0xaac495808a814f 0x6a045c0090fea))) (q (q (w 0x29c045874102a2 0x6e43f86cf0d22 0xa1c15480850ae9 0x1ac44080090fea) (w 0x6e00d80c310ba 0x6a042c9ef0401 0x6e00487f501d6 0x312042c0851101)) (q (w 0x28c4e3825f00d6 0x1ae00487f50552 0x64c065818b0375 0x2a408c897d044a) (w 0xa440578177122a 0xc607480308147 0x3c404380d10105 0xb7c02f80ab0062)))))) (q (q (q (q (q (w 0x1b14458800514aa 0x2bc367861f0c2a 0x1b442e2829102a2 0x22c3a08787010a) (w 0x21fc00d806b0c4e 0xc638988131102 0x28c01880890fb5 0x171430a856110ba)) (q (w 0x199c3e180850da2 0x243fa88130e26 0x1e1c045874102a2 0x6c43f806b0c4e) (w 0x1fd400d81471102 0x2cba00dc0630012 0x243fa801b0356 0x6e08981c08013))) (q (q (w 0x22018c1ef0235 0x2e0c3d8405f8abe 0xdc2ff844e80c7 0x20e0ba847c80d7) (w 0x22fc3b84085965e 0x22615681fe810f 0x10a2045c1270e8d 0xf4c10483db0222)) (q (w 0x138c06740a38872 0x1572053c57b025a 0x3e405b40ab83aa 0x28bc1fa839f023e) (w 0x245a058c0c11376 0x77c44540b78996 0x2740588a3c8187 0x90451e40b184f2)))) (q (q (q (w 0x3560e481d6818b 0x36e004855f0115 0x155c360807f00e5 0x20dc014835902be) (w 0x1f2402280090312 0x9e42bf87470cea 0x36c3f38085165e 0x9e458583828053)) (q (w 0x30c2be857b01ee 0x1ce06a81ea808b 0x1cc05e8b830605 0x157c3f380450052) (w 0x3f40ec40298012 0x172c2e4861705ba 0x137c026817b0072 0x7d40dc8545040e))) (q (q (w 0x18443028a1903e2 0x190c00c82470c36 0x22b431e863f0c82 0x624113831f025e) (w 0x13bc26382cb02ae 0x15ec02c857c8033 0x2e0c1d94039825a 0x640398b2f0182)) (q (w 0x36c01480850012 0x133444540198fce 0x1360618b2f008b 0x1e405b40198032) (w 0x1f9c06d80290032 0x26ea00cc0850012 0x312014c55d07c6 0x15fc0ad83d307be))))) (q (q (q (q (w 0x39401a81c90052 0xa61b184c100ae 0x4ec16981d30415 0xec422d84550322) (w 0x22640b4847708f6 0x1a4409080af112e 0x190c32285fd0bde 0xb1c46e863f0c82)) (q (w 0x49426c80310f9e 0x8cc14a815d0856 0x56a018c71d103e 0xa4018857f119a) (w 0xd40e480b1010a 0xd8c260805701ca 0x21ba014c0190ff6 0xd401487330efe))) (q (q (w 0xd8c260805701ca 0x6c4fe40298032 0x62402888368037 0x13bc2638233052a) (w 0x21400480290ff6 0x30c02240198032 0x157c1b184c10032 0x2a3c1a540198012)) (q (w 0x643c640298af6 0x1054071401980be 0x86c0d889be8063 0x2140128031039e) (w 0xb409280ab0063 0x99412081a104be 0x41c134802b00ae 0x97c1328241005a)))) (q (q (q (w 0x49c1a2802b00ae 0xd6004855f0032 0x2c05585d30061 0x99412081a1005a) (w 0x2dec015805704be 0x6401a808916ee 0x15c04c84c08017 0x48c260402d86c6)) (q (w 0xc600c82ad1416 0x30c1b184cd0981 0xa2c21640358006 0xd40408747106e) (w 0x640d680090062 0xb400582cb010a 0xa6406a82888017 0x1f9c02f800a8033))) (q (q (w 0x23c41c380ce8017 0x9e42be40318072 0x2cbc175800a808b 0x15f407b8b0a80b3) (w 0x2e41c340738af6 0x1fc084826080ff 0x1cc06782a9137a 0x1d2039c12d0af6)) (q (w 0x92c1ad8329011a 0xc400581db0552 0x1e3415489bd00e6 0x76c096857b010a) (w 0x9f459740318016 0x9ca044c00b00e7 0x91445881cf0142 0x2af425a82cf0c1e)))))))) (q (q (q (q (q (q (q (w 0x1f241478189032e 0x224053888b0456 0x16400487470062 0x16600581db00e2) (w 0x224a044c16d00e9 0x23618981af012e 0x166004855f00b1 0x22619480890659)) (q (w 0x1a403a80070655 0x1e15480890492 0xc6004855f0061 0x132034c0eb1115) (w 0x1302026c0090abe 0x2c0ed8a0b008a 0x14e401c808480eb 0x1d400581db009a))) (q (q (w 0x9440d4809e8073 0x8dc11480b5080e 0x1c4067824504b6 0x15ec09680a70afa) (w 0x1640ea800b010a 0x13429c8031035a 0xc600581db0072 0x1d1c41b828f00a1)) (q (w 0x6fc3dd857c8073 0x14620f80ac809b 0x16606380e709a5 0x1e341548aa704bd) (w 0x226495868880eb 0x2c004855f00e9 0xa3c3198836813f 0x22c02687c903ba)))) (q (q (q (w 0x15ec042800902e6 0x2c0ed803100e2 0x218a005c05f013e 0xdc2018c88b04fa) (w 0x137c07f404d86d2 0x403987fa80e3 0x522039c88b0016 0x17c039408581b2)) (q (w 0x80c0388a8a80e7 0x7dc4e3407185c6 0x21c393409f937a 0xb2403840878f02) (w 0xaa4488808480e3 0x4543fd40858f1a 0x286597800b0002 0x4c4a780710f9d))) (q (q (w 0x207c01c82ab0182 0x239c1238b2f0e3a 0x12241a0833b0d6a 0x8ac2a586b70d2e) (w 0x2840c484ef0782 0x20dc039853900aa 0x2c00087fb0012 0x2433387c88013)) (q (w 0x6ac00580010ff6 0x2cbc00580010ff6 0x26f447886808003 0x17c00040098552) (w 0x3b40d387f08003 0x6745b740139162 0xbf410c85af0c12 0x39404f88ca8073))))) (q (q (q (q (w 0x1ec400987cc80ab 0x174019803880e3 0x2fc41a4033828a 0xa6c148872a8073) (w 0xa74488866c80bb 0x17c0524073947e 0x15f204fc00b0356 0x41af81bf04d6)) (q (w 0x2c04f80e10ff6 0x7cc39e409f80be 0x23045a840a1835e 0xc2c0fc40a780be) (w 0xa3c0a940ab849e 0x2c05281150116 0x7cc05587cf0002 0x162055c05f07a2))) (q (q (w 0x262407889fb069e 0x2ac2f586570d16 0xf440f98837006e 0x45414780a702a2) (w 0x282c01887c90116 0x27c02f80a50002 0x43c4e740a78016 0xac055c155072e)) (q (w 0xb3c12789fd057a 0x21bc55788d50f9e 0x454147809f014e 0x1f24045800b014a) (w 0xaf204fc05f0002 0xac19089fd0156 0x1f3c493824f02e6 0xa3c04f80311546)))) (q (q (q (w 0x404581150f92 0x2c02f80a51416 0x602f8a0b10c6 0x17c00580730149) (w 0x17c50588630002 0xf4c550808e8003 0xae04e82628017 0xc6032816b00d9)) (q (w 0xc202fc4f70001 0x1234000403183aa 0x22e007809480e7 0x1b412982510669) (w 0xc60ea80650062 0x4249803b0721 0x1b6281800080cb 0x2047c48f0001))) (q (q (w 0x124400040958a1a 0x29e27e8000813f 0x2055c0c90001 0x229400040ad95a6) (w 0x2c65868000815f 0x205ac3910001 0x29fc00040b785b6 0x1be03780008173)) (q (w 0x203dc07b0001 0xfac00040bd82ca 0x3160fd80008187 0x2064c17f0001) (w 0x50c00040cf81ae 0xccc1f689148003 0x23c03d88ff0afe 0x23c4199407b80f6)))))) (q (q (q (q (q (w 0x15f206ac2a9137a 0x10f405780d504de 0x27c03980a7016a 0x366504808e81af) (w 0xf440078a070019 0x36057886d03e6 0x1042eb804b0305 0x68c4e08a830196)) (q (w 0x2e3c3e882e3127e 0x20b44cb81f307a2 0x1a22020c7010ef6 0x7cc1e8800f140e) (w 0xce406c400f8f06 0xfe1e0803f0456 0x18140068041001e 0x1b3445888e70c2a))) (q (q (w 0x15d436286d10d9e 0x2bc086827b003a 0x24c364803e801b 0x343b887b70f8e) (w 0x35c057810d00f6 0xa8c00e80a0801b 0x2d2006c00d0e56 0x102c0c280610156)) (q (w 0xfe314857c801f 0x10602b80490131 0x3bc0bb802f0065 0x2a404e824105d2) (w 0x4c37a80d10b8e 0x171402087f10df6 0x15d436286d11162 0x27c06a803f099e)))) (q (q (q (w 0x2fc20581ad0006 0x234401540038526 0x1fe43ef80bb00ae 0x1b12009c21110da) (w 0x4c020857500e2 0xc08682b1124e 0x1ec0078105017e 0xe00681ab0512)) (q (w 0x1ec4007c4cf0081 0x1ec00187b70f8e 0x340d58105017e 0x3655384068007) (w 0x2744e581510029 0x1f3c12782650152 0x344378459154a 0xdc14780eb1116))) (q (q (w 0x1f240528115106e 0x2940d580030e8e 0x76c03740038006 0x29c00580b4801b) (w 0x2e0ea8073013e 0x15c20340038006 0x1ecc00e880b0027 0x1f9200ac003103e)) (q (w 0x6ac40d87ff001e 0x207c03d8015017e 0xe00580030e62 0x29c12680f3038d) (w 0x2e0f48073012a 0x10e400840038006 0xbac001400f82f2 0x66c10982588023))))) (q (q (q (q (w 0x42bf843d020e 0x600188c500da 0x5604a80a7020d 0x41378a8f0af6) (w 0x600180430022 0x10441e880c10115 0xae00081d50006 0xe12017c0a70075)) (q (w 0xce1e98aa1140e 0x3045cf809500c9 0xbc0ea8033016a 0x2672019c003118a) (w 0x8f418182cb0136 0x434017803304f2 0xac462803106b2 0x4008807b0006))) (q (q (w 0x59c05180208023 0x33c00781790d86 0x754008841302ea 0x600580030002) (w 0xd64019802f0249 0x231411d80a50026 0x600580010006 0xd12001c9110111)) (q (w 0x2e43dd40018002 0x3e04a82228017 0xd7c0ac80b10af5 0x2e005857c8023) (w 0x4e127810b04d9 0x242010cb210001 0x85415e82bf027a 0x9d42a4402b849e)))) (q (q (q (w 0x1b342e286051482 0x5442ba86c50da2 0xbe00084b70a36 0x3240f3807f04c9) (w 0x15fc3dd81e5004e 0x1f3c12780130162 0x222c042800b029a 0x142005c00101d6)) (q (w 0x6da009c0010712 0x13c4276822f009a 0x78c1e089590a92 0x1dec013c0010a36) (w 0x428d84b9034a 0x13c0988aea8063 0x13b411781b706d6 0x7c2a480b309e2))) (q (q (w 0x146c0f183c112b2 0x2d4047401f8002 0x2a3c05c803c8067 0xf605f82108077) (w 0x30a01fc0bf10d9 0xccc06083a504a2 0xc288809f068a 0x97403940418556)) (q (w 0x13607582108097 0x14075804b1669 0x12e000804d0626 0x1a2027c0eb0f8d) (w 0x4fa025c04f0096 0x20b44cc8009082e 0x13e00080250ef6 0x18144b78239004d))))))) (q (q (q (q (q (q (w 0x1b3445888b911ce 0x6bc14985750d8a 0x425b851b0ab2 0x239c3028030804f) (w 0x9fc2ba86c50d9a 0x9c4cc86ef0eee 0x12dc00e804f016e 0x76000804b002e)) (q (w 0x2e44da814b0159 0xd7c00781590af6 0x15d436288e70042 0x5c00e81050526) (w 0x3e000804b096e 0x5e3b88b491331 0x15ec1af801f016d 0x187c3488605017a))) (q (q (w 0x1b1436786cd11ce 0x1ecc39580170126 0x146c25b800f0f6e 0x1d4007c0010096) (w 0x8ac3838acc802f 0xa3c412886300f6 0x65c28d87470016 0x5c00888370002)) (q (w 0x3c3e4800f0096 0xc2b080548017 0x2c9a001c00b0556 0xc0d2800f9256) (w 0x2c155804b0a36 0xe005823b0002 0x263bd80090395 0x158402280070f01)))) (q (q (q (w 0x76c2be842b0252 0x23402680090006 0x76c07580f4800f 0x93c10a89e08013) (w 0x152c1e087d106de 0x2e4096822b09d6 0x76c006857b0afa 0x142ba86cd0c0a)) (q (w 0x1c02e84bf0012 0x1e19f80010006 0x15f405c85d30f79 0x1e001800703b6) (w 0x1405640098082 0x24ac48883850056 0xc0ed800d0af6 0x400480070556))) (q (q (w 0x2600382ab001e 0x1c004811d0689 0x2c42ac8012800f 0x3ac2bd857d1332) (w 0x26003800303b6 0x21bc05881cf0025 0x18b4075857b0afa 0xc0ed8747106e)) (q (w 0x400380090f1a 0xc00387c88007 0xc003823a8007 0x12fc48b40038cce) (w 0xc04e8170800f 0x2e02b80988013 0xc052807b01a5 0xc2c0308022801b))))) (q (q (q (q (w 0x1bd400a824107a6 0x1ec4038802104ee 0xa8c3f4801f0816 0x1b3430287e5096e) (w 0x1a4430f86c511ce 0x2bc3fc80a50d9e 0x3e0018001001a 0x83412081b30fe1)) (q (w 0x3c14f805302c2 0x2bc3fc87e90d8a 0x15d40008003014a 0x29405787f9096e) (w 0x266a007c0010006 0xc151800f16ee 0x3e00180a501a6 0x1ae446780930fd1))) (q (q (w 0x12dc28d8277017a 0x34c0008003014a 0x153c3ba80bb005e 0xa8c05287f9001e) (w 0xc006802d015e 0x2ec25f893c801f 0xc00082990422 0x4425b89a48023)) (q (w 0x34007814f0596 0x29415180af005a 0xa2006c0030002 0x34c00680031446) (w 0x902007c0030ff6 0x46029816104ae 0xf44503824102e1 0x1ec457d87f1039e)))) (q (q (q (w 0x1fa425b85750d9e 0x4e00080030ff6 0x4e00981c90021 0x1ec4158800502c5) (w 0x400187750ff6 0x7440be83b0802b 0x5e00088cf0d8a 0x5c3e681ef0035)) (q (w 0x1f943f88897019a 0x1b442e285390df6 0x16c36786911132 0x1fec25b857502a2) (w 0xc000824d0392 0xdc02c80f0802f 0xf4401287e91312 0x1ec00a81c9002e))) (q (q (w 0x240a880130eea 0x1a4436885c5001a 0x3c25b85750d9e 0x4001872f0ff6) (w 0x2600187fb01a6 0xc00689210189 0x4454840098012 0x1cbc4cd800d0392)) (q (w 0xc00487fb0a9e 0x1e00380008013 0xca007c4310001 0x17c0ef806d1696) (w 0x1ec003800f0422 0x1e0058009001a 0x1d1402f868f00cd 0x1cd425e899d045a)))))) (q (q (q (q (w 0x2c03d82cb001a 0x1e00080070012 0x185418a82cf00d5 0x402b86470b8a) (w 0x425b8048801f 0x405f81388023 0x88410e80768027 0x6340ca8285075a)) (q (w 0x14a41c78133018e 0xd9c24283ff09c2 0x197c33f86a10db6 0xd4400981c9001e) (w 0xe409b8037007e 0xf425f8227004a 0x15c003800d0022 0x2c03d82cb029e))) (q (q (w 0x412007c0010012 0x1e1a2800f000e 0x1c00680190011 0x1f414440078006) (w 0xc0038009052a 0x1ccc0e7855c801f 0x8fc3228afb10de 0x340d68081006a)) (q (w 0xb2c007805707ba 0x20dc00480b70016 0x15ea008c001000e 0x4e00681df00da) (w 0x1814227819f13f5 0x190432186110cb2 0x89c009888b047e 0xb2c41b80110f1a)))) (q (q (q (w 0x1c004800f0016 0x1d1a004c001016e 0x1e1a28009000e 0xd14003800d0105) (w 0x11a004c0e5000f 0xc04b87750a22 0x1a006c009000e 0x1437a400f9186)) (q (w 0x400180070182 0x1c060800d00c6 0xa9411840058006 0x1e401d81df05b2) (w 0xf74108800f010e 0x1403d800b0182 0x2600480070002 0x2425f8297122d))) (q (q (w 0x403d800b000a 0xb2c25b899c8013 0x1ec002822d0016 0x108a004c0010012) (w 0x3040048287051a 0x1aca002c007000a 0x2600380050182 0x2a543e488b50d61)) (w 0x143fd81570012 0x4060800b00f6 0x1c02180070006 0x68a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h64 h66 h82 h90 h94 h100 h113 h116 h124 h125 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4080 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3469⟩,⟨⟨(R u7 Z341 7),(R Z4155 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1391,Z2483,Z3735⟩,⟨Z609,Z1592,(R u126 Z2788 126),(R Z3915 u100 100)⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 Z1895 101),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4098 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1186,(R u101 Z2307 101),Z3545⟩,⟨(R u65 Z424 65),(R u90 Z1423 90),(R (R Z2618 u49 49) u59 59),Z3792⟩,⟨Z675,Z1639,Z2817,Z3937⟩,⟨Z945,(R u101 Z1939 101),Z3299,Z4009⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,Z1219,Z2366,Z3616⟩,⟨(R u90 Z482 90),(R (R Z1497 u94 94) u125 125),Z2657,Z3832⟩,⟨(R u71 Z751 71),Z1728,Z2871,Z3954⟩,⟨Z996,Z2028,Z3334,Z4043⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4136,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2409,Z3661⟩,⟨Z541,Z1565,(R (R Z2722 u49 49) u61 61),Z3884⟩,⟨Z779,(R Z1839 u44 44),(R u58 (R u57 Z2949 57) 58),Z3972⟩,⟨Z1058,Z2148,Z3395,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),Z2220,Z3501⟩,⟨⟨Z360,Z4161,Z360,Z360⟩,Z1399,(R Z2564 u49 49),Z3756⟩,⟨Z632,Z1598,(R u126 Z2793 126),Z3920⟩,⟨Z877,(R u101 Z1901 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3994⟩⟩,⟨⟨⟨Z141,(R Z4104 u100 100),Z141,Z141⟩,Z1194,(R Z2325 u125 125),Z3575⟩,⟨Z440,(R u90 Z1431 90),(R (R Z2643 u113 113) u116 116),Z3806⟩,⟨(R Z701 u94 94),(R Z1654 u94 94),Z2830,Z3941⟩,⟨Z964,(R u37 (R u7 Z1971 7) 37),(R Z3315 u124 124),Z4013⟩⟩,⟨⟨⟨Z261,Z4121,Z261,Z261⟩,Z1225,(R u126 Z2371 126),Z3620⟩,⟨Z494,Z1508,Z2661,Z3860⟩,⟨Z764,Z1755,(R Z2884 u64 64),Z3959⟩,⟨(R (R Z1020 u82 82) u116 116),Z2034,Z3351,(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4141,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1341,Z2430,Z3674⟩,⟨Z548,Z1571,(R (R Z2748 u113 113) u125 125),Z3896⟩,⟨Z796,(R Z1844 u44 44),(R u121 Z3038 121),Z3976⟩,⟨(R Z1072 u69 69),Z2156,Z3427,(R Z4067 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),Z2253,Z3510⟩,⟨(R u71 Z368 71),Z1403,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3762⟩,⟨(R Z646 u69 69),Z1605,(R u126 Z2799 126),Z3926⟩,⟨Z921,(R u37 Z1907 37),(R Z3258 u125 125),Z4000⟩⟩,⟨⟨⟨Z158,(R Z4108 u100 100),Z158,Z158⟩,Z1199,Z2340,Z3589⟩,⟨Z453,(R Z1445 u124 124),Z2649,Z3824⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2843,Z3946⟩,⟨Z977,(R u101 (R u71 Z1997 71) 101),Z3321,Z4035⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4125,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 (R u90 Z1270 90) 121),Z2377,Z3644⟩,⟨Z503,Z1554,Z2665,Z3864⟩,⟨Z771,Z1773,(R Z2906 u116 116),Z3964⟩,⟨Z1032,(R u121 Z2093 121),Z3373,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4146,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1364 u25 25) u59 59),Z2444,Z3696⟩,⟨(R Z571 u44 44),Z1581,Z2769,Z3900⟩,⟨Z801,(R u37 Z1879 37),(R Z3050 u124 124),Z3982⟩,⟨Z1098,(R Z2166 u122 122),Z3436,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2276,Z3524⟩,⟨(R u1 Z398 1),Z1413,Z2604,Z3784⟩,⟨Z659,(R Z1629 u64 64),Z2808,Z3930⟩,⟨Z932,Z1931,(R Z3263 u125 125),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4113 u100 100),Z163,Z163⟩,Z1205,Z2356,Z3610⟩,⟨(R u90 Z472 90),(R (R Z1472 u25 25) u61 61),Z2653,Z3828⟩,⟨(R u71 Z745 71),Z1712,Z2859,Z3950⟩,⟨Z991,Z2022,Z3328,Z4039⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4131,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u121 Z1277 121),Z2388,Z3654⟩,⟨Z519,Z1560,Z2700,Z3880⟩,⟨Z775,(R Z1813 u100 100),(R u121 Z2938 121),(R Z3968 u100 100)⟩,⟨(R Z1049 u5 5),(R u121 Z2106 121),Z3386,Z4058⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4150 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1374,(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨Z591,Z1588,(R u126 Z2781 126),Z3908⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3986⟩,⟨(R (R Z1123 u82 82) u94 94),Z2170,Z3445,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1139 7),Z2217,Z3475⟩,⟨⟨(R u7 Z342 7),Z4157,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1392,Z2484,Z3742⟩,⟨(R Z621 u5 5),Z1594,(R u126 Z2790 126),(R Z3916 u100 100)⟩,⟨Z865,(R u101 Z1896 101),Z3211,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4101,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1187,(R u101 Z2311 101),Z3550⟩,⟨(R u65 Z427 65),Z1425,(R Z2619 u59 59),Z3793⟩,⟨Z678,Z1650,Z2821,Z3938⟩,⟨Z947,(R u101 Z1941 101),(R u126 Z3304 126),Z4010⟩⟩,⟨⟨⟨Z258,Z4118,Z258,Z258⟩,Z1220,(R u126 Z2367 126),Z3617⟩,⟨(R u90 Z485 90),(R (R Z1498 u94 94) u125 125),Z2658,Z3854⟩,⟨Z758,Z1730,(R Z2880 u64 64),Z3955⟩,⟨Z1001,Z2029,Z3335,Z4044⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4137 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2411,Z3663⟩,⟨Z545,Z1566,(R u101 Z2729 101),Z3885⟩,⟨Z787,(R Z1840 u44 44),(R u58 (R u57 Z2954 57) 58),Z3973⟩,⟨Z1060,Z2150,Z3397,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1151,Z2221,Z3505⟩,⟨⟨(R u71 Z362 71),(R Z4162 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1400,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3758⟩,⟨Z635,Z1600,(R u126 Z2794 126),Z3921⟩,⟨(R Z889 u26 26),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨Z152,(R Z4105 u100 100),Z152,Z152⟩,Z1195,Z2329,Z3577⟩,⟨Z441,(R u90 Z1432 90),(R (R Z2644 u113 113) u116 116),Z3811⟩,⟨(R Z702 u94 94),(R Z1655 u94 94),Z2833,Z3943⟩,⟨Z966,(R u37 (R u7 Z1973 7) 37),Z3317,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z263,Z4122,Z263,Z263⟩,Z1226,(R u126 Z2372 126),Z3633⟩,⟨Z496,Z1514,Z2662,Z3861⟩,⟨Z768,(R (R Z1760 u66 66) u100 100),(R Z2885 u64 64),Z3960⟩,⟨(R (R Z1022 u82 82) u116 116),Z2035,Z3352,Z4049⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4142,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1349,Z2432,Z3689⟩,⟨Z551,Z1572,Z2753,Z3897⟩,⟨Z797,(R u37 Z1873 37),(R u121 Z3039 121),(R Z3977 u124 124)⟩,⟨Z1076,Z2158,Z3432,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1167 71),Z2262,Z3512⟩,⟨(R u71 Z369 71),Z1404,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3763⟩,⟨(R Z647 u69 69),Z1606,Z2802,Z3927⟩,⟨Z922,(R u37 Z1910 37),(R Z3259 u125 125),Z4001⟩⟩,⟨⟨⟨Z159,(R Z4109 u100 100),Z159,Z159⟩,Z1200,Z2342,Z3591⟩,⟨Z455,Z1447,Z2650,Z3825⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2855,Z3947⟩,⟨Z980,(R u101 (R u71 Z1999 71) 101),Z3322,Z4036⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4126 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u90 Z1271 90) 121),Z2382,Z3645⟩,⟨Z509,Z1555,Z2666,Z3866⟩,⟨Z772,Z1787,(R Z2907 u116 116),Z3965⟩,⟨Z1034,(R u121 Z2096 121),Z3382,Z4055⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4147,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1365 u25 25) u59 59),Z2450,Z3707⟩,⟨(R Z572 u44 44),Z1582,(R Z2775 u62 62),Z3902⟩,⟨Z803,(R u37 Z1880 37),(R u58 Z3067 58),Z3983⟩,⟨Z1100,(R Z2167 u122 122),Z3437,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3528⟩,⟨(R u65 Z418 65),Z1414,Z2613,Z3787⟩,⟨Z664,(R Z1630 u64 64),Z2811,Z3932⟩,⟨Z935,(R u101 Z1936 101),(R u126 Z3292 126),Z4006⟩⟩,⟨⟨⟨Z164,Z4114,Z164,Z164⟩,Z1206,(R u126 Z2358 126),Z3613⟩,⟨(R u90 Z476 90),(R (R Z1473 u25 25) u61 61),Z2654,Z3829⟩,⟨(R u71 Z746 71),Z1724,Z2862,Z3951⟩,⟨Z992,Z2023,Z3329,Z4040⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4133,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u121 Z1279 121),Z2389,Z3656⟩,⟨Z529,Z1562,(R u37 Z2703 37),Z3881⟩,⟨Z776,(R Z1814 u100 100),(R u121 Z2944 121),Z3969⟩,⟨Z1051,(R u121 Z2109 121),Z3388,Z4059⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4152,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1388,(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨Z599,Z1589,Z2783,Z3909⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),(R Z3987 u100 100)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3446,(R Z4076 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1141 7),Z2218,Z3477⟩,⟨⟨(R u7 Z343 7),Z4158,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1393,Z2485,Z3743⟩,⟨Z628,Z1595,Z2791,Z3918⟩,⟨Z868,(R u101 Z1898 101),Z3231,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1189,(R u101 Z2317 101),Z3572⟩,⟨(R u65 Z430 65),Z1426,(R (R Z2641 u113 113) u116 116),Z3803⟩,⟨Z679,Z1651,Z2824,Z3939⟩,⟨Z952,Z1958,(R u126 Z3305 126),Z4011⟩⟩,⟨⟨⟨Z259,Z4119,Z259,Z259⟩,Z1221,Z2368,Z3618⟩,⟨(R Z488 u66 66),Z1502,Z2659,Z3858⟩,⟨Z759,Z1733,(R Z2881 u64 64),Z3956⟩,⟨(R (R Z1018 u82 82) u116 116),Z2030,Z3339,Z4045⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4139,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2414,Z3665⟩,⟨Z546,Z1568,(R u101 Z2736 101),Z3886⟩,⟨Z790,(R Z1842 u44 44),(R u121 Z3036 121),Z3974⟩,⟨Z1064,Z2152,Z3413,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4088,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1161 71),Z2222,Z3506⟩,⟨⟨(R u71 Z365 71),Z4164,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1401,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3760⟩,⟨Z641,Z1603,(R u126 Z2796 126),Z3922⟩,⟨Z917,Z1905,(R (R Z3236 u59 59) u64 64),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z155,(R Z4106 u100 100),Z155,Z155⟩,Z1197,Z2330,Z3578⟩,⟨Z444,(R u90 Z1434 90),(R Z2646 u113 113),Z3820⟩,⟨(R Z703 u94 94),(R Z1658 u94 94),Z2834,Z3944⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),Z3318,Z4016⟩⟩,⟨⟨⟨Z264,Z4123,Z264,Z264⟩,(R u121 (R u90 Z1265 90) 121),(R u126 Z2374 126),Z3635⟩,⟨Z497,(R (R Z1523 u26 26) u62 62),Z2663,Z3862⟩,⟨Z769,(R (R Z1761 u66 66) u100 100),Z2887,Z3961⟩,⟨Z1023,(R Z2058 u100 100),Z3359,Z4050⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4143,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1358,Z2435,Z3690⟩,⟨(R Z569 u44 44),Z1577,Z2757,Z3898⟩,⟨Z798,(R u37 Z1875 37),(R u121 Z3040 121),Z3979⟩,⟨Z1087,Z2161,Z3433,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),(R (R Z2274 u100 100) u124 124),Z3515⟩,⟨(R u71 Z370 71),Z1411,Z2594,Z3764⟩,⟨(R Z651 u69 69),Z1627,Z2806,Z3928⟩,⟨Z924,(R u37 Z1912 37),(R Z3260 u125 125),Z4002⟩⟩,⟨⟨⟨Z160,(R Z4110 u100 100),Z160,Z160⟩,Z1201,Z2344,Z3596⟩,⟨(R Z463 u26 26),(R (R Z1469 u25 25) u61 61),Z2651,Z3826⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2856,(R Z3948 u100 100)⟩,⟨Z982,(R u101 (R u71 Z2000 71) 101),Z3325,Z4037⟩⟩,⟨⟨⟨Z287,(R Z4127 u124 124),Z287,Z287⟩,(R u121 Z1274 121),Z2383,Z3651⟩,⟨Z512,Z1556,Z2667,Z3868⟩,⟨Z773,Z1788,(R Z2908 u116 116),Z3966⟩,⟨(R Z1044 u5 5),(R u121 Z2100 121),Z3384,Z4056⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4148,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1366 u59 59),(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨Z579,Z1583,(R Z2779 u62 62),Z3905⟩,⟨Z805,(R u37 Z1885 37),(R (R (R Z3077 u44 44) u59 59) u64 64),Z3984⟩,⟨Z1102,(R Z2168 u122 122),Z3439,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R (R Z2299 u41 41) u61 61),Z3534⟩,⟨(R u65 Z421 65),(R u90 Z1421 90),(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨Z671,(R Z1631 u64 64),Z2813,(R Z3933 u124 124)⟩,⟨Z940,(R u101 Z1937 101),(R u126 Z3293 126),Z4007⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4115,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1212,(R u126 Z2361 126),Z3614⟩,⟨(R u90 Z478 90),(R (R Z1495 u94 94) u125 125),Z2655,Z3830⟩,⟨(R u71 Z748 71),Z1726,Z2865,Z3952⟩,⟨Z994,Z2025,Z3332,Z4041⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1280 121),Z2392,Z3658⟩,⟨Z535,Z1563,(R u37 Z2710 37),Z3882⟩,⟨Z777,Z1824,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z3970⟩,⟨Z1054,Z2117,Z3390,Z4060⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4153,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1389,Z2480,Z3722⟩,⟨Z602,Z1590,(R u126 Z2784 126),Z3910⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1891 101),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z3988⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3452,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1145 7),Z2219,Z3488⟩,⟨⟨(R u7 Z344 7),(R Z4159 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1394,Z2541,Z3754⟩,⟨Z631,Z1597,Z2792,Z3919⟩,⟨Z876,(R u101 Z1899 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4103 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,(R u101 Z2320 101),Z3574⟩,⟨Z436,Z1428,(R (R Z2642 u113 113) u116 116),Z3805⟩,⟨Z685,(R Z1653 u94 94),Z2829,Z3940⟩,⟨Z958,(R u37 (R u7 Z1962 7) 37),(R u126 Z3306 126),Z4012⟩⟩,⟨⟨⟨Z260,Z4120,Z260,Z260⟩,Z1224,(R u126 Z2369 126),Z3619⟩,⟨Z493,Z1503,Z2660,Z3859⟩,⟨Z762,Z1737,(R Z2883 u64 64),(R Z3957 u124 124)⟩,⟨(R (R Z1019 u82 82) u116 116),Z2031,Z3341,Z4046⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2420,Z3670⟩,⟨Z547,Z1569,(R u101 Z2742 101),Z3895⟩,⟨Z791,(R Z1843 u44 44),(R u121 Z3037 121),Z3975⟩,⟨Z1067,Z2154,Z3424,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),Z2250,Z3508⟩,⟨⟨(R u71 Z366 71),(R Z4166 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1402,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3761⟩,⟨Z644,Z1604,(R u126 Z2797 126),Z3924⟩,⟨Z919,(R u37 Z1906 37),Z3244,Z3998⟩⟩,⟨⟨⟨Z156,(R Z4107 u100 100),Z156,Z156⟩,Z1198,Z2333,Z3579⟩,⟨Z451,Z1437,Z2648,Z3823⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1666 1) 37),Z2837,Z3945⟩,⟨Z974,(R u101 (R u71 Z1988 71) 101),Z3319,Z4034⟩⟩,⟨⟨⟨Z266,Z4124,Z266,Z266⟩,(R u121 (R u90 Z1268 90) 121),(R u126 Z2375 126),Z3642⟩,⟨Z499,Z1553,Z2664,Z3863⟩,⟨Z770,Z1765,Z2900,Z3963⟩,⟨Z1028,(R Z2059 u100 100),Z3372,Z4052⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4144 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1363 u25 25) u59 59),Z2437,Z3691⟩,⟨(R Z570 u44 44),Z1580,Z2766,Z3899⟩,⟨Z800,(R u37 Z1876 37),(R u121 Z3041 121),Z3980⟩,⟨Z1097,(R Z2164 u122 122),Z3434,Z4070⟩⟩⟩,⟨⟨⟨⟨Z61,Z4093,Z61,Z61⟩,(R u71 Z1171 71),(R (R Z2275 u100 100) u124 124),Z3519⟩,⟨Z386,Z1412,Z2601,Z3776⟩,⟨Z652,(R Z1628 u64 64),Z2807,Z3929⟩,⟨Z926,(R u37 Z1913 37),(R Z3261 u125 125),Z4004⟩⟩,⟨⟨⟨Z161,(R (R Z4111 u100 100) u124 124),Z161,Z161⟩,Z1202,(R Z2354 u62 62),Z3599⟩,⟨(R u90 Z469 90),(R (R Z1470 u25 25) u61 61),Z2652,Z3827⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),Z2857,Z3949⟩,⟨Z986,Z2011,Z3327,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4130,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u121 Z1276 121),Z2385,Z3652⟩,⟨Z515,Z1557,Z2670,Z3875⟩,⟨Z774,Z1791,(R u121 Z2937 121),Z3967⟩,⟨(R Z1046 u5 5),(R u121 Z2102 121),Z3385,Z4057⟩⟩,⟨⟨⟨Z334,Z4149,Z334,Z334⟩,Z1372,(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨Z588,Z1586,Z2780,Z3906⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),(R u126 Z3198 126),Z3985⟩,⟨Z1112,(R Z2169 u122 122),Z3443,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4097 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,(R u101 Z2304 101),Z3540⟩,⟨(R u65 Z422 65),(R u90 Z1422 90),(R (R Z2616 u49 49) u59 59),Z3791⟩,⟨Z674,(R Z1632 u64 64),Z2815,(R Z3934 u124 124)⟩,⟨Z943,(R u101 Z1938 101),(R u126 Z3294 126),Z4008⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4116,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1213,(R u126 Z2365 126),Z3615⟩,⟨Z479,(R (R Z1496 u94 94) u125 125),Z2656,Z3831⟩,⟨(R u71 Z749 71),Z1727,Z2869,Z3953⟩,⟨Z995,Z2026,Z3333,Z4042⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2408,Z3660⟩,⟨Z540,Z1564,(R u37 Z2716 37),Z3883⟩,⟨Z778,Z1831,(R u58 (R u57 Z2948 57) 58),Z3971⟩,⟨Z1056,(R (R Z2139 u41 41) u44 44),Z3392,Z4061⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4154,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1390,Z2482,Z3724⟩,⟨Z605,Z1591,Z2786,Z3914⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z3989⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3458,(R Z4079 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
