import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2444830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (lf 1053937981860438178) (lf 1827023) (lf 2056371)) (node (node (lf 1187975) (lf 109963377180726) (lf 1187975) (lf 1187975)) (lf 1466531) (lf 16846135515) (lf 3252619)) (node (node (lf 119307280507017) (lf 136352864600136) (lf 119307280507017) (lf 119307280507017)) (lf 12685107357) (lf 130307766132963) (lf 3375425)) (node (lf 55528088969251) (lf 125908377215173) (lf 9224444023324234498218) (lf 3457393))) (node (node (node (lf 4630585349) (lf 1597596) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 14698602707) (lf 25233924200)) (node (node (lf 7674638256168252833928) (lf 12482895930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107859607) (lf 123709890978005) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 117661971955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956091) (lf 1908841) (lf 3457353)) (node (lf 11611185285) (lf 12101532530700077023300) (lf 110016824868412175078228012) (lf 3416479))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 122610110881943) (lf 208915598639164)) (node (node (lf 1286297) (lf 117660629778496) (lf 1286297) (lf 1286297)) (lf 136901614297241) (lf 69825498701911) (lf 3195163)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 864796144030826654) (lf 66527500509225) (lf 3490133)) (node (lf 6715398561535624495238) (lf 876635) (lf 139104127393965) (lf 12214919222))) (node (node (node (lf 110512261177481) (lf 13087637548) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526761) (lf 136903762043033) (lf 16980517089)) (node (node (lf 100615985504407) (lf 15302418532) (lf 100615985504407) (lf 100615985504407)) (lf 7010609527555859234970) (lf 15101272225) (lf 3375405)) (node (node (lf 8265006124671624773784) (lf 16107159664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 565315) (lf 136904835899561) (lf 3539297)) (node (lf 6789194545579406164104) (lf 5167947789) (lf 62129856913457) (lf 15301927012)))) (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307651620) (lf 62128917192777) (lf 137454121795762)) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 14967070875) (lf 3416479)) (node (node (lf 1270064574955216914) (lf 14228774996) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12953559213) (lf 1044961022799544484) (lf 3506497)) (node (lf 95119098552483) (lf 7822338331541218279556) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 1122437) (lf 14228357204) (lf 1122437) (lf 1122437)) (lf 4228243495) (lf 186923151433796) (lf 136904835801273)) (node (node (lf 1269907) (lf 123157785346106) (lf 1269907) (lf 1269907)) (lf 828762948696850582) (lf 139103053766813) (lf 3326223)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (lf 69823350956079) (lf 62129454243913) (lf 3195211)) (node (lf 1368103) (lf 119310502125765) (lf 139104127639781) (lf 3539325))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 999917878962176198) (lf 16980598973)) (node (node (lf 1286277) (lf 131954281152576) (lf 1286277) (lf 1286277)) (lf 16711622825) (lf 105785658223678075989245982) (lf 3359011)) (node (node (lf 35736342700049) (lf 15033417824) (lf 35736342700049) (lf 35736342700049)) (lf 35738356162593) (lf 128108608659657) (lf 3244381)) (node (lf 1384489) (lf 1794253) (lf 1957999) (lf 12886007872))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (lf 132503030849705) (lf 136904298930377) (lf 16712081601)) (node (node (lf 6715326495144419672198) (lf 16644595832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224218816401005428890) (lf 15369789603) (lf 3408183)) (node (lf 2617548835) (lf 1728707) (lf 136904835670185) (lf 3506533)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 13577312605488510795824) (lf 16643981319)))) (node (node (node (node (lf 1597573) (lf 136349643374616) (lf 1597573) (lf 1597573)) (lf 130303739125901) (lf 101553901350691461298487312) (lf 991287)) (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (lf 1466533) (lf 1810525) (lf 3514795)) (node (node (lf 981871590655615122) (lf 15436734566) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091053) (lf 61029808136231) (lf 3195205)) (node (lf 125905692565667) (lf 98531217821735768159698950) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 1351813) (lf 15436316774) (lf 1351813) (lf 1351813)) (lf 11879702695) (lf 119311307530437) (lf 16980598971)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 12416639145) (lf 139103322218653) (lf 3211543)) (node (node (lf 12819112095) (lf 123159664394326) (lf 12819112095) (lf 12819112095)) (lf 106115691405495) (lf 62129454227529) (lf 3178833)) (node (lf 88859811120685952352403462) (lf 128107668906181) (lf 132507057823949) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 999917328870719638) (lf 1139548160517701820)) (node (node (lf 954848893111255172) (lf 13422362691) (lf 954848893111255172) (lf 954848893111255172)) (lf 9150449853405433495704) (lf 1843297) (lf 3227943)) (node (node (lf 10625756950164884619280) (lf 138553766936676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 11806208975238779502624) (lf 132506789404841) (lf 3277151)) (node (lf 57727649128457) (lf 1794243) (lf 69826572574823) (lf 13422878792))) (node (node (node (lf 112710479126669) (lf 131952938975276) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 9150562459341049888920) (lf 138555110064320)) (node (node (lf 153933775577110) (lf 13422420040) (lf 153933775577110) (lf 153933775577110)) (lf 68723570860077) (lf 8634112179769926238370) (lf 3178813)) (node (lf 12013838499) (lf 55530505183301) (lf 1925227) (lf 3178861)) (node (lf 58827831877675) (lf 15906480269) (lf 16175194321) (lf 1106046)))) (node (node (node (node (lf 1597587) (lf 11544002604) (lf 1597587) (lf 1597587)) (lf 6936768500368374268044) (lf 132505178546321) (lf 843863)) (node (node (lf 5436088337) (lf 105565599039546) (lf 5436088337) (lf 5436088337)) (lf 103366442500260) (lf 53332555767885) (lf 3178765)) (node (node (lf 14832345243) (lf 16912449615) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 1071984270166999206) (lf 3342663)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 73735) (lf 1278078) (lf 73735) (lf 73735)) (lf 12819226795) (lf 14832804037) (lf 2072701)) (node (node (lf 1286291) (lf 109964048269376) (lf 1286291) (lf 1286291)) (lf 106115288719513) (lf 9298167940976811278492) (lf 3424537)) (node (node (lf 14966579355) (lf 136353804124246) (lf 14966579355) (lf 14966579355)) (lf 106115691372703) (lf 57731139051561) (lf 3375445)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 132507057627309) (lf 11274616839))) (node (node (node (lf 92918464454789) (lf 11275321384) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 123709622509769) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 14227767363) (lf 30238650343447) (lf 30238650343447)) (lf 1414164371881811994) (lf 1585320401457250336) (lf 3457321)) (node (node (lf 106113677893785) (lf 138553901154406) (lf 106113677893785) (lf 106113677893785)) (lf 12953575585) (lf 136905372803301) (lf 3440993)) (node (lf 10920940892388331929608) (lf 1679437) (lf 132507192090855) (lf 14228185172))) (node (node (node (lf 918828892453707908) (lf 102266795671606) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 6241869851) (lf 3162371)) (node (node (lf 10805780631) (lf 123158724870216) (lf 10805780631) (lf 10805780631)) (lf 12953559227) (lf 1603340847951945796) (lf 3277119)) (node (lf 15235113123) (lf 97926681079912863791333380) (lf 16846266603) (lf 3342703)) (node (lf 102816082665643) (lf 778319) (lf 16175145137) (lf 100065759117336))))) (node (node (node (node (node (lf 155653) (lf 13892780056) (lf 155653) (lf 155653)) (lf 1053944579064422562) (lf 1958095) (lf 1859795)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 1466515) (lf 14832853147) (lf 3285391)) (node (node (lf 14563877001) (lf 138551887888456) (lf 14563877001) (lf 14563877001)) (lf 16980091067) (lf 130307497681061) (lf 3408193)) (node (lf 24741763391493) (lf 125907571875973) (lf 1941613) (lf 3482023))) (node (node (node (lf 2483134469) (lf 13423050824) (lf 2483134469) (lf 2483134469)) (lf 4228259887) (lf 14430134419) (lf 16712016089)) (node (node (lf 1812127763) (lf 13893058618) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 139103322218715) (lf 3244303)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 62129454243941) (lf 3490121)) (node (lf 15369347237) (lf 12101532526851584983048) (lf 132507057873125) (lf 3441021))) (node (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 119311441649815) (lf 1711436585126035516)) (node (node (lf 14295474329) (lf 123158187999296) (lf 14295474329) (lf 14295474329)) (lf 12953526441) (lf 69825498701855) (lf 3178785)) (node (node (lf 35736342749209) (lf 131956428636256) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 108807456308923179341512744) (lf 3539285)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 12482723847))) (node (node (node (lf 110512261243017) (lf 109962706092076) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 136904298930389) (lf 16980517057)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150620029098) (lf 8302034753247350751392) (lf 3391789)) (node (node (lf 8265006124671624741008) (lf 138555109113976) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 581699) (lf 128108474212521) (lf 3391845)) (node (lf 8560118009301034123428) (lf 7315628109) (lf 62129722695729) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 90673421184014633310388236) (lf 62128917192721) (lf 1040505)) (node (node (lf 1433735) (lf 123157516910646) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 14698569883) (lf 3449251)) (node (node (lf 102815008792731) (lf 14362992726) (lf 102815008792731) (lf 102815008792731)) (lf 12953559197) (lf 1062975421309026468) (lf 3522881)) (node (lf 11342749859) (lf 8412634141899923931268) (lf 68726792478821) (lf 3375481))) (node (node (node (lf 11074084997) (lf 14362574934) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 22817767509) (lf 136904768684216)) (node (node (lf 1728659) (lf 125356808634426) (lf 1728659) (lf 1728659)) (lf 855785096552431766) (lf 123709890928845) (lf 3358995)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 62129454243881) (lf 3244363)) (node (lf 30239321546787) (lf 128106595147973) (lf 130307900350637) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 999917878962176150) (lf 16980484317)) (node (node (lf 14295474309) (lf 136352327729216) (lf 14295474309) (lf 14295474309)) (lf 16711622809) (lf 123710025195735) (lf 3391779)) (node (node (lf 53328528744465) (lf 126459138850916) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779502624) (lf 128108608659625) (lf 3277149)) (node (lf 57727112241161) (lf 1925325) (lf 62129856929895) (lf 1597447))) (node (node (node (lf 1207006482650996740) (lf 123156845821996) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 97318390276241) (lf 136904298930329) (lf 16711950529)) (node (node (lf 7895918115861830975622) (lf 16913031292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 15772475619) (lf 3473719)) (node (lf 1306066984232058915) (lf 1859779) (lf 9150666052579048063176) (lf 3539301)) (node (lf 1400875) (lf 15906480325) (lf 13577312605488242360368) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 130304007577765) (lf 123709085556937) (lf 1040487)) (node (node (lf 927837191354318982) (lf 136351656640566) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548473) (lf 53332555817045) (lf 3547567)) (node (node (lf 981886983952621714) (lf 16107823216) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980091037) (lf 128108608413863) (lf 3227973)) (node (lf 15369281699) (lf 127008023060679) (lf 62129722662989) (lf 3473785))) (node (node (node (lf 1613957) (lf 16107405424) (lf 1613957) (lf 1613957)) (lf 12819243183) (lf 14295916741) (lf 16846250171)) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (lf 12416639129) (lf 139103053652125) (lf 3277079)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (lf 106115691405487) (lf 62129454227497) (lf 3211601)) (node (lf 100616656707747) (lf 119310502109321) (lf 132507057823917) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605713) (lf 123709622509781) (lf 8523735103)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 53332555735073) (lf 3326247)) (node (node (lf 10625756967207516225552) (lf 15301853284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1441187619047604256) (lf 136904835915977) (lf 3318163)) (node (lf 10920688686960707141640) (lf 1925315) (lf 69826572574767) (lf 1105999))) (node (node (node (lf 95118293049477) (lf 136350985551916) (lf 95118293049477) (lf 95118293049477)) (lf 132503030833297) (lf 9150593986187708924056) (lf 138555109933248)) (node (node (lf 153933305790472) (lf 13893173320) (lf 153933305790472) (lf 153933305790472)) (lf 68723839311917) (lf 1876069) (lf 3195197)) (node (lf 15235063971) (lf 55531042054213) (lf 7449960491) (lf 3162479)) (node (lf 58827831861283) (lf 8707854109071898083468) (lf 16175194289) (lf 10470227992)))) (node (node (node (node (lf 1597603) (lf 12215091254) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 8855446076609906966728) (lf 843831)) (node (node (lf 9731940489) (lf 12482797626) (lf 9731940489) (lf 9731940489)) (lf 1499191) (lf 68725987057749) (lf 3195149)) (node (node (lf 10805813389) (lf 16913129596) (lf 10805813389) (lf 10805813389)) (lf 35738356244535) (lf 1044962122311188646) (lf 3375433)) (node (lf 11342749829) (lf 1646665) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 16040452267) (lf 990910679573217476) (lf 68726792364093)) (node (node (lf 14295474323) (lf 12885549120) (lf 14295474323) (lf 14295474323)) (lf 136902151184567) (lf 9298167940976408625308) (lf 3473689)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 66528037642313) (lf 3391829)) (node (lf 127005338427555) (lf 8560262138234951729288) (lf 139104127590605) (lf 11275395112))) (node (node (node (lf 110510650499205) (lf 100067101294636) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 136904298930391) (lf 16980582641)) (node (node (lf 47832447000599) (lf 14228676692) (lf 47832447000599) (lf 47832447000599)) (lf 1414163272302936090) (lf 1585320401323032608) (lf 3506473)) (node (node (lf 123705863938193) (lf 15436071014) (lf 123705863938193) (lf 123705863938193)) (lf 12953526433) (lf 132506789388489) (lf 3473761)) (node (lf 10920940892388331913224) (lf 5436448837) (lf 132507192058031) (lf 14362402902))) (node (node (node (lf 253959) (lf 105565330604086) (lf 253959) (lf 253959)) (lf 8855301943827497287824) (lf 1558297154291458074) (lf 3187075)) (node (node (lf 10268893321) (lf 125357748158536) (lf 10268893321) (lf 10268893321)) (lf 106115557187757) (lf 1603340847951945764) (lf 3309887)) (node (lf 8338730055520019054755) (lf 117111747322053) (lf 15906726059) (lf 3375473)) (node (lf 102815948431523) (lf 909391) (lf 8892402629997261095088) (lf 102264782405656))))) (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 1417261) (lf 1712209) (lf 1859763)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 12550856883) (lf 14967070931) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 13422805064) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399599773) (lf 1062977070778040516) (lf 3440961)) (node (lf 55528357437477) (lf 125908377247941) (lf 62129722712165) (lf 3506545))) (node (node (node (lf 4630814725) (lf 1278031) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 8043744303020015894674) (lf 16712016057)) (node (node (lf 150634838016019) (lf 116560715481146) (lf 150634838016019) (lf 150634838016019)) (lf 855785096552530086) (lf 123709890977949) (lf 3260687)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 57731273498697) (lf 3539273)) (node (lf 15369281669) (lf 12101532530700077023240) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 35737416622125) (lf 118211661586583) (lf 16980599021)) (node (node (lf 1253509) (lf 125357211287616) (lf 1253509) (lf 1253509)) (lf 12953526425) (lf 105784551419033653416149022) (lf 3211553)) (node (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (lf 35738356260913) (lf 132506789404901) (lf 3490139)) (node (lf 8486322024707362447494) (lf 1695949) (lf 8855504637150434525356) (lf 12483354682))) (node (node (node (lf 6198790635083801870468) (lf 13892943916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849709) (lf 136903762026697) (lf 16980385985)) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 15504023779) (lf 3522861)) (node (node (lf 8265006124671490523280) (lf 16644030584) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1614019) (lf 136905372803273) (lf 3424613)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 13577312605488510992464) (lf 16107044871)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 90673421238059478307651596) (lf 101553310987325458780586000) (lf 991335)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 16846119067) (lf 3482023)) (node (node (lf 102814874558611) (lf 15034081376) (lf 102814874558611) (lf 102814874558611)) (lf 16980123837) (lf 1062977070777794724) (lf 3547567)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 59930565189677) (lf 3408249))) (node (node (node (lf 13221568645) (lf 15033663584) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 22817710148) (lf 16980599019)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 139103322218709) (lf 3391763)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 96114251527134608588390430) (lf 66527500754985) (lf 3260747)) (node (lf 30239724216359) (lf 128107668906183) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 972895731106496662) (lf 16980484285)) (node (node (lf 1745053) (lf 138551351017536) (lf 1745053) (lf 1745053)) (lf 106115288604825) (lf 123710025162911) (lf 3506467)) (node (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047702576) (lf 136905372803303) (lf 3162463)) (node (lf 26940786647049) (lf 1794255) (lf 69826572574827) (lf 1105987))) (node (node (node (lf 1207006484530069517) (lf 125355869110316) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132503030833321) (lf 136903761928345) (lf 16175079617)) (node (node (lf 1253401) (lf 1032259) (lf 1253401) (lf 1253401)) (lf 35738222026797) (lf 15504007331) (lf 3506487)) (node (lf 11208532131) (lf 1613893) (lf 8855486620552901755048) (lf 3228009)) (node (lf 32438747504683) (lf 13758931085) (lf 13577312604388730732592) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 10201579544) (lf 1335431) (lf 1335431)) (lf 130304007577741) (lf 132506252353737) (lf 1040471)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 1515685) (lf 68725987057755) (lf 3383707)) (node (node (lf 10805813403) (lf 16643981391) (lf 10805813403) (lf 10805813403)) (lf 139100905906333) (lf 131407143526599) (lf 3342661)) (node (lf 11611218085) (lf 7896134315035445444742) (lf 62129722662957) (lf 3506553))) (node (node (node (lf 13221798021) (lf 16644276344) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 14832836821) (lf 16846119099)) (node (node (lf 10537345171) (lf 12483280954) (lf 10537345171) (lf 10537345171)) (lf 16711622839) (lf 9298167940976811344076) (lf 3375385)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 66527500738633) (lf 3244369)) (node (lf 127004935774371) (lf 8560262142083443769540) (lf 139104396091597) (lf 1277959))) (node (node (node (lf 79791760533807327459983364) (lf 136350717116456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446957) (lf 119311441764553) (lf 8523604031)) (node (node (lf 17044108140563) (lf 1597519) (lf 17044108140563) (lf 17044108140563)) (lf 33539064422427) (lf 1585320401457348688) (lf 3408169)) (node (node (lf 123705863954589) (lf 131956831289446) (lf 123705863954589) (lf 123705863954589)) (lf 1441187618913386528) (lf 136904835915945) (lf 3375457)) (node (lf 10920940892388331929636) (lf 1925339) (lf 110621361578709332299202606) (lf 1695879))) (node (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 1794139) (lf 138554573062336)) (node (node (lf 1261025489527685128) (lf 116561655005256) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1423205656064114732) (lf 59930430971973) (lf 3326269)) (node (lf 11476983971) (lf 46734143692805) (lf 1630363545496281130) (lf 3285391)) (node (lf 10994520702001000833058) (lf 663631) (lf 16175177937) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 12483526714) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709974640019669132) (lf 8855378520966094717072) (lf 712759)) (node (node (lf 11879456905) (lf 13087752250) (lf 11879456905) (lf 11879456905)) (lf 4228309015) (lf 68725718556749) (lf 3326221)) (node (node (lf 14832378013) (lf 1032271) (lf 14832378013) (lf 14832378013)) (lf 35738356244527) (lf 1071984270166769830) (lf 3408201)) (node (lf 15369314469) (lf 44535120437257) (lf 68726792429613) (lf 3375485))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 12819226791) (lf 1761367) (lf 208915598770268)) (node (node (lf 1745043) (lf 13893107776) (lf 1745043) (lf 1745043)) (lf 101717107875993) (lf 1826911) (lf 3490073)) (node (node (lf 14966579351) (lf 14362329174) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 66528037642281) (lf 3424597)) (node (lf 127005875298467) (lf 8560262142083443769480) (lf 139104127590573) (lf 11543085063))) (node (node (node (lf 110512261111941) (lf 102266124582956) (lf 110512261111941) (lf 110512261111941)) (lf 62125695639569) (lf 136903762043081) (lf 16980582625)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1414164371814563866) (lf 15101321437) (lf 3522857)) (node (node (lf 123708011454621) (lf 136355548954736) (lf 123708011454621) (lf 123708011454621)) (lf 7121298999747529801888) (lf 132506789388457) (lf 3490145)) (node (lf 92919941079177) (lf 6241787981) (lf 1080995317913600174) (lf 15033491552))) (node (node (node (lf 385055) (lf 12214362166) (lf 385055) (lf 385055)) (lf 1499315) (lf 14967087323) (lf 3195139)) (node (node (lf 12416393367) (lf 126457259802696) (lf 12416393367) (lf 12416393367)) (lf 106115557187741) (lf 1603338648727093284) (lf 3326271)) (node (lf 1351717) (lf 125907840344261) (lf 16846282987) (lf 3408241)) (node (lf 129204227498147) (lf 1712335) (lf 2056419) (lf 105563317338136))))) (node (node (node (node (node (lf 286727) (lf 117657945423896) (lf 286727) (lf 286727)) (lf 59926403964965) (lf 62128917192781) (lf 1728691)) (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (lf 12282388643) (lf 16846151899) (lf 3350935)) (node (node (lf 1269787) (lf 14227767375) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 1062977070778040484) (lf 3473729)) (node (lf 55528088969221) (lf 125908377182341) (lf 68727060930667) (lf 3539313))) (node (node (node (lf 9592613182895642705925) (lf 1695900) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 7449468971) (lf 1744981) (lf 16711884985)) (node (node (lf 1237139) (lf 117660227125306) (lf 1237139) (lf 1237139)) (lf 855785096552530070) (lf 139103053766869) (lf 3293455)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 57731273498665) (lf 3162443)) (node (lf 8412490009117514285188) (lf 12101532530700077006856) (lf 132507057873069) (lf 3506557))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 62125695688749) (lf 122609976533143) (lf 16980599005)) (node (node (lf 1745049) (lf 126456722931776) (lf 1745049) (lf 1745049)) (lf 16711688377) (lf 105785658228184424395685918) (lf 3244321)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 35738356260897) (lf 136904835916005) (lf 3178845)) (node (lf 8486322024707295297670) (lf 1679555) (lf 9298226494919463764140) (lf 12885426183))) (node (node (node (lf 7379382255801213173892) (lf 116559775957036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 136903762026649) (lf 16712081633)) (node (node (lf 118209782210711) (lf 16643981379) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150619963546) (lf 15772459235) (lf 3359031)) (node (node (lf 1335331) (lf 16912466044) (lf 1335331) (lf 1335331)) (lf 1630403) (lf 136905372803241) (lf 3457381)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 13577312605488510992432) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 90673421238059478307602444) (lf 101553901283135817486237712) (lf 991319)) (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 1515699) (lf 9224371956933029675162) (lf 3490053)) (node (node (lf 120409073885339) (lf 15302516836) (lf 120409073885339) (lf 120409073885339)) (lf 12684992669) (lf 1892455) (lf 3178821)) (node (lf 11611185315) (lf 1630279) (lf 68726792478765) (lf 3424633))) (node (node (node (lf 13221601413) (lf 15302099044) (lf 13221601413) (lf 13221601413)) (lf 11879702699) (lf 186923151433796) (lf 16980599003)) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (lf 12953526455) (lf 123709890863261) (lf 3490067)) (node (node (lf 6375858207) (lf 14228111444) (lf 6375858207) (lf 6375858207)) (lf 96114251522628260181950494) (lf 66528037642341) (lf 3342667)) (node (lf 56628540153895) (lf 128106595147913) (lf 139104396091621) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 125355600674856) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605737) (lf 999917878962077846) (lf 16980353213)) (node (node (lf 1745029) (lf 12885934144) (lf 1745029) (lf 1745029)) (lf 136902151184553) (lf 1008928926708908190) (lf 3211559)) (node (node (lf 53330676293649) (lf 136354743648356) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047702560) (lf 132506789404873) (lf 3211615)) (node (lf 57727112224777) (lf 1925327) (lf 62129856929839) (lf 1597575))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 8265118743802991411352) (lf 138555110064352)) (node (node (lf 18143619768329) (lf 1597566) (lf 18143619768329) (lf 18143619768329)) (lf 68723839311931) (lf 15772442787) (lf 3359035)) (node (lf 11476967587) (lf 46734412161093) (lf 9150666052578913616040) (lf 3359083)) (node (lf 32438613270563) (lf 15906611405) (lf 16175194349) (lf 1032199)))) (node (node (node (node (lf 1335443) (lf 11275567144) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 123709085524113) (lf 1040439)) (node (node (lf 3288473609) (lf 12214845494) (lf 3288473609) (lf 3288473609)) (lf 1548453) (lf 68725718605909) (lf 3227913)) (node (node (lf 10537361549) (lf 16644694136) (lf 10537361549) (lf 10537361549)) (lf 9298023808194401632412) (lf 1071984270166999238) (lf 3227975)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 1105927) (lf 16912711804) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 14564368581) (lf 1135045110511911098)) (node (node (lf 1253523) (lf 13087801408) (lf 1253523) (lf 1253523)) (lf 106115288719529) (lf 9298167940976811344028) (lf 3408153)) (node (node (lf 12819095707) (lf 131955757547606) (lf 12819095707) (lf 12819095707)) (lf 106115691372719) (lf 66527500738601) (lf 3342673)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 139104396091565) (lf 1278087))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672337) (lf 136903762043093) (lf 69826438225983)) (node (node (lf 30238247673875) (lf 1695939) (lf 30238247673875) (lf 30238247673875)) (lf 1414164371881812010) (lf 1585320401457348640) (lf 3424553)) (node (node (lf 106113677910169) (lf 136354877866086) (lf 106113677910169) (lf 106113677910169)) (lf 12953575601) (lf 128108608430249) (lf 3408225)) (node (lf 89464347790445215167578120) (lf 1053962173398220994) (lf 110621361574202983892762670) (lf 14227767303))) (node (node (node (lf 918828891648401540) (lf 11543756844) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030800529) (lf 6376104027) (lf 136355549806784)) (node (node (lf 153933775577096) (lf 117661166649416) (lf 153933775577096) (lf 153933775577096)) (lf 1423205656265465900) (lf 59930162274341) (lf 3244351)) (node (lf 15235080355) (lf 55531042021381) (lf 16040960235) (lf 3309935)) (node (lf 96218878664867) (lf 647239) (lf 16175177905) (lf 94568200896536)))) (node (node (node (node (lf 2483101701) (lf 12886179904) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 14430150867) (lf 2039929)) (node (node (lf 11879587985) (lf 109963645616186) (lf 11879587985) (lf 11879587985)) (lf 1396149973036613654) (lf 12839492374438441861196) (lf 3162383)) (node (node (lf 14832345229) (lf 1695870) (lf 14832345229) (lf 14832345229)) (lf 35738356244511) (lf 1071983720075411622) (lf 3424585)) (node (lf 125905424130181) (lf 57729259970569) (lf 68726792233005) (lf 3391869))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 16040452263) (lf 119311441748167) (lf 208915598770236)) (node (node (lf 10537345157) (lf 116561118134336) (lf 10537345157) (lf 10537345157)) (lf 136901614297257) (lf 69825498701915) (lf 3522841)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 864796144299262110) (lf 62129453998121) (lf 3473749)) (node (lf 127005875364007) (lf 8560262142083443753096) (lf 130307497500845) (lf 11543830572))) (node (node (node (lf 92919001391241) (lf 105564659515436) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 119311441666201) (lf 16980582593)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559979) (lf 15101321377) (lf 3195179)) (node (node (lf 106113677861009) (lf 138554572243056) (lf 106113677861009) (lf 106113677861009)) (lf 1597507) (lf 136904835899593) (lf 3514795)) (node (lf 128105521225897) (lf 6241755205) (lf 1974385) (lf 15301640199))) (node (node (node (lf 9961593105864873607174) (lf 13087719478) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1532083) (lf 14832853203) (lf 3227907)) (node (node (lf 14563877015) (lf 131954818023496) (lf 14563877015) (lf 14563877015)) (lf 12685107373) (lf 13134568226422339960868) (lf 3350935)) (node (lf 24741763391523) (lf 112713432342661) (lf 15772442795) (lf 3441009)) (node (lf 129205167022243) (lf 1695943) (lf 2056403) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p2444830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2986288817d143625941b98631116a18040c2887713da0ad416582c7112e2054467831b00a6196c32e89611292096c4b8c409029a0e9c1a9876393021c7a288c3730ec61a243be871d0daa286c4b28a9310b2286c4b2897106e6191432f865b0cba233c4b0894904b610240ea85eb14c20e84288895a95271fc4477860115230b245004a8f8812136a50dc37309e6286c504878c951b1a243b14a8b81ca0aa2503ca070562104a503c8ef0fe21804500ca01107125c61b98971140d1cae39583c2940f25942908a070d121e343104a898a421882543c21f00ea20e23b1c76309f925c629086010cbe233c324865b0cba188c312829912c225240be897110b229fc542c8151507030441c4a7f829a29fa4b8c39b123e1fc447785ff12e21554053895b072e1134540c619127929fe12d805303b603dc35dc6d90f061aea38cc7190e7529f64e986d494f70c4c41c4a7986e613f2533c62d0bfa145c28d865b14cd29de071844c94eb11b43154a738a4213ea538c3730a6213fa52bc14d01e102b60568a5694df165427d4a6d86da10ba535c05301ed270e4e1895294d30af41534a61923e18b42fe8a6107420e3c28d851714cf08fc2ee4a618bfa0db41b98a6094cb0df42824a63812601c6038812094c314144a94a5f83660a921f9c295019a0304497881507e6233c32f8a59855e25ae4b284138c22225a0c1c18303b50fce477862d123e25ac4ff85fd029a2524330865d12c2259452c86210f1a1e3c344868b0e761c144c9850b12a610b41b9890508260fcc03a887714bb0954396c2ed06991a0e1e186830e5929662fe85210a5e296252dc8ef123e18c445a89ff0bfe296c4b282b5058e189c44b88cf06360dec382868b0d72186c078895b01a627aa52dc8ef123e18c445a89ff0c0217f452d862114aa1e3c069868b0e0a184444b82af119e0dec18c82ad037a1b8e306895a86f70d3c1a982ed048621dc147c075043d082e2ff837b08aa10ea07ec0a70c5e18e44ef8a570c8e23bc48f89ff0bfa0a3c14a829301fa034c3f882b1055e0a8415a8859119e2594105801d019220e2105c81502f607ac41c8a5b0c4229543c68141029a1a2409089490dc601d41f6866110ee142c4b0824f0416254a52dc5210a6e2966283895294af04d4089420b80d201d443b81850b2a082a529c0530c42294c0794a558c4203c4529c79514a31d7c35e4a4f87061422526c2a9054a034c18c80f1069629264c086b8946328c40cf8a48949709f41544a4983ca141c28483eb005a0e22523c53f148b10241d24a4381c60aa2520c4e50726152428d41658aa6059251fc31b0c7e28f64c5834c94771d8c27d41af8a4e06bc0ea411185c60b8431a8135022128e60a689b50c7d120e0548483022128de13f82988cf702640ea81db045201fc34f867b0d861cc40a88053081928d603f832f0d4a1dd437c497792ee18fa519c19f03c928c60cf83870a1128be2658421089128b607080929457031c4144a29864e0d32513c57d0c11289613480929447182c41c47278cf61c9c1e14a2184be102c2f64a1f8732155c1ca423b8aee1774120823b05c505961c989eb0c06146a0b0c1610106059250ec1390912133a50dc6210a6a28663058952942f15043104a0f8f461cf63c8873c83f307e4049810b067a0b920fcc1f9141d285640280cd0fe5284e2748506942327542f647298e520f0a500c3131401283e19d82e2941b0bb44594a0b86aa1c0c504c689140f1cec2164a0583f60ba24efc63112cd0cce19989de84c309840494a03902e03043fa4a01853202e44b849ff8c5a18bc1eb49fd8936136a4fdc331054d27e60fd821a93ef139428249f5834616f428349f3831e27b24f8c19504da07a24f7c1b903c927b6188829893d70e4c226498393060d524f4c59d0c7d279e3c187a493cb0e0428449e383660a1c15449e186ca0d9c1dd49df866a024a4eec1b7066e0aaa098c2330262024a4edc3fd07fe0ef24ecc2670125275e2f684ff13ab1df44e9c7a10ec527460c58298939f0a0414c43e5877a0eec1f2838c939b0a6405b899e9397260c1a946c18f361b024e4c703138f1e8437149c58abe18aa36fc79b0dbd270e1be850a91b7236c00e49c18fb2242404949bf91a61f444b847658f221d9244ec89d0f8a00724dec6050a1126ee2748508937301fc1e186a10f361ca24dbc2a5055204ec07549b593160d524d9c7090ebb1d7c3ae49b18596119c315479f89ae1e7c3d08756935f107c22649ad93121df24d5c64905311eae3d687aa935309f415349a78c6218224d2c7910f1d268e272854b0a31268609a80ad01d1267e0c981a50039267613e81b9054a146c28e84eb048217724cdc0b91045266615a862a932f05341a94995883e112238cc7a10d6d1aa638c868780fe1a1c354499386da10b24c8c5b30346141a4c7c14d069d1d063488740931b05341a7864113171c0c4c4c7a10f3d261e06688228dcf1eb43734985814e0aa2006c00d002e069a4c1c78f13031e443824681801201fc33e879b0d4119fe00486810cfd25fe3c187668e171a4c385497d8f421cea4bdc6890e7610aa342c0090d0e1a124bcc2eb0c7d25de3cf87a10f1925d60ca829892e7056c0aa809292e3062c0cd801c92df15440dc81e692db0dcc21443d387a600724b5c4a909660f5a4b4c3810875) (ReplayFast.packedGroup 6 0x1e0c3c046af8f061c822bac7ad0ae91ab63d686ac814b1eb405245758ede15d223dc74508f505ae366816a8d5b1b240b546ab8d9605aa052c6ab01491a9e35780a48d471ab4052407f8d4e01fa34fc69f00fd1a3e351807e804f1a3c0134a1f8aee17bc2ee467b87ea19ea4cec2b11339036601d80d893c3004451841f9850a07e211dc40304750f964f083e482cb11740b245d786ce287a2eac3fb0ba906c601e81b0881f0fd4207437986c20de2264c3fb0bad13161fc84c887230fe426240558072015201fc03f072110361fa840c88230fd420844c787f2131a06ec03b01b927ce14089f287130d941c4406580820192033c04100cd10761fe841c88370ff420d40eb808603aa074c04301d1071602281c4838701140e141c1808a07020e3c045038d133e20084ce884b0da4212438b86ca0e2a2eec4030bb913c61b584f087330d9c1cc439586ce0e521cbc367072d120e08c8482943b100450e49a18086268233ec3930a2d0b9e173807e801319f40044abf86e60e8a55ec5370a7a2532377c1fd043509ce3d686ee8263027c098426584e609940494abb83f60b8a55cc63305c52ade0fe817a956b039c1534ab3808601141564ab1940e1902557c5b30a191b0e03f869f0f321b0a3bac1990a191a961c9844e85cf1dd435242e185ce18041704aad8c16104a555c8a9116a1304453438d86ca0e3219ac40307fe147217ec2fd06691b8e30586e2866f0ce419b809293b309d44ec4aa981c60412050c05f01411e3e3c787910f461902553c59d0b322532552c4090bd928ce27285168977156c28244b789760f2425b405d80ba28ca551c0d3097a112a550c18903f6086254fc1fb02f5018603081e68cf31e6433c80088e271e2438946978f121a5a4eec2b713b92a76226844f0842133a54dc95b0c36225a397c93d0c3a225a1e1c72f07852a66164862a952f18ac2b2867493530ad44d44a9581ea29241aa41af8a4e06bc548ca7d09f52a2617585830ca12a1e02e890492ef14bc2c889770c41283e52d8a0f0c81298e127873a94bb0c0414c4a5b893610aa4ffc3bd0a3a01244ff40d981b2035c3404a3f85de28fa51dc37309f1281e507842a93ff06a40ec46d98ace158436c896093cf18fc4e1c9ad0bd91d9e0d989b68db316444a94335866a042c17046bf8d4213e235cc63d0d43279c3b3469586120a62349c5910c7d1a363c886b88d171e5c29dc0f707e71a4c35f437b8d4201fa1a5c92f03bf033441c41398272044a07ec7f111de18041a58a7b1072032405c801d0c6222d429d88cf01fa259414c82b5112e0c6c1658815140e21640ef89050c8a0fcc52d861d127903f65318a0710b214ec30f834b03be2414477891f13fe1fc430085fd0c8a192414c86950c4220e43c7879301720304064868b0d1a007416887050db203f41bd8319055a06a40ba81d5133e21dc0c289c2933f01d410e437b8c020d2c14c853b119e23bc48f89ff0c6222d41f9837a8d2b0d2c3248645140e216429d88cf11de247c4ff8243049e2a1c43b434b852a20e40be8a0710b214ec46788ef0c6222d43f880b9018203244cf801d102a254c0b3818f02da21dc176824f1476297434a89610cc225240a6834a94bb14ec1a688ce9477180418c831b14b91a562ca85330e061a263448a3a8697093c17688ed0fde24743008a4d112e0c6c1a587010e0a1a5434586ef0d720b5c16c8a5701ee07b40518129009601343404a658d1a1b62531ca0710b2077c48288ef123e27fc2fe85210a6e254c2dd8a6494bb0a9444b4a5980fe1cc43cc869e940f23bc3f88601140e2a444b24a018e861c2c1a8498383720a9239dc9830c4114ee29d88590c020b0c47787f1140114ee18686010a760a641638a588a770a5429d895314ba1cec3f888ef0c0200c4331896104a221dc4f9801d017220e252ec53714b91cee541817d0cbe259418686010c6223bc48f89ff0e7607545448647006206a421387f10c5e184444b82a9054a02b4053813b066e0d6453180d095130abc2094a7f8c1e24f252ec65f12c91cee36c868d0f26197c31089648a77077c48288ef123e27fc2fe85bb06fa14142af85490a231b8c4b241df8c9223bc48f89ff0a22254c2dd8631116a077c4b2865f0cb61974467896112921b5c0d1819d10ee2164127853a8daf18042fe85070c4a0a6229dc53f02fa068c43b82ed0a760ad41658897102a0c6c029834d1302076a35ec7910dad14ee29f87f111de1af453f881483bf1924477891f13fe14444a985bb0fe2077c46786630cca25844a4853b081218843c9868d0db21c8439d885914ba05f40d1887704a2076c0298815058a1af252ec73b10b218042fe850b05320db416283a700a6205239dc601033a0b0c14c41df8c9223bc48f89ff0a22254c2dd8631116a18042fe873b10b20674283850b0532157454483ed0562077c4b0878f112e087c345831b10ee1c1452e473b8c9223bc48f89ff0a22254c2dd8a9515061cea54ac5fd0486093c43b81a3043e2a4e1f6850a8e772054029851112a6150450b87930d1a1b643c686890e7623bc48f89ff0b7617f40ed817d14c3264c28549cd8a8a141a35ec60113991a460d486bd03b21a4436d45118a2214d429889650cb6258250dc65d129126ae0ed83531303260436b451194362594300851102fa298442c82c91355)) (q (ReplayFast.packedGroup 6 0x96c32e80530a7e076c36d8a6514a21c1c565832115822522565c65b0cba23c41a9814d105a0ad40648aca95eb0ad4579499b84b623e448288fb056a09f40a683210a6618ac1a987050d7a07540d482a9054a039c221833f048214723e8c65b09ca151c4cd87d115ea05f4283864d160d266e2a384e515e611741c98a410a2e011415081bf037a27ac2ee842307a615dc1c185048fa3151c27288f30fa20ad413e8afb0c56110c21f82a90c1206f432285050066266c3a64b07856a09f414c4af58a8e096c32d865d00a614fc0ed86db14ca1af436587070efe2bd42048949056a09f419088f1034627b24ffc25b0cba222c44b814d06420d4c38187050e0e274c34686bd0d92184c535888f110227fc581c615111127fe2a9865b08ba0e4c580888d0a662c0c0c2885b062227fc2c186510bfa18b4582c5170a3608fc2ee49ff8bce17b42e4840513fd2c0e0ed804907760db427e4b01872613945208517047e17740e0857702da141a4ebc2510b2a10244eb4aff8b062bf62e485e68f671fe440a87b3100f185440347b384fa0ad457f880d15fa05f44f687f7030a1ecc4054aff8c26205257ec2b50cb620345798801101e14fc3d9880b06e62b443b484fc95a30dcc3a0842c8f670ad413e88030f6613942a3862b15f6110c21f82a90c1206f4324829900622b4257dc54709ca196c13e8a670a36145c30481bd037e177421183690aee06942834af9871e10fc1d0860906da19142824af589ca2bd257bc4e50d5e1b2457ac5ed0bd6160c2e485050a2e0db41c783a095e71174578c5530c552b4656887f281af035c50f4a798a7229e2474c01111d12b8e2a9851881af035c57148dd80222372577c4bf098626e2576c04d029603da572c0530a7e076a355c5210a7e145c1c9890081af1aac57240a581ae0292575c0190edd2ba632f88ce95cf006c00c80110f112b9632f8617119d1aae3558ae38c2e2592570c83515bf27cc56ec0c901721e62355c6ab143d2b6e2ca8a7095b3014c12d853f12e12b5e3f0835295ab0a04569c18f0531287e30b89668fff02e43d046ab8d561ffc50f88e29587180c28b4a1f9586287a568c0b90f352b0e064865b0cba2b0c3138acb029a0c6c566825b06a61874382868d14d62b4422e89f301721e0a568c9f3159f02e43a64acd93e62b12565c9f301721eb2564c0b90f6d2b0e18a8ac2958f185c48f4ac581720072561c65b0cba0c6c30e861b0c2e24bc49e894912b6258407e814d04b619441a985830b7a1c1438389530d1a1af436485330bce29ac2f685c9120a10141c9855313fd2afe1c780530a722afa355c6ab0ffd294e09080b902251aae4718a1f0d560c6c32e865b11e21c14346861d0c2e294a560c14d14d5294e49e894908ba0534535890494631c143468a6a8d571aac50fc61710291aae32e865b0d56238e30b88b48d570c6c47887030e0a25f4346861d0c361aac30b892f127a25244ad814d0aa6238a355c31b11e21c1c36483130d56185c07e8877129224144b08651049e102429f85830bd923c6396886b10e2053412d835291df014c29f825b14e229f40ed46ab90ce248c17686aa8e5b093c39648eb87260eda474c01b00322272472c01b00321dca471c39301ee01244c983ba91c3014c52348df8c3a20aa355c14d0d55237600d80190f31236e32f865d1185235e0c284fa91ab06140d748d3903e234632f8836916f09442f6487f8bda218635e877e8d530fdc354803e90870614537482190320bb440e47ff8c2e20e23f3c5090a0e0fac1c446ab8d560c6c42e889f049e1f8e02983550fc3292407b46ab869e1c04381870504e61a3407880f70096014c02688d111e2218c44f872901b206ac0bf81ef0d551ca60f682d68d0309342c389b886bf0d7c39486808fbb07ec55c801a8fb318d424747d389ce18223e6c4e3082a19c217dc28d05160f42137c60b0dc606f43b6426385f6098c13787cc8f9f213c2c888528f9b0ccc049810b05c119ee14582e8824f049c33d41f9860a07e23dfc54114a500763f3801c8f5b1f743d647a18fda1e823cdc7b30f351e663f587988f231f043c847898f921e223dbc7d911b51e0e3ed87828f031f8c3c047738f6e1dca3b7c7e10edd1db63f8876c8ebf1eec3af47538f7e1d4a3a6c7d10e99175e1ff85d687af1f541eb47298fa61ca237fc0370dfd0d9e023836686bf1f341af47cb8482287a1ccc3ff07310e561ff8394872f0ffc1cb47458faa1d1201fc3f706c600fa1ebc7cf07ad006e00d83d6802300441eb401980320f5a00ec8e500391eb646f801c8f4323ac00e479b8ffe00723ccc8e900391e4643f801c8f1322dc00e478391ba00723c0c8e300391dce410801c8edf238400e476d91de00723afc84300391d4e430801c8e9b234c00e474591ae0072394c8d500391bfe3e5801c87a30f4400e436786ce00721afc35f00390da61b4801c878f0f1c00e436586ca00721b5c36b00391bf637f86fc8deb1bfc37a46d38dfe1b4a34ec6ff0d3901fe3a9807e8e471e243b646d18f121b4238bc7890e2d1c863cd872880131e6c00447118f361c42379c79b0de51a6e3cd869a8d3f1e6434f471f8f321dca386c7990e991b7638686dc8dcb1c3437246cd8f221c7a355c7a10d551a8e3d086a288f71d7c23d46a78ebe1a9a013c75f004d1b2e3af87228d93) (q (ReplayFast.packedGroup 6 0x14060de85010a42153c0ed805312011406280851b157e240256fc7eb15be15142ad839708e6236a56fc50703262b722d2c651122e160c2d785a50b6a253c46e8185084220d430484fb15ba149c2768956840716dc41a83110ca218b448b862f11ba09f456f807502420a5456e80b9015a044c4cf813702ea0ab2034c893116201a44a78533040621cc344822e8407080c41a45018a360e4c108c6151271080e1018b1a841f0234041827a84070c4413e8917040618b431788dd00ea048456e80b9015a044c0de81370559080e56f831104fa245c32885ad0b82237414a8add09da06f40bd86090422122c09040698bbe20441a188b11256080c439822f041e05f40348b190a42204412d87050d9a1af434685df04fa245c49589c70a0219442fe862f01fa142c46e861306da0df44ab890100a60e8c0ec80f3071e06a406982ad0a3e09042ee45018a421c1c364825b122e160c32285bb0a0217b430488dd080a10842428b1d0a922c6a58ec811120211c458784e31289271e31685a90ca101a658c892b1022083c0be825b05da08bc38189c700d22c6e4ab83ed8c262592034c27d0fd6245c27285090a0e0fac01985830c8a16a430488dd0156122c1b280d1024206f4034817b03d60832107c25b045e1c1435e827d15ca24041f6854912ae184c07e88350626083c32843ed84fa0fb458cc31310690fb612d822f0e0a1af45728901122e083c32885fd0c5a18bc282837d11b9083e12d822f0e06271c17689170b0619142dd85a9041e23741f6860909d22c5e56e883487db01a42458121106908be396832112c9080e48b8311034616f432885fd0c5a18bc28588dd00660fb410e821f045e080c13d80170106044c09080d080ef035c03b8887100a229415a865f0cba196c45f8923125e24a40a6832104b60d4c382868d0d7a18543098921124e2bcc47a8b1580a614fc5654b1388860aa2588c1a901a60ab2573c8bd15cd2c3628f891091cb00444724b09807600e407948db91b6113257cc32906561a3a392c30d0e492b3636e83f3159709f40ec81a90552034c07949358c2a24d2546c2a5055204ec075c0a701d529ce0a6882c8f67221400d801100321e420ebc25b029a2c3c1a9407781ae1ecc32f865d0cb601dc457889112c2075c533c615126d075e46489610642075c47f82b515e623c6309895483af075c189883283af250c0a682b5160e00c45358a510e1223c4566883280ef035c3d9807710f222d40eb89ff8c2a229a0ebc65f11321974454814d056a096c45a81d7115a14ac2e889ff113e2bd44558a6705d60c441aa885d0d131c0c0c285950d11299e13e82b5160e05f40188a67054e0aa411e8a6f82da070a533c0d301ca295c44e86b713e6274c537885c93ff10242f5878707e629aa0ebc8991152053413e82b504b62bcc44f8b0f06a60d5418c82eb13520a9458380e5037a00c444e40778cbe035c3d9807710f62ba40eb89d58c26231a4cdc9d50bcd236e07384cf08911f463ae878483af2ba432f81d70c2a23023e4c0b90f111c96189881e83af1c9415a865f15e6075c02988b88e4b09f415a865f02fa2c1c4f6864d10be1f6c0c288c483af236c32f82b515e622e4204853f03ae23141b983a7151a1c720ebc8db0cbe0ad457988b9081214fc13e87c9117a13942a38afb0c56110c21f8af90552182439281a90c921b7458381d70346094442f40778f6627fc3e882b504fa01dc584899b14ce05f458389ed0c9a0c4c539855f0a0e1434274838301a2029c15382a9151308f40e14a6784b609f415a865d15120c6419089a9054a25244ad80d3035214ac5334a89961a14ac49a861512b501de3e8827d056a01dc0be8b0713da19343ed8a7394e618544a9818510ed29ce499818510d11f6e27285470a0d01de12d87d104fa0ad432e80770fb60c6419089a9054a25244a980d3035214cc533c1d50db6294452b47db84b60ad413e8acb0e0a1af43ed86150fe2299c4a947db84fa1f6c4998a678a6607540d48a4d930a26da4c9c8f70c2a241203bc27d056a19742728547149a01dc18c832113520a9407e87f1037a182405783690753069452740778a8e2b2c381870512fa1a344c982b50cba151c31584e504fa2c1c03b8193034a24341d487ac9327139432689930a0901de15a865f0a8e18ac272827d160e064c0d181a514ae034c15382a9047a011419f808f010604dc03b80d1075302ac304864514ce0ea42824077817204841e38076949b11bc4cc47d184b619743e882b504fa2c244cd845d15ea18ac539817d16222c1c0a682eb06262c4c52687050d1a295c06982a7047a070c00b800f01a129ce290827d056a096c32e8b0d06320c8415280fd1292254c0d4814d03aa1b5453289d30e0e29cc5448354961b09f415a825b0cba2b2c382868d0d7a07540d482a901a62c343098a5712912c3652b894096132c240be8b0706262c341908838961b096c32e8acb161e2524309894095eb157c22e862a933723f430989048fa3096c32e87d1133605f4588814d16262c3c57a8b0c96270d541758b06962305f449f82b504fa06144f6886a961f1c143468ac0961b05f447d82b504fa06144f6886293371f4412d865d0cbe2c244cd85210c4a154c47c890504fa05341908b0b86a61c1434686bd03aa06a415480d314ad266e57a899a9613) (ReplayFast.packedGroup 6 0x73e004867f06f6173c39541cb86421cb203ec49309ad01ee01d803901e9000e034860b0006013403d812d039614f4467862102921a2a03dc0fd02962bb452887090f2a188429b853d157e09645118355062601ea001c003025a14f4310878d039625f403e88ce839719944a4412d92c219844a4407d8a7a096c31087930d9204b403e816b87ea0fec2f5412d863e050c0f6412787ba0f6c217407f86220c4c40c407d8a7a18843cb83f316121e4c36486dd0e161e2c139825b160203f4306842b085a0f7c03e8127069a0bac32885830bce04b41e0847905ba089c03f8777099104b624f874b05ce173c341412784b60c741a3869f00fe1d1c3b88777093e0f0423c84c905b6179c2f5812709ee081c2d0407d8a7a18843cb83f316121e4c364825b14d607b439d831d05d61a7c32887310b0610342f6400381fa000c3a187410e160fcc3ca86210a6e14f455f814d01ee07441aa82eb00f70bb45004003923a03f458082030c1a10b41ef800300f6051403e8abf0a7a188452a878b0f2e1e343c9812b01aa04a413983f313a61b2416c82dd14d603dc175804b0ca207bc2c1871507860de42b9822f039a179a03ec145123a03f418f807d00960ddc07b8a510e121cb41a782eb140101f60a2831f03da01f403d80fd065a188450b8a230a6e0c4c1bc86510e1e1c442c1871f0e4e1ccc2ea840f02d61ad435b8a510d1a15d4384875903e60d3c26c867905aa04b4351416b828a01ec52b80f70f7603540e781cb09b219e43ae81f302d50cb60a287970f1a1e5438583f313a61d741a9834f14d603dc3dd81cd05d6074426c8651081e160c39a84fb05ef1c4c1bc41ed8a7a096c4e5862081472694310400387be10b4308860f04061344051814d03da1fbc001804b06ea03dc528868d0e121d6417b4003829a000c528868d0e121e543ac8a1705ed000e0a68a6b01ee0cb4310853703a2000c1bc831d0e1e1c441a9870d0e661c24262840f0eba1362196c7970f2a1c2c3ae82f7963e1a7c17387310ea2103c26284d883db0d0c30f85df0ced04261b4836b0c11028e1ef842d08561834308860f157e14f431087970dba0fcc051802506ee0dd41258002814714f431087930d921e54365878d13a61e5c1f9878b04e62c0407e81090146092c36040a396121a7c03f837b0d521bc438786fb065a028c1bc80531489028e584822f0b0a06040c2800905ee0b5c16c85730146179c0e680f2821314f4310879707e62c243c986c90dba1e2c139820316021c841e1872706f61bd43878b1906f21a1426980f102122c8416e82d903da0bda590c24b045208b40ea84f70bcd1a1612585eb0bda08ac27b81d483df1bd434281ef05ed2c7e124831d06a52c761fa83f909b12c6612587930d921e5c36e80530812076411585ea8d83173c2f385830b121944186831110bd0096025802503b51ac6203849909a90f7e21583df0859042610180dd8146037435886c102112c560188ac496030d842164afb8a922c02359c143063e0d3a001cb090d3e0b9c38786b306f2000c02580dd01e52bc6124831d06992afe467866312c1280643b89530b7a19423ddc143025a03c23dcc47708551b0e361815286a30ddc004406980d2215c42a83510daf1b5c41e40d7908e035a36bc61710b11926064875e86a30d4421fc65b10a50d4642487f5056a20fc42c8615157e211432f88410cba213442c814d0c2a192415a87b9087e18ac36b8351109d1b5e2a38444887f197c42086490cba21340a6843e8c930ad417582ed160e20ec40b8031017227cc3af443f8cba213432f884110b2185442583210f720d4442784450c46197c420827d108e1eec57d84e5087e182432486450dae14140d1836d107610b412a8a0086a3102419083730a6210b43a1873f12fa1c2c35787570c260d441d084d904be0934570c4c30d512afe425885915e61116309885081af004400d80190ebd01a606b8069112a204c4598963088a257c3348abf119928260a6837300a603dc50486b6957f0ad42d28abf1206199c4b3894706422b7e0a68a31069d2afe2b2862b08ba29363f68966888b2254459844512591ffe12d814d161e0d523e8c7d10bd51fb630a893a888b11144b3450190ea0c3c41b4445888a094412d8875119a0c242808b06888b0ad42ef8813088a233433a83210b4a0d34309870512b21a3435e871d162a240a38ec46915e1169617582ed160e21d4280c837097706840c787fe888b11144a88501106d1116409866b128e14cc22284bb1206014c1b98409074e1c744e98a7889770ad43f685a5097620dc1858b070f9705b401887fe8b4b0ad422e862b0aa6140e30989588a030c2c58381a503261ffa25dc27d149911160be8185160e0c2443a40778da206c2034c0d700ee01a2117c58509f5080e249842a815b17342c285e680e30df425d4069912609f448b806911960c34157829912ca080c117862d0c5e237441a82af04fa1fac48b8add02da0a941548337015a01c2117c27d05321944018827d045e034400b80ab034e140c304422f84fa1fac56e80b902e605b44db8609054a0aa43e584450a3e2afa101c2af15c101a6449827d11622044495806912ba19844b2820310e6093c11787030e0a274c35e86cd0c2a24e441a83130b4a17f42ff862f0c8a2b7c4a7818515ba140455fc61312ad)))) (q (q (ReplayFast.packedGroup 6 0xbd62f6859505e9291e39580510e2e00fc5234b59806a0e224d9c9b306a52d5e204853f0bd52d562ca85e696a70bac0be8b068a7714ec3c34b51914a119e23387fa969f1dac36e8ae4969b0e1c018850c9697031c4524b498a1a10dc3154b47951226a25a2c1db0d7603d25a1c6af0eb52d0612d8ae491d3228c2d485bb11d126064c081d8967f139428d422f85de08ba54cc56915312cf636487069677207c12e885e9577115c4ca4a2585922ce2100c23704010a361458aba821b0a3408682e4840305d4100427784ee289259cc19504fe0bfc14c4b3784fa0a924fdc28513f52a8e528875d01e22a8c26b4b3580660e2a516c2b9066e0a9415381bf145916362c688d6966709f415982a896630a1c1448364835f06141288595035d2cbe16381530346181414182810a1600cc44e4b2d8c2622d2595c55305a92ca631f89ad0bcd2c9e30c88a6964b22ac591c54705ab184c456422f85d60bcc42e881d05aa08ba590cb0705ab063c16a4b1f861e2c1c0c78a0096132b142ce8af192fe1e9431f4aeb8c7e26b42f241d382fa074a570c1a3061e2c1a101c42f04060dbc4dc4ac9893619043d1873d12d92b162ce88d6955f146c28b8a19847e070238cc42d0e3203ca507c1a3155d26f62748990931b125c58486408d7f166412889e68ce7157c23489988ce3068c4de81528a5b1bec33844c5906203245644415903603243c8440b81ca108c4f5425d861e10520a5c40b029627f2125c4090a7e18f43d187a50f4e1b34364875d148e17b42f284d5049609742e88ae087b7126c31e87a30eca0f6a20acb070062063c3e443db960e05f427d43bd960e06840c78ac4844f16440f9c37302471afc31f409b89362632017c02f044d02664c48640805f13140f9802f00d2026429e85410a6e148404d8123061620b4419837d105d048e03480990a4215041ed81230c3e18e4339837d8c16183c3718aad0fe2247c482893d09ca105422c8a41072606f428b83bd145e0ed42ec802d06ca0df400c43db8a6e286204dc2eb0c16288c18588cf093619043d3875d06f21e8c39e87a907e61c2c57883da805f13140348099005e026a138c0b90ed900be29b852d0a7a1e2c336802f0eee126c50782f115d500be29082711432068c4c885b3155e087c27284e9005e2b2258cc49b162318f4584c7a315db1cf42144aeb8c1621da04dc0690132026c0914a598936283a529c7a30e7a296a04dc5370a82148404d43db8e961acc0a683db00f629623e6c24f1471026e307860b0c3e18e451189530ce61b8c482893d082a11641c987cd145e0ed41de84cd14a60e0c04d8064959320c405c8780881f13944c843db829a126c26d842907b6103a530c30b10392916168829892f7126c4bd4a0181922b22112c22b044a07524e5c24f12ef05341aa469584920ca41a640998132089a31dc4ed037a1462117c29905060a041174099813207ca0a9c1a30d2902660348099098a18843c6898902a618ec4bb86408c7718ec310878d131218f44bbc49b0eee19b43c5c60b12c11dde305894882a718840a987708c7718ec310897b0f191dc630588ce82a71e344c4897d0f2e0fcc38582ef15e218fc32083e3092e054c35987330e961c7a3a9c7ef11da26e23a5c2590e6b05241aa47338c1624720a9c5830b1e162c305815310ee1a8e18788388cf320cc187887082a7254c4b088771072068c05c80c90eda13a428585070bf2156c1478388813301a433c84c50c421e344c4809912ee18fc2c185990c421e344be8a1902a61a8c37dc30b06122062351c6a314311b1641686c3817203243d6415390be207c0d180b901921e242748a6081330bc4175815301321a8e5568671855e09f42e7c29907f306940d1819307eb1d4c05c881886f30fd41fc84d4839b0a0c3c840d586c210a204cc0d501322862012c02506f1026631087930d921e344c485910c7a126c24b849d039a18843c689d3030225f43cb83f316122c0404c40d5943218843c986c90f1a26242c8863d0936125c24e80d5039b0fd41fd85e481ab18843c689d303021e5c1f9807b12fa2c0406a41538bbe048e30f86390ce1026604c824b04ba1b0c09281cd01e5026631087930d921e5c36e878d0df617b42f3809902a6049409187bf081a1cd4351867e82a7054c36186c50b9e1c8206ac6210f261b243c689d30f2e0fcc5358a5501ee012c02680d5039b073427d40d58bda179c20687350e661cc433f872101aa173c34f46798bbe187c31c86788e8f13942a485068e3f2c2458089b880d301a4001871e8e831084304471f8c1621620c1c7150cfe012c0c1471582fe06ac0ea471189d20daa387c3890e1b13a428546fb8096061c0ed46f581921e820b4c1db02d20762378c1b103b11b0658881d8800701a400186b58c16259a337c4d10cdd1a2e27b842c8cf30d0c33845d58bce17b411585a194b210322b9c91b0036004400c87a0800701a400184c58c1624ba23cc0a30e090f06316862f15cd0cb61e0832c86eb16dc2e08374878316bc2dd83759226006c008801900390cb64a6890f0b6a006c0088aea85bb094412d885e800701a400182268303060427d42db84fa0abc14c42d5817208be064889c844f182c45a4207809a052407b400380d2000c0f9c60b102907be0c7828f0035007e0ea801f03b1074605c80c90f35) (q (ReplayFast.packedGroup 6 0x18ac2ba805700a2076e2ef867482b3148402888b30a9a154c2a38555115e227c455883f0812164412d89e680af038c16088a30f8a05c40ac851305520aac144828706b20cdc44e80570209030e071843d11520b0402888b311461f0c17a88990cd222d40b888af02b2030c2a385550a26227c455883f0a0a0aac2c8824b06b2076a2bac8a70a77185445a450589362d2a26ac8a701c6135426cc44d089e181c26682a7055208f419f44d58f8a0e5c2898b3286df0144459871d0abe15a445688ab107e16441b741f585120a1c44e40c39132154c45681f50c32030a249c2cb14e9119e381898900a222cc31f85830b2222ac3ed82d4875f15644dd436f84b6148417a88b50ba22ca217ac2b5045d093618482da83eb143c593815988c20aec45187c50cd605c41cb83af020a056440e419f85e60d320ccc44d03321122028c051116a0ad40cf4199827a029c0744171889e113454e8607027e2ad20a7c19513d9051e3ed8b590a0902c620484d880a322d432d88af0cbe226432e88a900a202c40b88199029e0cac261814703ea0dbc26c41f58eaa1d843d5870b0cb217841a9419981620144311865d0cbe226432d88b5115e22a420381991556118422e84570ff6227c452814d0a6214a429f8499115622b441f84db09ca09343b0853b10ba1c2c12a835283331974454865b115e101c028865f1132066435884d9114a0534233419981620144311865b116a22bc3e28199114a115c232889f072a14c4294853f115622b441f84e503ea146a0ccc75712fa0f7a0b8c0b100a2188c32e865f1132196c45a88af115211d425f836f02e21d5c30a897d114e117422b889f114a14c42948493115622b421484e511d20db4282417189b213540a6849316a1053e02888b505ea02c402886230cba197c44c865b116a22bc45484090a6214a429f88ab115a20fc272814f0b9a05c4126885d04aa185445384610a761fec0a68198849b16f436f419986a62cf42f441718b0616243ed819910b9053e45688ab09ca22a4204839b116a1f0c44d88a10e42053c55584610ff6053429d858515de174c126857502e21c1a2c2c14d04be013c56b453b86320c9c43c81b9055612f6221851a829f22ac27287c50f86228425e837b029e097c26c87610e1607d41a9851b06320c9c1ca887908860aaa25ec8ab0652174c12686590f5e05c636485e90b0606743ed40b180a2188c32e865f1132196c45a88af115202c40b8814d0ff611844ff417182e20dbe20482f585ea227a0b8c4d90ec21d6438586dd0d9a05c42e485d1115a0dbc0d481f5107e096c0ea835306aa05f419382eb160e21e21b7c7c50a321474272838f11560bd444f83950742115c1b988a485eb11744ff41f58372067e30b887882e313643b0875b0d921d6436683f30eaa1eac32c85eb064e090c12d8879107e067c0248171113e11b407b87fa82e30e9c0b888a508ae27fa0cfc1e703720b520b8c5eb04b620fc1b683730b0a22aa058c0510c46197432f88990cb622d445788a90f86226c45084bd1556118422e84570ff6227c452814d081207d417a836f06da0dcc4558b2d115a139428285090b0623a432586450bca1084247853b0c12014c0588171107e067c44e45858bd6179412a85830eea21721b7c65d1152196c45788b500a22aac22e889f08ae229432f889908c21fec0a6862303ea184c450889b0f860bd420484c3098222b41b787070eb6136c24c85750d522bbc1d086cd0efe17ac2f2825b04aa160c2c2883f10ba22ac36fc1990fb515d6194824d06a50dbe35786c9074217ac12686a885eb102426184c10ba2174c2e686a915de12641b784db16860e820fac409029a097c027853b0bd6174432b88ad06a625c4383837315ee22aa028c8b50c560144595889e8187038c45340518cbe226445a82f50cba22a432d88af0c56148459688ad0a8e22ac2aa883f11c621e402886530185076e02481048187096c20487c311422d5c379877f0f0a2be4366875d0e2e13640a687fb01862072028c25b06520cac3e1889b1142195c5ab877b0f0e1df43bf870b0dba274c36681f5029e01441aa8b5303b507d6204837b16421b7c2c685850aea06040fa46f3829e097c3e884d885eb18ac45a82f50b2720fc23bc55505a90e9620f843a85eb18ac45a8b250cbe226432d88af04b6238c43c865d0c56148445a88a90c721f0c44d88a10f620e942e885d30b9a22b42a9889f08120bd41a987050e0e1c2436686c90eba17b426d84d90b2611dc26084c3148e2c8217ac65b115e1974454865f113218ac45a88e310f218e43d883a50ba222b42a9889f0812174c12d85210f8622840a3814d029e1fec40e868f0e2e0bd41a68b5b0e090bd6450865f113219744548147116a196c457862b11c621e431c87b1074a174c3e1814f06f61bcc2e888ad0aa6227c204825b0a420bd432f88990cba22a40a387c31142053c3478717103a05343fd865b115e102445a877f16b71b34061c0c30c2a00fa061c3a106e6030c4524b2189822bbc354837107410e9612d8521116a22a432c84bd15562cac44f840916ae1e1c3bf870b0d9a265c1a987fb0282038c2278105071e01241d247b184b614843d887af0e161b241a9834d028e053c175881d16b6179c2ca8b2110b92d6e29087c3114217442e988ad06f6154c379889f0812) (ReplayFast.packedGroup 6 0x9be1378aac914326ec45045d98a9e17623b0c5af0ec123760668a0083a303040e843758b5a0dd2458c91711b9175e02385d68733011c1cc4397808e0e5a377c051116100660c886ee8023247c008801896cb05d40e14b63949203c25b0c4a10956006a00cc91f003600643b64b5f8592158e05c89d1088f03243b64441888e11041db413f827e1214267433186620a14152405d8ac6017259fc54b167d26de59b89b6828f139428b8b05079615dc0a34395808e0e525aec36d0b062c6255ac337156a024a5adc285036e0cec1524b59887600cc053836a80cf164431e402d8ace067401681e50052159c033808504ee071c27483af0a0e16c41c44767802e1d9a36fc2770dbd114621180e508a12d5e0cd802903d1016602c862a805b159c315819d0fb613942fb85ef0b6214240f48517005a0e5422b838883cb07a40f282690bee284c0e346df8dbe07925a9c2a902760a925a8c82f01922a2a5a5c0cf0ee52d0e2128608966f010c02282a8965f03344174b2d819a22fa595c0cd106500ae0f1802b03cd1d9e143876694bf0a1c52f4b2783720aa2592c5990c7d2c8e0dc8519054a0aa402bc13b00ad26b62c8849b0bce26b431e4a3785d628dc1174b218316066c3b64af7819a1dca577ca0110512b462918aaa93a30a044e84aab8b222ca254ecb1f10512a4e4148b1f10cd2a2e3b780b9105d29d6318827f06060b92530c81b062602e45238a4b85021052523c81b01720a640c58414945307443f94a2785e627a21dcc5fb07720e361f5838c93ff24b432d892893fb21dc12a88ab95d2233235cc5910d7222aa4f7c59115e222aa4e1c9c30cd2197c4af49c39192196c46648a7914e233a4ddc6670cd623224c2c9550cd2231a4b8c7890cd20072474c8c311cb0c2c41648b38f1222b605c881e91571644454c52309f5229e334896091470bac52c48a1918619a44a1489f8f0602e44154827904e166442d489d861620e244dc8bf107f033440f48279116225444387fb89361f46529863c8be70f141fe83ff0be60ed23e2c8870f87033440d43ad8a320eb428f4769850e06f415445f3805a0e3228ac28706cd09de0f1809d03c901060dc85550a2a09dc02085f303cd02be14482a504820aa40578277144e1772221c289151509de27585dc80b306e42aa80bb0a32110c30282a8808301040dc8555066a02ec28d85fd0c0a13b415482a5021204ec1208059012504062aa862b03720cd413e82a9054a010c09d87c30202110c05d851b048217f4276899d0126042413b805912dd04060dc827d0552010c2aa862b136e124c08083950ed2146c0cd818b0bfa04223e1c27d037226123d8c82711c916a648b85a90b7623723d7c557072614723cfc239047a05ea3c2c3f115251dee0c989ce84eb162c31f4267859a09d4133833701261dd607082aa8ed30af44f747618a8a27da207c545081d1d6e25985b50ca117662ec84eb0cf91d6622b862a8eab163c31f439d873a13e23a1c9890de7126c32046df8052019a366c2c9045d1ac609e80e88d53053432a4681883e066232ac49b09ad191620f8457033117960d187da8bc3274c27c45d38d92179a2e6c5530925164e4c486d48b13158431545878aaa18aa24ac6410c7e0f8c24a872a80a3014447188788b0b153431545758c7e262c514456d8a8e18aa29dc74308591416530889889b32b443b444779386190a233c329065626e21c5c56903e90b562c3863e84971a0431f41f588ca18aa0acc5d30b9a26e2061c79f0c81014645a861500a102ee2aa851c80af090419f405180a222cc05d88af116a19a444c80570ff6199c454814d05ea229c0618457114a052e24d809b019719043d3875d0caa135a061c2b500a222cc05d88af116a19a444c866711520bd4315815905a902ee45380c311320aec45a80bb114a032c44f845d165618aa065c0511166030c44c88b50cd622a402b87fb0f86226c450846b1156032c41f853f0295032e02888b300ae1fec06188990cd622a445a846b11560e6c15d80cb0c56092c29488ad09ca06e44f0851b088607d4154424b80a222cc23588ab0f86226c450814b88ce102424d863d0f461e943d3873d0d921d742f2814b09b6174c2e681450405032e2b084d9115502ee45380c3113222d415d84570c5611dc45380c3113219ac45488b50576115c3158b2b113e014402b87fb107e014c591883f113e229c20f88b3116a177c3e287c3115615b42c8824b092210ec40e80cb01760e2c598889d07920f2c27686370c11136602888b308d716441b98b1888cf160c2cc8b2f10b90dbe22e85690c55030e061846706de22a2233c0c300a222cc17a80570ff626640a680511166117422b889f114a102424d89fd01321d5a1b7c45b1331030e45a862500a20d0c2ef867506de227c06183190b26014445982f500ae1fec12d834d0e0a119c35e817d1681030e31283430bbe014433a836f0f8a030c1cb8513166d030e3128b370c46189402888b30686177c33a836f0186039444f82f508d622944ca841f09ba10ec019889d037a0b5226ac6a1147511ae02888b30a42089c59240c3868613643e283970a26292a02bc2c100ae19ac333846b113222bc315836f0a76135202bc05708c215d202bc8a90582228c3e2862b0aea038c06180571132056428288af0aca0e5c0b845058582))) (q (ReplayFast.packedGroup 6 0x5ec0d4824307ce003c00a8291032203341c683d90d6a08140b3853300aa0c9c1918325102a23b43f7891d125e0dec34d806d003e036400480ef014a241439c8a5b077e252200fc187003e0ddc02580270db509ae5b5810a84c7042c5b487d9036a0c14145818f01822912130c60d07d907e609580f08313266c454410b860a042c0c78b070a22184c098c6e312ad042e182801503f604dc2c08125060a00540fd813704c609ac0fc8131053e0624130821d0216291a14fc26310a2186c41e426f893618f20fccaa103f109ae131830503f604dc170810b04c207e2131c263024a0c140fd813713c216e44aa861b1121098e0e48305002a07ec09b828b0bbe063c10c820f038a05ec2fe888905c5084e30d887a839f126c54f41c584620712092c30503f604dc4f0813703f60c1400a818f0432098c14581fb002a003c148801b09de063c0bd83050fba04dc33d810b024a23ec0de89d5119d049600a800f0522006c2d38583060a04dc0fd867b021609842778191051604944a68853039e084c4ae8abd031e08640bd824303522a440ea4213802a003c148801b0b4e0494182813703f600540078291003619ec08587dd09de063c1de88fa839f005400782910036169c09281cf077a2584305895c839f0c140fd8137002a003c148801b09de19ec085817d11f61f72092c015001e0a4400d8305026e07ec33d810b04c21f74277812503f22da40c788fa824b0054007829100360c1409b81fb0cf6042c13087dd09de0a2c09281cf031e05ec3cf8b070389073e0928015001e0a4400d81fb09de0a2c0c7817b1636003c00b826e824b00540078291060a1f7418c85df060a07ec09b818f043a01563ec81b509da04dc0fd8305051601540c78083843205ec118827a80ab003c1828015052207ec09b8191019a0e3435a8b6b16d21f640da828b010a020c1a087dd05c20f641f3810704d602542c8825b0a6613b40b38017042602740bd81a900aa221c44b8a4b01821fe4168812511020546029837303b2178436a412591d62c0a077c05303b21aec07940558b22096c299829f0dd21bac37686e713a6262453286c90e0218f40ec801f0bda179c1a984d30072015430b88ed125e030424b881502861a9c0e7405581de04940a886c70d2e0e7402a429f853e185c497429f84b614cc30b829f0532030440a82d101b624f4475890506e6014c29d86dd03b12dae5b48305002a003c14881fb026e0644446861712a50efe2348553077d2da614581fb09da06f40c7817a96b318cc2bb86090a3e0e4c21246b5860a07ec09b86b504d528ee15d83308d6b003c00a8291143e1ad45028963042628ea523c3ef024128ee1828b0713ad08d611a85dc91d7117447542c18582290a50fc30503f604dc4f0407780ee2be235ac18f060a0054007829103f604dc10e8a050d6927860c7821c8fb30c1400a81fb026e1606131826b831e086209bc015001e0a441828075026e1f720dac1b50fb1098600a8aa104d60982199c94f12ba16444b141f9888a21620c8c19103f2087210bc5df0f8a14c442741f98b56278209bc1fb002a003c1488305051601d4037801b066613bc33d8633026e07e41a0879f0482085c2c04a058b8216b400d49e18b7e006a444c2331111148e29189e1129614ac4a649e18a4e14cc4aa4523909e214c291885091f707ec182828b002a1e7c10c888984c60d023e2c7c50a6614fc47d47c5929a14e447f47b38b2213fa17ec46108da0e5217dc62f0ca10a46182810f0c6a0bec502424b8c62271c32885bb0f6505963e280b914960a4452380c90182105441e888902de1dec0b9816d13c20bf4074816516b2222a0b2c88d1476224442d842704be220412582e9021e182421288970c26223c0b28a1e8497134421386310495278605c8291082a1dec4468a47107a28ec4488a4b019222244f0885a933717444cd4b6785e214cc58449e190f214cc4f088930cbe22541788b0896b319ac50f429181720a44525425f86e6097a525ca4b05312ae60ff867a93cb126c217407380e6087a0e6c2810399139e27389e4953f262431e4a3b8cd2287e44989e18c16225a33dc6330cf5222605c818f0f2115ee31a810f05c9082e2bd8ab881970c9c19088790c6222541058327019613040a684d70eae25f440d842b0f8b0334443420b89361f12065c3271112032c305889281970c9c19088790c62225431986350f66082c0a685ff08ba032c17582f31036216c06480b915461e443d381fb031e18f42c1899e81970c9c19088790c62225431986350f66082c0a680ca8417124424d820b110d222649e8327111118de4a98327111908e65a982a502f608e419f45b182120f4c1e886368b4715940fa45738b62168c2b949d7943e2252413c301106d1f6614584ed03122a7a2eac5b90b4e15ca1fdc10f0fb105ae01e816a84bf06144eb40598aaa0162125c8271129080e12f824a81ab0354101416b82d617520e7c3fb039d07962ae81e48d0b14cc34249d78a7e275a0acc3fb02b107be18781ee86bf1bfc1af49db8c062d62456c2f311591d4e48e87528007072400146ab8a7a1aaa3eec28b0fb9017602e89e080b30afc02c4767802a1d9a1dec30f077900662d580188a4b149451d45f38be6276a500c2bf0b0d040615f8100939b13944e640718b6201c22d2c2ef0b49) (q (ReplayFast.packedGroup 6 0x245c48f86130c2e24440168884832f0afc315410382060d4a08bc1170439061e12a8278805b00b442381b90aaa0cd20b3c5970c8504de06487b0824b096c1a640db87ba26e2061c59905e618fa048c479069900b601681b4811f14f43104087819a0c5a016c263011e0f341e783c5005a0794432402d811e0f341e783c506ee021c487802d0a66023c1758b08811f00b409288bd04b607240618865011e246c1798091110a036c488808702ce243a06dc125117a0724061808f1236219417980db0123024415a827d030d023e047808704c5023e48f865d121a030c432802d024a22f412d81c9121e14cc2ca808f110a0c9c46a891103f6154c47984090bda1e1c3858997026d023e1e783c5005a177c2e28091011e0ad413e8b070062069c0b7816d054a0cfc318829105d1030e1e683cf078a030c0cb4167805a16442ba891e8187030c583412582ce0c24092416782ce2b1c442865f123607241e683cf078a0ecc13e82c70122061e5838031030e021c3bd81c30739061e0be802d07fe100c48781a713de05b40b98b0c82cf2b1c442865f1236187c0e482eb160e00c4092886502ce0bc40d386ef02da28ea092cac7110a2c1c13e865f123619ac48682c7005a054c0c3890f017a14cc2c88124865b02e43d842798b322ca20fac55314dd071e1b98591162107060ba81c082072cf42f540878a8e0fba016c1b5005a021c1658802810f00b40da83ff011e100407686270206021c48541038c2a247a043c449089e108c15a80e8805b244c0da83b906ea243c0da802d12260ff420180870ace17ec121826d0cb6219448d891f05e616742ba8885065a071a043c913036a021c08141c78c262442043c087032f2b1c44240c3832e1ec2043c1b5108e0d0c1ba890f005a244c048808707fa100c06188f30a72098c2a683350bf606a412182790cce071c4868ac9121226c44018053130225da061c1b506ea0d0c01689130122021c1fe84030aca199c0fa85f30bf6124c486890908ba09e4401891f0936242c0e3814d0982030a131c2631221071e13e83cd079e0f1417581c70f610e361798b0886eb021c016891307fa100c0da85590bf60244334837504f2247c1ff8401077e189c4c8860308920e321dfc087005a244c1fe8403036a15642fd80910cd20dd413c83cd079e0f144c881a30c0a079414c4375922606d420183fd005a156433488bd0cce243432d891b0bf6090c1e2826d10ca0bcc164819d06ea200c4bb8703169225ec4844375833a143424989b106e90dde1df891a86eb03141c4432d83720dda148c4830ca1071e05c80c915a61d120cbc18f03420a42039c19700e5061e0c781a10e8904de40183cd079e0f1409b402d923e00b40c34167879a0f3c1e282eb0f620abc16d877b06e900b6016858312260f341e781c7121e0cb42d981670ae50ee633488bc86eb00c4148c0b90e89059e4328669117a093c1798667121a0f341e783c51472059a0e3c913079e0f1427981c70cb6171a0fdc3ff0122100c28b833509da07020e3c4f3005a07242c189130faa0ffc1e68091010e0ff420183750baa144413189110a9a145c19a84ed038217dc0fd8999038e068429c836b052223cc05e83b8838f1f5458381a10cce0dac48680bd024b0f6c484402d9226211c01681c7024a14461e683cf078a079618787b0824b245c2b3826d032a0b2414c812503c5071e489884703ca0ddc0e341e5908e183430881e489a70ac459c402d908e00b40da43ed84a626e21d9c30b0f61079648881b91109071e3068910824b0ffc04884030c0a09f41408517038d00b60928913005a040e32d891a805b0b241e783c50c72171c2b383ef0faa02440ce83ed038e0ebc0ce858903ca10dc1d9810300590fbe1ff840314650fb62b381b30bee2d5c3a2891f07fe1004228838d8c2a242a092c913079e0f141c685c7033a0f3c1e285c70aba0ddc4888125059217dc0f1438d92260ddc48880db07da0ac413e89d105320aa4018838c87db0f141e683cf077f0c4c3d8439d85520e36053874486ef154419a43418606009a182c60b123d0a7e15f81e28523040c0148064851709fc135c2c70531098e309891e83f7024458381c0836b247c0c3c60b122d059e401813781821ec2092c60d122d036e30d888481b312cc254801a819714c42048a10813b1d640fa8394812b2d4c5ad809280db11a422d839480ab0bcc0cf898b13d1012e2a9867c804f0b244e84009821606d45b486d7024a042c131826b143e0f9c2dc800f060a005414881fb026e0644066838d0b060a2c0da87d916d213b40c7821902f6020c14c8243035202741658009117e21ec46487fd0a66054445c88eb003f18744604009831e098c145830505320b2c0fd81370432042c27681b50fb204941358a1f0b72020c04e817b0352090c1f3800f002a0a440c880cd071a160c5b48009110e22443fc853300aa054418c889711020a341df80cb111500260c7826305160c1414c82cb03f604dc10c810b09da06d43ec812504d6287c2dc8083013a05ec0d4824307ce003c00a8291032203341c685830d6a0024494880f003e1f140a888fe803f203c49488eb077e24dc4a180db0936295c54f86b6801304dc092810b04c609ac50f83ef060a07ec0c78219051613b40da87d90b72020c04f8121020e0a64165809d012a) (ReplayFast.packedGroup 6 0x5b43d6402d823e12a401683fd03fa087206bc10f01ad209e13f891a84970c9c1908051104e0b2415a8895107a206c181831914ea0d0c08781191432092c0c28636904f09fc0be82990606209a537c85b14cb206c530c0b90012105225dc30f09760a6252bc30f053202e4018818f0b611f2e41b827f06021f2c14c4a4785fe068c14c422f85d60bcc117829913c200c45234a4b88ba2a5a523cb3913a20fd2522c82f10da00245454a3380122d42516c1a30236087a4c8c0091322032405c836a8c931fcc1798649045d276e21180e508951b0e36188728deb02e437a46c38d8620d24d6c83510e61b0c37746a986e62c4232bc49b0b2214cc31e89ad0f4e195c3ae86a88d87002456e46498fee00240e8462580a205be13e8631060629d40b782e28b77009c3614483896616ea13ccb6306a505d605c89b681972114065884e829f053c41d881713e619220a7c14f14c104d6318827f14ea0b8c0b7813513b505be0548482826b09fc31882e314ea177c12a80a9026a120c20a82791036009c0b7817502f2160c11d810f107a0a641258625111a14642998189111d287e164836e943720f41648a60943309fc31882e314ea02a4241885b051a1052241c2b5160e07ec018816f021104d608c8483103604d44d44a118012281605c80c9003927e622e813e93c3205c41d80090c9302e432446ff8172032437f414f804e2c1c0a7803107e9276e32d8890829f09f4158814e86ef12a41bb49d5814e2d1c22147398c8e000a388c27d053220240e880b90cb61dec0b6818f101e202c4db87f705ba1ce42ca853310020624579880c8bab1704573405d89ca017459145bb8b7619421f6c75507d912662b48196880f126420384da8a1b12cc2e086508707157c286850707061c42267c9d50eb1129e09984ce827b17541b78abb135e162409e84cf0792129c4eccb35074927562b386749367030440c45d58baa18aa4d8c0b70ee5032e2ca825501962b6a4cec25b0b2215d242ec86b13e61b123c8c87505de2172352c9f30d4a27b238ac16f0f2113fe0c7877286a314cc0c285950e2a0d4427f43e5831e27e201ac3e5006a0eea3c0c193034a1e62352c1a10f01181e0d0874c827f1a944f58a1d0c0e04fa4cdc0c1103522f61c9854909ca2bec4c088bc8163096c4d980b0932b093c02a419f849e067a4c0c51b0a2e05b450c4973834a1eb24b4c27f134d135e004874c873b0e7426b4879834a064c3af42df864e0c8443c42398366297c274823905be05ea0fdc043008a0224045851103f60cfa3c3c7870c5524e630c88c087f30fe4583417181c605c249ac2b301c61da440144258916109209fc13f05c924862938ac4923f0e042ad83b492370c0c14c407d897e01f248bc18b03361eda489c0b7018a1eda488c0b7018a1e0a487c0c1103d2436060882c92131184159827d053202dc06280ff12121e0a485c0c1105124260b68b3291f70a140fd8a89054d23ce14282e3054a23ae11b8b6491ab19442d78676917b16bc2ad850691130ab40ba82e2910b06843d648658ca216dc33b48478ec216bc1c480351399201e0608834900702dc06287988a3b1a8427f42358a36147427582348fbb185442541478a8e051a3ecc521028e085a3eac0b5017e1e0a3d8c18b03361e623cfc9990f0f153433a414b829a052a3a2c2b1037209f4276818b0471057e4e8815f05311a5e27686968e731dec4f9880b04be1fda397c92f0ddb18544904581802e1602375c8390dd3185441546e78172032436bc76d0c2a1e0a28ac21112c9017630281b900ba1452363c0330a111aee019850a84cf06e4133415f80621e620abc15f02ae024a35aca6712c11ac628189668d4f252430a89308d2f06f428d44d589aa1a4a33eca9b0cf7184c30b888e8bf7233c2fbc61710f517ce25480108bd71cbc2f0c6171605175e40a86170ff101762a5805c8bab15542b483968a270c8437742c18582144c53b45c7900e2052227c44f0c2624d22e2c8150c262032250c51f0bae14621fdc4a107f504a60978a3481bb04a406e42898c0a06e428d802b051114560dc8289167d12ae18382e488a7108c3044289851214521fdc4ab08a60fec09b832d06ce26522dcc453070a0e922d3c36d13ed0e161c3838507ae0cb400d83648b2f13a430443b780920eda2c0c1bd136d15ce12d853d0e7515764a9837d12c1011e021804708991446021804505551306482856910b112f64a484b1107111e620188ce889f2a044ad44038cd62522200ca1b12cd0ece358844881b3107c1d9402d805a036204ac02d012900260168008821700b408543ff805a27621fec02d14090fee0168b60832300b40c84267805a099a1f7c02d156905c6016817087bb00b451641ef805a07ba00dc02d00350cde016833684cb00b413243cf805a2672049c02d01250f360168972878b206c30d8830803f007c43d43bf806610ea1dcc1b9057e110c02c8555050a2d6c020837486b715542a988448543121c30441e583ca0e4c150435986b60d6415343b388aa25a2150c9af0542146a1cec4910ca10dde21083fa86eb12f415443358a6613ea182c5950a66235a174ca7d16810a4653e84fc84f318c4328426392ae24e44808a41129d07ee14282a883cb13b4301839308aa27ac4ca88db008611f44ed41b592ae159c4aa402d860a))))) (q (q (q (ReplayFast.packedGroup 6 0x216c0d185aa8073185c299838d14dd00ae2ef860b0c260d0c13e806d12c614544ab803910aa06e41588443054a2d4c3d8803d0dde1d1419f82ef0f32090411989a30f5e00ac4a783331202148426a403d856206e404a82770a96155c4a78227120100e62ef860b0c2601b44ab8963084e096c41a80390dde0c841778329069a21cc3808703061e09cc4c482d70c7e07ac2c1833309ca068c06487470a16267c1c4403980da182c4b182d300720ca436140398566182c4b1825b0c2600f44d680390b320bcc51c403d8566096c30589630c26253c32b803c80db09f42ef8615084e0d0c15a806d00ee13ac425885715e608bc0f9804d0ce901de03682b504fa177c30982b306861ac4227885106de23f43e7894b0b7e19d2036c343056a07ec13e860b058201b437783210b4a01dc57980ef1046240c52b832910c503be15982b50a7e014c34a40778c161bbc190861512761bac1948a5710d101b616082b3056a114c57980ef00da0c0405c8b0702fa032403b89030e9a0ca4004886280ef0ad42ef842700a60a445a086db14a203cc069876906ce051c5a8406d85660b0407782b508a62bcc41b88230652075c40c882d0e5a01b417f859100ed03be16082b50566177c2298af304b6072413e842706320a9c15280d301ca06a40de80f501920d9c3a687d901dd03d615982c1056a114c579827d06320a9c069865304b620dc411853f00a6061c07a881915561cb40364453856a03b41f286eb060202e458380310dad0b0615a861300a21ac2159c4530c16185c30982c111260acc28642c188a6185c4cd84530596184c16044538c16185c3fc85c51022160430b87f90c16204415a84530cba14ba229c4530c2e1fe43058811056a204c13e8b370dde0c843f9832914ae1fda229c6170ff2182c40882b51026192422984550fe5171e28a8957126a224a2c0c1010fe914be1a187f306262c1c0be87108a1b1434160c34304fa07ec160450d8a2a24d44ab42c181821bac418823581c611843b4862b046a0b02275c50d0ce911561808b0702fa07441de877b1015114e2e285c710222bcc40043ed89ca114c3c04245848a0fb21a8c25106a10a1e27582868473063411c4041857e01020c4c25103110256142809487db0bcc1f6428787aa2d6211cc2870471054629c815083cb11540f2405d8a960172057c667015d053e03f814e827b115c09e4315850e2222160c4610581025659b8094805f0724017402d862a00b2286c667154112ae13e87ac87cb0a1c2c04307862a143211bc2ff07c905961858164838308dc0e041cd84fa073206bc6310a7a14bc40b884f096212ac1838483138e035a206c04301ce024a195c7bb0f721c7a194c2f30187095451e80c282d322bc419403992ae139441a89150fd2096c18c8321064e0ca419586ef135a09fc18082f3018616642bd87a90f4a1c2c364874b15f21a1c3688737007214840b483d9116218cc105810d0f02141a0b4c53f081a17a42e486ab042100e63d1873d0f521b742cc86bf13ce00e40b481b0807b2454190803d158e1bba457c2f305de21c450888ae95ff09f417982eb0c92030405b8299018a13fe27f88188b7f03b42b082bf015e2b2c3b384c48b57141c3f385bf0b5604da36fc5610592067436f4acd833a2c1a565c45b0c5514c61b9853109f102be15f80ae893311a424c4a7d828629f238dc61310dd1ace30988308a77093c566853a8d2b096c565834c874f1f0440d899110b5042e418810b10dd036e02987010e361e743a586b30d2a0e9c320827501b52b2e54587048de305a437842918a660dcc1488b408deb1bd441b46898a661a22545c68d0d7a2b2a28cc7db15fe1462523ca11106528ce21382b5009a1c744a688ff0f8a0dcc28e821693cf1ea43d187a50dba1cf436481d9007217b24c5c82f146621b226bc06d10d901de15a8b070e3a05f40188a4511de208c43180b909ad01b6417830f160e06840c78a8a809b15b4578806d028d00f62c8825b0c7e1ea4385874b0f461d9439e86dd06560ca419385330302279c01c81d9007a01da01cc039024e01322d0c05303b1013602680530b411a4613f83010d220a62085c10b09891cb613f8a4680a320c412d805506020c3c028886f06421cb44c580c280ab09f458384c50326063c0b6894b10de0a9418c80548d231dec58a41898a56062207ac319068e0a9434880f495e311a44e24ad3850a2b4c523881906020fe2569c82f10da042c5a8418785e6061a568c66112b900a613e82a505522d4c05387b102be209c189833f01a208cc01481e0844f20d4298834315ba089c3a28ac785e61b0a3e7c531045e089a3d9c0b9019216c21dec5310f65085e43883bd106507ce4228853109e1f3c10b81f2944f2b8440b4807900e2042091c3730b2214c40914647944e16743d187650a49128e27184a30c8e2d0a55ac71d0e9926de0d0818f0f311476513859d030a14723d9c3730b222bc43d94235818a02dc1b440bb893a1c82057c1b90aaa280422d806d017608d40578289136d2a862aa8a0100da0f3a54dc4970c8102ae4b48827015600c41b44a918ba22b420c4c1850b2a062246bc7b110a921e60ce88788a4f149c46b4a8985fe0c0440c4a81892e2ac253ec14906f529de187882c9427064c509491b860220b23d6c2b5160e26a41528031014e) (q (ReplayFast.packedGroup 6 0x2d2a0f9c041018e07cc131829101da19141cb845704960b242c3429184c61782143c617111509e619387c2809301244f8426383e6010430982350202092e066881683e701044c3804103e608ee30b87c2846b033441841f384760104063834303e6199c06688330b22096c11a863f02fa06143d48b0710321c2c17f8513069907ce22b81f304831e7c1cb423b8c26010406380ed04fa0ad406780bd019a2a343b981bd106108d62c88b410b2618fa0f9c457083e2aec46d83c908fa27620c3c0cd105905c6066882a808307cc0b880c701da0d0c16486130c2e061c2378235124e221c02084ea846b185c30982c9000608d44ac889512be01062a681b900b209f402042358c2e0b240e482351116052c117881b0192073211ac0030c260b240e4827d044f08bc0a589431282159c0dc805900830dd422185db008107ce0b88617018e07cc49689251092248c44381b5152507ce30b80c703e6254442b8895120609f415a805306e614e441b84bb0a7621d20f9c617018e07cc446883d1116052c0da82ef10b6206c53086ee83e709f415a81f3109e2114426822f159107ce0f9893f02960bcc26b41f3856a07cc11388f902960bd451b8823001206845674227856a1854309805306e614e4216873f0e7a1abc4bf87a3074629e427c836307ee00fc0be858b0e2e2c1c51b849514ed07ce0f98863036a23e20f9c3730a721474435849b159225b451b873f02fa25fc53c41bf85320a0446e41b585e616743e641718cce05c4309816f08b6061e164862b0b0e249c00181b482e3031c3338171030e000c4a688530c2e061410b8890830f24b44928849125206142c8825b10ce2a744438a3f114a20a400488dc82e3184c30b81711252214c4aa88911466257a0b8c00311ea24b449288490b220ba419a416f8e5e000c35a40f58bfe18cc31a83850875031e0b780c701ea242c0b7c0f51429057e295814f8ba2061a07ac6130c2e03d42e3881081eb185c30a861300060d0c0af816f01ea07ec32d814e82bf185c0af816f85960ad43fc415f8c2e18543098003068603d40fd814f02be1534333899902de124c17e890908c2264c175893112762b2424d86f312661e8c272873d0a2e10a42f785a682df204c404864914b1057e2e2844f08c226643338565072e05c20a7c27d101e24dc11a8954826b1b4c3bc40f58bae224c33e85eb112211842c240ef8562260a065c2b1164d000e3058002815b0ac403b829913a2144407280ab8062042203ec57f02f213c203bc2b1054d000e03b80030057185c4494003800600ac30b8a1a80ef01dc015827d000621541588835062602e40af407784fa0a6c001802b0bbe0ad430986150cba01dc03e83130172053c583887902fa025457980ab0aaa06e45008b13079d02ae065884c812b214401384c480fb20c4080881680ef212c080844e80b70d0c18c83210c49000e3058002807b0c6419382df14ea09fc3188303104e0b8c01880a90e29000e00182b304b60724015803d0c26185c33e85eb10fa220c449888b029a016c0eb899711021c0c38287070e12154c45e845d072625f44e986bd0d921d74446840700fa14cc05687210d9e01dc27c868b09f901de299836d07760ed402484050d0a1bc202dc02b0006185c40d8313112618e41a1831905be092c09a8a18807b000c01586170cba224a001c5df068600f433b8077007a182c3f5861312ae145430a82b304b600ac31c80ed084e016c04a84b1000605041e68353037e1c0c38289d30d1a02ac439830514d6098a055c7eb079a06fc13e84e109be276c4db8add09da07dc0bd40958c1600f441a405b8fd609f42ef84270c620c0c02d40778c1600f430989570a2a00ac15985df06860c6419086ef00ee19da02dc077067a0cec049883509620f3432886c30b0608ec055805b120202cc04a894e81670614477405b8fd6105c1c984590816138c517851f050e180c276836b116227ac1bf805b088102ae0de8adc812b16a4265837680ef0c0c318827d01da109c04a84e500ee0fb44b48423084203442d486ba812b0c0c13e863105c6177c4a78835096215ec3288583041608ec458830710e608040c288ef12020e4c28f84ed15b901fe059842480ef18c4258857b0906271c458406d8d8e1f9a01ec27d05360acc12d802b0c3e0ad43098615007a1bbc190807700da1974579809511f205344cb87010e1209cc3ae807d00fe0bb416c80dd04f101fe41182b500fe218c05c8b0713e6181a04ac2b50056197430f82b30c2600f4377832101de075c176885c80db0acc015827d056a184c30f803d0dde0c84036807784b6113c32e894103ae265c47e870315ea274c4a58305106221bc05c86a4807b0d0c15a81fb04fa096c0e48303104e05f401e80770cba2bcc0b78319012a13943bd80aa812b096c2ef87c5012a23e40a68b0a812b075c148893e80ef0ad4036c0ed07ca1b9c375403d8c6223cc32e83191282053413c80d311f605b415440398b2214c2015c5df0c16185c1a1802b0cfa17ac4498039107a15541648acb0ce900e601586170c16224c33e889504b600e416f86ef06520bbc42d834d0e06262431f86930b06179444640398c2e00ac44a8039065229ba01cc61710360c0413f81c90c16224c2f5867d0bbe109c18c86530af600e431b854709ca2bec440853f030e) (ReplayFast.packedGroup 6 0x40c1c785d1028e249a0f1c00305820ad4419831303a71dec50240b1816201040acc17101b7000c21f40b18162196c02040b1818e00f40e980b1019a036c41140b18f8a072c058894d1286282449440b180a6000c12d89250fae23644918997029a102456c8707135602c4081837109ee1b2426184bf144205620e9c65d0081072e47a800311fd05c6125884882df01040b8805a81b703340298a7315ae096c419405b8cb605ba024c41f08ae18c414289a709ca0e5c15984ad03e500f6063804106421bbc0768049064e0c6402d8a75007a268432e865b0c4e2874160844b083e221a024c32700b62c0a020c0410056010402480db06860674158827d053208e458b40dd850a06741588a5c81b70374020896301b61bbc06388550092240448a87e911ce24ac001895d106a072c43985b303460c3c56e80c909d2284c28583890bf20a3a0e5c32105de072c38087030e0a09cc4c4868d0c7e19043aa83e3092e1c84535872914f9036e06e80da81e7167c2c783c281b7036c02088550092258c480892b042210f4063800312ba0b4c02989150fd2239c4d682f3049e067c04d87010e061c143d589890d1a1af431f86410eaa160c1f184970e421d3c535814314fa0e44309865912ae08ac0e989cc81b7036c06ec04100b9036e0208901018e24ac4b18319050a0b4c42a8053009224543f488e7158e20d44d6824f01b6052405c8add0f0213a40368521150203743d487550c7e167c23340dd87e61b7436080f281b71f8c42a4049808201240cb804100560104001895d03920ac413e82110c26255c06581b90aa20904072826911ae078a024c04110aa00ac14d8041032e010402486ef0642253c4b180c71202014c29c82ef122a1fa44738373131a036c1398211087a0b6406e87188093010401580490082253c0208963120208440cb82b116b60a14001895d048208ec4ab42418562072406581b90aa2039420688d704ed084602082108477191c3614049808221540208901129e01240cbc92b00bb033441a40498a72258c1b9851d0d85010602080490476065c4eb8343057e017435841978fda275c2b081970772140a11dc049047601040638857048209e437789d70642240c4a3814d0b4a0cca13cc9d70a0613942a38285056a26643e58374848301243f6423b809207ee026823b12590136001866712bd012602080c706860124026824103f6178416484ce83f703b41a182bf099e07ec3b38561032e067421b80cf017a0dac2844241809a012402080c704f20ba4377832105de0904143898f0e0a185c346883d15822202120c34305520904023c41f008e26bc55d88db01ca11f424383a5077e0d94598859685d303b41a182e905fa107c32283970a8e13943c3827f0c1218cc31a8385052a142217ec2e906860e5433d854709ca145c4c086750bde1f6a174c34302e21e7c159c41f008e0a141cb89af1576236c053847d0c6a0e941df860909d20d9213cc27900910aa612582ef0642061c0a6898f0e0a1a3430a8a6b11ed09e622b8170845f118c34041f3883e28bc3e985b8809b0124020804d08c60b242b680f5819a1aca026c0490082031c07a86ef009a092c17783210cf6199c595825b069a1c1438386bd0d92053c30b8880829f096c272854700a614fc0a78b40809b03d402484630cce01320a7c1d902fa06a428c404d80820ad44cc856d0a42053c513804c829f010415a856d1332148437780c7029e1c6c57086b2829f0ad41778321049e072c0f9870502be23fa07ac0490082053c07a4227819a206207ac6670cf60acc231854709ca03d4113861710b503d613f81a30a1210cc21c80f50c11089e13c8328829f012402084630cce0ad44cc856d0e5a14840a7804c83e70ad412d8613069a23f4382815f80a62a2a026c04d10a5053e27981f3056a096c174815f00aa0c04418404d90a2053c41d4049809a010406380ed06860aa42b0822712461b7c0ce82c9029a19d451b822f0dde0c841a787050d1a185c4438acd0366237418b804901ed08be164819d04fe0a641808828844f185c11386cd05fe1b343098343057e01740a58940844f185c0e48227111609fc164822e844f184c0018561039203b414282bf032e089c237422f845e052a154c04d0082031c15486ef06420bbc17e88f512462b7c4244333961e0d3a17ec61705fa0bfe0a5888a85fb185430980030686026c4988943128209f415a855909ca1e7c1ba81bd0d890aa615482fd11ea248c4248053029a0bfc16f855915be0bcc4338829137a237217fc2b50e5a219c3f0819e85fb184c30b82fd1116223c160809b0a8e0bcc1d342fd85fe0bf404d42ff905a0ad418080b9160e1dec4b942a986320c9c15488f5124621244438053056a26a40a6872d01a6219c179824f15290aa619386130552222c44782c1081e052c179885a85530c6415482fd85d60bcc1fc42e9856a2b4a154c14b123612aa026c041018e03b415482e90cce013417ac00310a6184c519895485530ba42b082a885d3199c16fc2c105af185c44342c180060ace30b8890809b0ad4309804d124d0aa615f80af1596113a0f9c833056a1a42020c1f3008208ee066883683e707cc597804083e701040f9823a854f096c4708763132d05c630a817083e707cc02082f305d62c1c148c0cd017a033c27f4263817a))) (q (ReplayFast.packedGroup 6 0x27840028325025604bc04380990d85025e544809702fa068c4c585330b2213ea04cc05b01e21a34382835504b62a2443b8a47012e063c33386c4812f2c1c532408792f61d5c32a403b953609d44dc849d0b36190a01bc49708f5001602d8001000e27841698005006e28d43de87b500121bfa01bc05b0fde00dc3d483f30075013e54083df137100de000805b000e2784002803706aa1c14346803b853a03c201bca9b0d86090c14e80f10d6e25f45808877006e09d431f8583046e2d440d187db0c36131201bc9b9093a1902003ca890d86289401383f501922062000c05b000204ac0788a550d6e1a34290897d13121c141aa8a230c7e10b42f1836d09ea21dc0048a05141e2d42000c2d300b600042b98005000e184451a4007807600dc3de87b50fca2954290853713221f7a002c20714921d2a000c2d30632016c308832f0dee1be437e8723009e0b9c0008005000e1ef43da80b9019200241af404f93c2021c1aa8a0b0e761834381870506c22a0455889890d1a127431f80f7078613d402782d50a85021e544827f0486025c07b86b712fa262404c8b011536127451186830c1a18fc2bd80b90ae2021c2c181ef09a61052058c5370c41023624e8166810f216c077886e80cb1e441798a0c80bb004c005879a80b7182c014404992162012023c63106061942014c03d00ba00f4495803d0c26255c30b88930052000c4ae854f0a2a0e4c34b8b16807b00a401e8a1f00c9010613e8174807b031c0208029007a011c0768048808f010401e8029008e016c0438af280b703d4020403d80520104232803d018e03b402685ea80a325dc4e48208809b0ad4583827d13322a3402b81f480830134020865b05bd013601480510082013431c803d018e03b415a8b070cb62bd4579803100b2034402d89ff124a249c58f818910cd016e00188f080b30ad400b89d480a3016c02040478cba0106020802900ca11741a180470162275a023c1fb008300a403280c701da0d0c22e80410162011c3228393078a0334023c3430052019422e8041016200f406380ed008e0bbc377827f00a2154c1c980550c0617fc211851b027e03a40e0813b05c501561c9819880a300a4032845d00820d0c058867c808f031c014806508ba01041a180b100b20b5a020c02900ca00f406380ed0cce010417782f302d21bbc02380cd102e096c028861302160e4c1174051856a184c5798054808f199c020816900060bcc4338829163e0b5a020c02900ca117406380ed0082011c2a98393133208ba023c0290cce0194020808d008e0142046c55f15ea036426e83fb052a139a028c445011a2caa023c02900820334333803d160e19cc05e80cf01b6111402382b5132a03ac309805081d700740c7887081b709f415a803d06320c844d482a50dde23ac0884041808200a4333806508ba212449480db124e154c4cc82d681b7096c30d8a91110e19cc49240b1856a2a5a046c613111e26744a540658bd600f406380ed160e0ad413e8031151a05b430a889e80af0ad413e8a8d011a08f407589a8807b00a402b845d153200a402b80c701da019401e80498c8a0e4c33e403d868600f406380ed00920c4c0b083030c72193c034406580920c4c014805708ba26642a986b280af012418986e8809b036c424404980ae00a4024804d08ca2a62026c0290092287c02640498092015e01e802906861fb422e86b10f3e275a024c02900ae01241498af4809300a4058846500ae157c02480c701da299c0328293013904062af899880cb0e0448f83bb083217d45a68064816300a402b855f007a0bac063804d08ba02c4014804d15ea0ad416b40b193320162043c55303c9015e014803d068619d42b2805708ca26642f58029007a0d0c1498a4a80af031c01e8029068619d42b280571332275c1758059124a248c42481b510ce0c3c41440598c2e0bfa02bc02908ba1fb4026c03d05d6031c376814b0d4d012601e834303b500f632e803d005201241498af08093199c0268679009a012437785010052015c164871d01e9015e19082eb00ae096c1a6870313121a4c436830f105d015e40b830f107501360248343040a021a024c2eb0052199c2348301151220bc41b88330b3a09542ba8a91103620c42a98998808f184c4a5403d8cba00f437783210cce0104496882912520c3c1948866808300a4333804d0582126417a403d8606185c014846906022a64333883710520bd440d4029808e0124020803d018e03b41a180288093011c01e80490082015c4808639018e03b4495847300062574309861712ae224c13e8059129e16bc3b08847139a0f241f4878107da276c31884a700d1016642a8a09128900a6309861712ae224c0dc82b10051015e01e85148093011c020803d1256000c568404780ba00f6023803d00820b2432e813d02dd011e01e8041008e196c024805710520c4c06480b9004e1eda02bc34300060b04309827d12aa01640778057019501261a08aef00060b04309810112a9011e02d8040807b01040ac816f01620104081865b018e00f407680cd0cba01240238645072e151c27289f5050e20844c787050e0e185c35e86c91102053c448404788ae0ad4023856d072d012620f804912d2191427283968207010432d80c7008202c432e803d0396078c494892304b614fc20482a7029a) (q (ReplayFast.packedGroup 6 0x16c0008967008e193449e804f0cba196c4b0805b0002259c07e83191072031c2c1805b0002259c07e831901da225c18d88b514ea09fc086857b0416268400884830b82254c43b807b10b202cc0d7890513f2256a03dc2c91642209a027c05b107201ec02d800112ce011c325864d127a03f418c8427068603b4043827d015a216406988b500d20bb443b88650b5a170426f804f0021034e02d893d12ca0d1c1a2800112ce19342c180fd06320d0c2bd82e30416004424185c10b6a0f9c1f5895310ee08044b08677157a0614059860d055a24144ad80d308b20e4c1db8b44810f016c4b5407b80b601ec0008967008e193407e83191072021c063c29b04fa0ad458382a5004302e40b68020810f016c000840112ce196c4b0864d0b0603f418c8343112e0c6c471827f0af60b8c105801103d6120c2e0895310ee27f4028817d030a209c164885880f7016c4b2800112ce011c325864d0b0624f407e891d0fde0c6421380ed12d60a6c13e80ad10b202a40a08143029205341a48069129204b416980d700f6031a035c8390fe201ac4a9404780b624f4000896706320364023827d056a26a415280e501ba193c04340dd92ce03f453d865081b7259c08c8a7481b3016c41c834301b2134433b804700b62594000896701fa0c4c3ad8651092212a4008805b063224f4000896701fa09f418980ad10b21b8c21585d912fa24143c68a1681b3016c000896701fa02ee41c84bd06261942023c05b0002259c18c8897063622d453a8047023220e2054c57312c216bc2db895310ee14dc531407b946a1e4c11685d280e705dc00b8b4280d7068c05c802d00d5013e2108115091d008e299818503a9000618c805b0002008c30088b505de0c7418f831b112e013c0398964809f016c45a82ef00f60ad402d88b505de23b43f8891d0fde18e433389611072295c0278876814b02944ab402380020c6402d8023116a0bbc18e831f0636225c13e807380e6031c03d407380b622d417788ed123a1fbc07687970f1a02a4385898912c22a6c320849d017621dc0398a7e80ef0ac44ba4073916a0bbc31f85830c82124441c842700ee0d540a0802f10b209b40394077916a20e418782ef0c7e160c320849111da24743f78427048601cc42c8259005e00ec516895280e70c3c13e82b114be01dc03980e50ed902ee3aa82450e6a26e2054c7970f1a1c2c4c48a9b05aa02344dc82030e69008e00083190dde0c7418f831b00b61bbc177802300f729644a4402380b6225c13e8965056a23b43f8891d0fde1bbc17786391072295c43b807b10b2093c333802312c101ee44b896501720ad413e8a5f0041008e2cc8022809f166412a80238c7e26d4177863f0f461cf43d486e5029229f434d804f041a01ec011404f83e2013a052c1bd162d000602d891d00b60004179809990ee20e404bc009000f032413840018632016c0008141029a001c54480a90131008620a8ab300d5001e0108001069205340a4814304fe0b4c18c805b000e17f431986350fde25240088611146a225c11480c70f2e1e3436e8989012e18fc2cc859d12c2254c03889050a821682003c05b000e02ec0108001069205340a4827f0632016c17181eb11da252444b88390af6043406387970f1a1b944c48a9b0eaa02941e1869d004616642ce896112a6037442c80c90eda07fc0bc83150036034c03887bf1209031e31086e30a4203bc42c853d142e14dc2ae40bb8c220082052c49d01d1008602d80010282053401080a906320292054ca890c6618d44a488771072004400484af00ea04840548446814b2a2404cc87710720a3408684468043016c010831904fe225c41c8965056a0a9418080b9010f2c1c018816d0ed900860438001069205340a481430632016c191861d004100de0bc860880430a6c0e487ef05ce1a7c347868706f61d4434c84c7004218cc31a88ed129220e44b2893d00220c041ec866712c2166431f879d0f521e8c37286dd0eca008c0f582e1020e02940c183510a5614fc4a9895b15f62412010c7ef04fe001c47682e505c6041c0f58037004205fc0d582090d5a1b82035c0c90211008e1068209004601aa043c05b10b220e44b2830116bd01ee24e83e1085d00de0798a9b006e1e9a010c02115361d5405d864280431e743d480a50dca19fc106802304110006000807b06aa1c0c4c48b2500f60d54381874300b60084063407b81b60004111825304aa0084169805b01b2031c03d8099025e021a03dc7a90f4e0fcc3ae807b0252195206dc0010446016c19280db140e026654d809901d3167c32140db80020954010805b01b3126c063c94912c2199c4b2409984a61d543a940218002016c04c822306aa1cec381870512fa2624346863f0b3e16743aa8a9b11da03dc216872b00420e7c17b40998002016c04c83550c221c0c38289890d1a18fc54d82d311da03cc37e81f9065d026600082d300b6094c1278611012e1ea41f9807b03f228d204bc63f10b2225c41c859d01ba254a003c30110710006544827f06320004110822306460d54381870513a61a3404c800713c21b0c4bd8a6b012e0ad44d48b07054a12ac053803102da2ad40e1409790b6206c44580970012199c502409986aa1c0c4c4873b1446183431f85210b060324505836d09ea2914002c9f714261312000c001000e) (ReplayFast.packedGroup 6 0x270c320883f093622fa03dc615114d01ae2ce86a880af0ad413e80571519019648787fc80a700a44978001102901463b2830480470944011404f805221cc32f885e808f231442f8185108100fe03288cd10be0bc444c402584fa0abc1524021819a24a2000c02105d6000402d8343004a22d417782ed12ce21dc41c80fd008e187c029894910ca0534027827d00a2216403587970e160d4c02d8021004a22d417789671072013c028885904920964029894901fa0d0c176887705d6011c30f88650922053413e806b0f2a1d7426d878d12fa1e5c1f9830709520044093803e80d703f4310853700d5014e023805b0042009445a82ef12ce20e4000842701da1344258812d009e014442c8069028207b2027c05b0826011e02d8021004a22d4177896701fa20e43f8800101da2594029865b0802258442c814d03ae096c48283530e06274c046805b0042009445a82ef12ce20e4029885901fa100400082eb0cb625840eb890505da21dc07688970c3a186c49e895b08ba154c1c980550c061084557898107fa026a012c05b1072016c026805b008e259c03d805110b2277c027861f00420bac0008343049e00944a4814d132e07b43828961134a1d6c310860f142e1b8c29b893d120a254c2ec85f311a9009602d804712ce01ec0288859009e1344096853d049e277c05d85830c421e4c36485ed080a1e5c36e878d12fa00040f681490286050430f802105d602e40038127004a093c043816b004500964b384d10962014442c89df04fe109c07689530906271c274801108ea10ac4b4842d093e10842428749094611c4389839b004901ee02d8413009d011e02d80470041013e02d87f1000203b44b2804f01fa014c32e88591292053432d896104b6075c1a989050e06274c03d808d812202aa03dc05b129221644b0800103ae241401082eb01da225c30d861d12b624f42a9839308ba015409f860313422abc55c8b04809f016c0108967008f0bcc026403f963a016c07e802105d615c42d6832b073900ee2488a9e8043016c02388590076259c07e8021000201ec4b0860f0dc624f401f8949029a02a41a78705134a20e450b8313120a1d6c32885d90be500fe02d80210002011c42c807b007e2582023c05b0076259c0468051107100fe02d803b0cc2259a01dc05b007e216401d804712a500ee010805b11da24743f780010a6e18843cb878d0e1626241a7834d0e96050c124803a808f013c1cd805b0002008401f885900f6258402389490ab60df2027c05b0002008401f885900f6258441c88ed123a1fbc2138905142e1e5c3c6870b13120d3c1a6874b033e050c121824910ee00ec18780c912a616cc0d180b9051e1c3c3b6403f80b6008441c86390fe200041a1808d04fa0ac4027830f060221dc30786e3127a1d1406580ef0372039c072833f1642030c01f85b104662a1c0f0403f80b6008441c808d009e18e447687f1123a0d0c21e809712a6183401f409786020ac413e82390f65023602d84130041013604b88768043016c0108949015a258402688590ffe24140a68001069e1c0c4e989650fe203b4046896701fa02bc048883901570ad413e831301722c1c020816d0155024615a827d10b2258457a8af312a6256c048887713e627b40d080590ed902be02d808d12ce03f40108949015a258402688590ffe24140a68001069e259407688970c3618744ad893d117a154c1c9845d12a61a2443b8311107201543018b0513022abc2d6809b805a1942046c05b0002008404d8948809b016c01080ad12ca01344b3883900a70b241898562809b0d0c31c86748043016c26889650802016c056896100a6216412d8021127a259400080ed024a1c0c38289890c3a225c15a808d120a11a4339804d12a616444bc408d8a7e057a029c05b12ca008449e80ed0c3a225c057844e8043016c4b2845b09a202b44b088ed123a1fbc00080ed00a60ad44cc84010a420084046885904b6049438187051312057c4828673016502360e480af0b121b6406384c080a7134402d80ad12c22594476891d0fde000444b84010042034c42c81250e061c144c4868d0d7a023416a8a9b0e42014c482867d15f602ce349895280a7096c02d891d0fde14fc02980b303b1034e22d82c915322b2c2c48587120a1b64063c9530a4a256a059c1ad14fa29aa056c05b12ca016c3338949008e196c4b3402180021dac3b2870b0f46008201fc04700020dcc29a8621131a1e3c3cb878d0f2a127438589890d960d3c13a81490e561c9c38b8731007e10441d040918a56210a043c5950165015e02b81c280ef09f403b407f93a2281203dc25b0a7a0242010c34f069a050c01040478002026a010c08d1536080a000c08700420bac023843d00b6000441c896701fa0c64063896701fa1fc418c8427112e0c6c45a810d14ea09fc03f82e312d205e4064836a80a30c4c027402180b620e40438047087a00044b380fd015a1934200865b12c220e418c80ed00a222d418d889704fa0ad45838021008101462c18a7504fe0b8c105810d021e07ac03d801110b2120c2e0825b12a621dc0c28050815b016c0008967008e021c21e80fd0fe20c6421380ed0626194425980db095222d4008831b112e09f415a8b07008202e4018807307a5021e023805b0c1e2592027c27d056202e45908298808f)))) (q (q (ReplayFast.packedGroup 6 0x5d6245848d0c1102b608d821f03da087200cc0b901921e24140818f061e109c2c181f9118200641e480ad02ea23140fd82fb119907ee2c8803f03e905d63c4842702ea1c32056c11f090211fc01b821c8033160c05c80c90f120a040c7830f084e080c10388c9015a23342c888c50e1a00640fd81ff07d2006a103c5df040d07e60fc8207807e0802101c4e901ee01f4277899f003507e62c180b901921e240c785df015a23342c888c50e1a07e41f48175871205d4100c771119507e6274828103f21d040fdc4e900120a040c7830f0032083c0ff811304010066187801883f3063c3868a1305020c3c0fd81f9003300640f741f989d2002410781f903fe080600d8785133e07b409041ff956e07f4118821d00de09ea0fdc5ff0792121c1c483ab076211220fcc48d022502b642080b901921e24004818f061e030401686510c5a18bc05683c103de267c0f6c20f013e07b20fac60f1195010606081f303d60c3c05c80c90f12009c4658077008107ce060800100b620520f6c1f7012507ae3fb800110bd05960b2881a82d705ac0a481b7004907960f287331229079630f81e5123207b448381eb09360de44bd875683e3039c31541eb922a06bc0f541ed819a20920f2c91d03ca016c45d41eb917600a448e41e58e66197c48a4089859a02220f1c2f31395002e15c800a83b7134433a416389a2058a0ecc4d10971075e26884b483ab134423741cb89a2106a0e2c4d1096d00e6271803882ab055401c41c3899600e20e0c4a5007106f62668038837712bc01c415b82b600e20dcc66d007106d63338038835f19ac01c41ad88b600e20d1c463007105760ae80388333199401c418781fa0362048c4690071001606b81290aee0012044c0910111060e07e8198807300e43bb894482ff0b0c4e740c788da271201cc17f0072061c491800111d100e60c38923000200e449f88c3058e060a01cc1ad030e248c00088c30072068c47288a1031221ac41682c715aa02e444280c68347061c49180010806230a01cc1a3030e248c00088c3058e228401c88f9024e1a9a0d6c18712460004461884d105a0c2c2dd41a38346230c3bb8029080225120d5c18515b5068e3bb89450cbe251a0cfcb4f14e1060e3bd86c482ff2434404417980be0412048c09100be05220bbc2cd06ae1dd40b7403989b200e2063c26b05021b12005c00b018d05d600583828273002c09c41578016055a0b7c00b07fd05ae00583ee82d3002c598410f8016043a0b3c00b06c90586005836a82bf002c1e8415980160f4a0a7c00b06d1052e00583c68293002c19b414780160992049c00b0125050e05d80f30a11010e3348623025100563b9879b000203343db401387661132005c0150016004c021876c80fb143c03e40038b9a000a02bc50f00ad0246048800280b3143c02c40cb8196000a077c0ef000504fe2c38002827b2604001413b828e000a09cc267000504de1f28002826b128400141318a1e0712097c35b0005012e0258002825b2b8c001412b875a000a094cb050005049e5798002824b176400141198ada000a088caaf0005043e1ee8002821b1f6c001410b8c76000a084ca410005041e0dd8002820706f400140fd8726000a07bc4ed000503d60dc800281e7151c00140f18aaa000a074c5570005039e2a9800281bb152400140db8a3e000a06cc51b0005035e28b80028177139400140af8a1e0e62045c50f0ad502264b7800281031514001405d830a02ea021c6170085011624880ae80871f0404580890102011400a800b0086004c0e68b33166e0174157878900022bdc4e040d3826a1322063c06301c6031c4ee8156818f117c55440c385e22c92036c2990c0a01b205dc4d915b502ce4e983048007000c447861712b502be060802e815b18e439c4095839e1df2001c131015a08d4493800312820d0c11a8927056a02bc32f8669130a256404a84c503921dec4a585230b220f6a001c66b0cce256c463800312a902be056830b106102b64638831019a03044938001101902ae4e98ac4815300fc4654097891204e2048c5510512260a043c3d7003604dc196836506d210ea02ac5ad0ba90106308887a807f17ec40f825d1376232448789c31142196c42f803f05d6207c043805510f60ad4583883f115a032445f87890122126c0b688c500d6010452588b8810f207c1758027019222b43c44055819a2104487829b10be22fc24d861d1182021c462859d00d618f445c87a308ba15943b28aed0a4e0db4463839300a9021e45f85590192024405c8789052a284c5ae83ae807f00fc04b887a807f20fc01f885f010e026e180881e812f232401f885f1386228414d8097118a27a43d1881f0602033445f807b1182026c01380c90f91026e487849b0eca217c462859d1082149c5648aed118e22e41b6854d0726117402ac3b500aa17c45614097907e232401f88a1138622fc24d8641103e1e8c18080c90e7a024405c8789052a29b41d7409181721dec3c4408d8d42248201fc5fb007e217c41f80879386232445089bb0cb622fc24d807b103e230415a8b070172292c01888b900d61e243bd88c4807f17ec464865b062e2cb4464865b056a0c5c4e188a11376109c24d807b007e23043d18a4b0e7a22e4043896d1189021e2ac8297017203243c484e90fcd00fe464865b007e) (q (ReplayFast.packedGroup 6 0x440f40cb8c3e032c014834b0c3e06bc0658029001220e2065c1af121e187c05a883f010d01c60148070810f014c45f404f810e013a03ac075009d01be037804e818f2b54027400d840a0032023c205008d01de03b804e817f19c4027409b82a6013a046c20505b901ee10281a680d716f402740598342013a02bc30f009d00763c5895d1252257c05e896101360b1c00e88330616074a00ec95d058e00a4010894d0c2e2244035807b11fe0234073804f0612007456a824d0342015c02c80ea80f7266403588ff08ba01ec49b406b80d6085a046c94d09360084429806b154e23fc31e808d01cd02f63c5895d035e026a00ec309058a02dc0628ad5003901fe126804e804320cc01088c9061601fc16188c9004303044078001004102d6004881e816309445aa40af8b2a22da056c1a501ba293a051c49b0b221f42050c9f3009d027e029802903bd026e4b08029007d025e00088068127208c29f8832811f0004405408b81ee0582041c1850a7209442048082810f0c241638ad5035e022c05e80870342052c0af80cd03b1021e05e8427037e021a045c30915aa022a043c0cf086a021a045c1c5017203240a5815f03ad0226218862301760e1c02180d702d215f43e940058176001203cc0f300f101ae24d806a810b288c41a81af1446021441b8835059e022441c86130c2a03c43ac882a811320bc2c887fb1051021632f88348107165443f8ae4809f21dc305804f10b6185c43b40798176035c094813d0aee0432031c46503e1013e03c808310e621dc15d861510d2013c4318613024d013e0318871009e21d4042846b0a5a21b2042c873035e01e603c80ed03d6020e113886680f326cc3fb404f809e21da031c8730cd221dc014885e80c3018c03088d680c72c5c031885502fe0c2c41a4061817220d2012c0f501d2009415b8339029205bc0304063919600a44b2405f80522a0a020c27d0195002e042805f0016010404480b7137d00d624d86b88017022404182bd00c6002c2b4838b018e11b4057803480bf072404480b711ad010615e804101c6277402f89e302ae023c08240418082022c07c8078811703ec0204079808203840b78089057a01e40a4829706b901e6045809301820104070816f011200c406f839b032a062c0a581cb00f20282043c15902be052c0ec8086812719a4044804101be1ec2045c2bd008203840b780930546079c0dc80890062010406f839b010606bc3cc818d0115024e04482bd006203840b780df02fa020c0dc835d033206bc4ae82eb12c61e644f7818d129d017e04482bd03ba017c0a482aa80830af44f186eb008218543ea408f88c2200a044c0830112023c0d981b704fa055c04986191221024e15e80e302f205aa047c2bd02ee078402f814901f60aaa044c085057a02240a4835700be07840f481b30c46200a044c0ff04fa29a2042c60d01070af407a8139010a078402f8082810b04e404480f5057a020c042827d016e062c0cd8a4302b205842ee8134810709f408740818a0a0be404d407d8176141a03acad504c501c6038887680e71dec00340718c3e01c40ef805280e30b2c351806f816e031456a876c807300e42ef8abf00020156060881480970d2c41c8a83102a0004467830b0586158a020c0bf016a1db201ec0ab0f1900ee04881ad0729004630580110162254a008c03d0c1600ec05d80810c1e2ab450b893d04fa241408480fd024a01c4081801103f211441d4876c807b182c04789608077187c1304039819a24ba01bc001157d00b616888410c3e00f200dc1e501a9006618682da801302e406480c103d60c3c0f98789031e0a040208299017203243c4818f0182109c00c8055005a23343fd830f017203243c4818f01821ff4004884100320154213802d119a00dc10388c90076232c583828100fa00e4101801b03fa07fc10d401b80120c3c00d81ef00ea020a01cc009013e012c00d83f107ce048404b86270071012e1e581fd09de15e42bb817b00e606b410c806f0426041c0258093083a06f401c409f842a020e1078113024101f64208427023e06ec57381fd09de064410e821902f623142bc8577048606a409881511172012c039403b884e14f4310802f00761e3202ac037003202e40648789031e0c3c03e8207015a015408b407d823600dc00c8841017203243c48281031e0c3c0aa815b012607dc0c88219118a090c0a388c9010614cc07b88c9119e186c2e8887b0bce09743bf80a3119500de00c80b901921e24140818f061e03040f688c1084201f408e811b022a00dc0e1815502b6123c04985fd03ee020c0a38218806f045408d811d08420f541e487fd028218bc247813302c6027c01b82188283050446687710936232c01f85df015a2c6431e85c306da1e9c27485090c522a8a03ec1ed003202e40648789031e0304213807d005a045e3fd88cc805b0024016818280fb210405c80c90f12002406081c1030601f42ef803f005e232a03ec8c10386070421083d5079202e40648789031e0c3c0ba85fd09d203dc03e848f0b86045a0c1c63900d105d646080b901921e2414081c3038210841e48009031e0c3c060802f119605d458381ad024221ec01c806f0c36060c20e4083823605540ad809303ee020a0f6c1f5017203243c4818f061e2c1c0f641f9890a0a820f6c61d10f5) (ReplayFast.packedGroup 6 0x3c01f8213056a2c1c57a817d006a2312008c2eb0036002401f8011119a166452980208037003c048801b1532210200dc479001e0244004803f0312186c462810110f5003e30984790c26002400d803f002a2ba4466800f0b32025200dc0690c2600fc45c852900ca002448784270f8e21040168561033a11e4574806d0812233417585990936008423b87a30f4e091c12b873d0eba2bac54785cb028a006a034c613117200fc462847908d622aa01dc0f308f200ec4cc85f680cf02ec079801501b2035c088823f0bba15dc50940638a6602ba02fc5330161016605d80ac805b0b24016405585f20a2a029c27d01dd000e1a1800300a603040474053819a2492027c0a50661013655387fa808b185c0034037861a18140458031053100be3058006801f22e400788cc8027093c04688c8801f004c46440058052232a000c001059600b2000c0011082187c0174001800e01444248015001e002430f8001006e1bbc00282810ef60a64427817d0cbe215c1788044800b0134002803910f10016026800500110136000826b05061d7c025c0c9000501164f783bd108a049c3ee403780020a2c01880370ebe00e605c8002806f01444248001051605f40b9816d0ef6213c51d883d002a003c32f81af10ae00d4235861d025e21140c3884a805b0ad4163802d000d00060008170805f00a40034001802e21040008a028043126c32140178616000a009c2510b320132003c04f00a6233c0108013008a001a009c053113a233a008c3130005001e001895300a6001c467804f00962164008829b019a24bc01b803900262582008caad009d001e467804f0022000c55682af0142001a008c96700aa014401e892f009e012c42c80110f1a205400b89610b22073c04c804f00962164017815d0005015624889670006013c025885900221e344c48059002e015202cc06712c1014e028892f00022a12027ca8512ca03b4027809f08f1013e076804f013e233a028c0cd0005013e4b282c70012012c42c801512c20944001830b00e6254c0c285330b2a0334003892f05020a640b9816d0cbe097c4b38905039e00d40f8877d15fa04aa026c53f154900de4b380110f1a2624157827d006e254c04d803d102a005c4b080c3116a0be4022c073000500f60608002806f259c00882af0a6e00f437d803712c2005c0378814806f259c0088537007a109c2ef85910006259c008878d1312187c026866f02ba011431e401384a2165429b80510c1a1dfc2f386210b2a06143cb878d0dba274c01182250b1a060406981b0800b00c403d40038006288c41a4003800620dc30f865f009d000e001882f00a600dc08c803b002a20cc00485990026205c12886391072076c002882904de1e9430a86c910562bd441180931549001608c80f3002a027400280788077005404881a3007604ea029c6131071000e00a88330012004c40b8003031220e2001c61f009e014c3f980031046005441981af08d628aa029c015106600dc029882300c607c441480a30121014e00988170012061400a88330a66094457280ab0da900160448004806f187c41c8029058e207a009c0530026005404288328027014c0d788d100a60d0c0ce805f1052016400980371039017e02982cf0ac21d6437540599072067424d86410f461cf4309814306da2792029c61f009f207c0148838806f020414540178bbe00544b28017009e1e344be834b006e296c4b3404f8096004442c4021855e2ab200bc839019a24bc00081b9119d00562ef861f002e00fc01488390bbe005c01f80150c3e03340294017858e177c00b8669007d005e00480150c3e00a440a81b50cb6259c02985a3120a053430f80290096216451881e2802b187c2ef866900be00fa009c2f10011003e0108852801301d400482cb058e187c02980b5010d002603a861f0012003c02980151676004a00ac075001200545498886802b00240b2865f00ea19a400e86fb018e013c00780cb04fa01fc03b809b00b200543d080a713f60d64034401581462d42009c87b110e00043fc400f81da003c32f801300c9003e060883700120304076800f00ca206c06080ed00ea032c57f8a591051004e30f805e801f002406281cd016e01d406583430df6035404d8013018e05f448980df0edd0026004800f00e20192007c00f00121bec06381d113621bec0638a28801f002406480c50fe5002603a80170002002401f865f0025002600b8001002a0024064881f00d6032c00b80150012003c32f80a30de901ae00a8009002e01ac0078b5080d7000402c806b01aa037414c406b80660164065800f0c0a142c2c1806b0ff61bd200bc075002a00240648828802b01d405c8829002a000414180ed002e023c06e85ce802f0054141801701362d4200ac0cb000202e41418075002a02fc31c849b0026033c06a817d0d72049c46f40bf800202e440f80170cbe1bd200ac0010172005446940579172197c48140158196000405c80750c72004c2358822802700fc334801c801303b414d80750196034402b80c711ba00540b38367029e00244b8865f0f42187424d87830026188c22e80bf0e9a071c3b740df893611ac2c8874d0c7a000c3d187651151037602b881e80eb0a4421380dd058e1bec0df807481bb01c441f40d58df609aa038c61f00e1023e04788c4819f))) (q (ReplayFast.packedGroup 5 0xaa004c009162d00561b3813c80030164000401381760002008c06d0001003e0798000801b1dec000400b834a0002004c193000100160ce800180020024003805b040200bc00282af00021bec0638b16800b00ac00340038052003a000c0070c16001c014800f002206bc028800300020014009800d08d6002c024400d800600040028533002600342ca88f504de1e8c3b28ac48027001c014800f002206bc002800300020064204801500c5002e00280830005000600880070052003c0d780510026000400880070052003c163800d000a000c00e846b008a221c005801b027e03c4029804101ea07541ab80e5122e0a7a00ec0050026003400185950ff623d2009c0070002004c00840198022001c014800d00ad0046028800d120200142ef8007000624ac03081c9031206ac2b787650efe017c2e486171126042c58b400d800e00a40078019035e001c014800f001a0014001806103122d9c377801d008a013c008401d800e00a400782af0055006600c8005000e0034014800f000600740e4818916ce1bbc02a8039009601ec045816d025a172400f805e803b001c014800f0002006c01286170021006e30980068033014400180050b2a00343fd892a801b001c014800f000a003400c8001058e000c0c481270cbe293200cc007002700a400782c7002e274437a80070052197c007400d800600140038029001e258c00981c9031200f4022801100320abc0068b17006e04dc08180fd01b6172402f801581661df2009c01700020b0c0094005800a006c05e4005803606e400380150c16001200dc02f0036001c01480210c72014400e40219386257200dc015032e006c001859d0ff5006e00380290152198c00d401f8a6602ac3be401b92c600544af401393a22c5a005c8490016221a008c165058e224a000c00110a9003e00788ca8007000c017894e8007000c46281af00a224940088951002a013400440118006197c462400f9136003c008872511462332007c013001e00ea009c01105260bac0078725119a004c45c81f114b20242009c03f118a004417581228023003c004890f007e004c15a8b070022231400d8027026e2104093805d1171006e018807b0f12029c0204011802600445834013803e004c462801183260042009c01f02fa006c009401f8036002401088c5008e004e007803f00ca21040048015002616540cf88b901ce007c01180f70021008e06c80d703521724011886100bd007e01f8065001200540098595033e22e4007801e8043003c21380f300fa050c1f580330712019c00fc0fd003d006e0138011809622ca007c9390c262ba446680110036) (q (ReplayFast.packedGroup 2 0x3c4cc82b50026005c583800d0072002c00c40018012187c00080030012003c0288013002e0b1c00680110072001400580148003002430f80010007000c0034001801200040078013002e0b1c006862b007200660ac83670085002601780511256006c00c802f002e002416d401b812e232a00cc007005e) (ReplayFast.packedGroup 0 0x386130012187c00080030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444830 : (runProg 6 (evenMask 217) (s2444830,get4 s2444830 0) p2444830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h122 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3948,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z319 71),Z4038,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2310 101),Z3322⟩,⟨⟨Z581,Z4111,Z581,Z581⟩,(R u90 Z1532 90),Z2568,Z3614⟩,⟨Z868,Z1752,Z2748,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3967 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u121 Z2102 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,Z1375,Z2356,Z3384⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,Z1557,Z2647,Z3656⟩,⟨(R u90 Z907 90),(R Z1839 u44 44),Z2778,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2203,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4071,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1430,Z2388,Z3443⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,(R Z1604 u127 127),Z2667,Z3713⟩,⟨Z964,(R u37 Z1885 37),Z2799,Z3906⟩⟩,⟨⟨⟨Z186,Z4004,Z186,Z186⟩,Z1209,Z2259,(R u128 Z3304 128)⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,Z1494,(R u128 Z2480 128),Z3527⟩,⟨⟨Z807,(R Z4164 u127 127),Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),Z2688,Z3764⟩,⟨Z1017,(R u37 Z1912 37),Z2866,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1098,Z2028,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3331⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4115,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u90 Z1537 90),(R Z2591 u122 122),Z3618⟩,⟨Z891,Z1760,Z2757,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3971 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u7 Z1146 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3098⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4058,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R Z1391 u123 123),Z2365,Z3390⟩,⟨⟨(R u7 Z716 7),Z4136,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1562,Z2653,Z3663⟩,⟨Z917,Z1846,Z2784,Z3879⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z1187,(R Z2217 u123 123),(R u128 Z3188 128)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4075,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u90 Z1435 90),Z2408,Z3477⟩,⟨⟨Z775,(R Z4152 u127 127),Z775,Z775⟩,Z1614,Z2676,Z3745⟩,⟨Z970,(R u101 Z1891 101),Z2806,Z3910⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,Z1215,Z2266,(R u128 Z3308 128)⟩,⟨⟨Z540,Z4098,Z540,Z540⟩,Z1498,(R u121 Z2523 121),Z3574⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),Z2693,Z3782⟩,⟨Z1022,(R u101 Z1936 101),(R Z2883 u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1112,Z2035,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u71 Z332 71),Z4046,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 (R u74 Z1322 74) 90),Z2329,Z3337⟩,⟨⟨(R Z647 u69 69),Z4123,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1544 90),Z2613,Z3633⟩,⟨Z897,Z1791,Z2764,Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3975 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1161 71),Z2145,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z430 65),Z4062,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u90 Z1422 90),Z2371,Z3424⟩,⟨⟨(R u71 Z739 71),Z4140,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1580,Z2659,Z3689⟩,⟨Z943,Z1858,Z2791,Z3886⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,Z1195,(R Z2222 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R u74 Z488 74),Z4079,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1445,Z2435,Z3501⟩,⟨⟨(R Z780 u14 14),Z4156,(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1630 u64 64),Z2680,Z3754⟩,⟨Z989,(R u101 Z1898 101),Z2811,Z3916⟩⟩,⟨⟨⟨Z288,Z4013,Z288,Z288⟩,Z1223,Z2273,(R u128 (R Z3312 u127 127) 128)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4103,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1509,Z2537,Z3598⟩,⟨(R u65 Z845 65),Z1724,Z2700,Z3810⟩,⟨Z1032,(R u101 Z1941 101),(R u128 Z2893 128),(R Z3938 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3961 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1123,Z2056,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u7 Z343 7),Z4050,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u90 Z1336 90) u122 122),Z2340,Z3372⟩,⟨⟨(R u74 Z685 74),Z4128,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1553,(R Z2642 u123 123),Z3651⟩,⟨Z903,Z1817,Z2768,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3979 u14 14) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),(R u74 Z2161 74),Z3158⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4067,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1426,Z2379,Z3434⟩,⟨⟨(R u71 Z746 71),Z4144,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1585,Z2663,Z3707⟩,⟨Z952,Z1867,Z2795,Z3899⟩⟩,⟨⟨⟨Z179,(R Z3998 u127 127),Z179,Z179⟩,Z1199,Z2254,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z499,Z4085,Z499,Z499⟩,(R (R Z1470 u25 25) u61 61),(R (R Z2460 u44 44) u64 64),Z3512⟩,⟨⟨Z796,Z4160,Z796,Z796⟩,(R u128 Z1642 128),Z2684,Z3760⟩,⟨(R Z995 u28 28),Z1905,Z2833,Z3922⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,(R u37 Z2285 37),Z3317⟩,⟨⟨(R u74 Z573 74),Z4107,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u90 Z1527 90),(R (R Z2562 u49 49) u58 58),Z3610⟩,⟨(R u65 Z856 65),Z1735,(R u101 Z2734 101),Z3825⟩,⟨Z1051,(R u37 (R u7 Z1973 7) 37),(R u128 Z2903 128),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3950,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2311 101),Z3324⟩,⟨⟨(R u74 Z587 74),Z4112,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u90 Z1533 90),Z2574,Z3615⟩,⟨Z876,Z1754,Z2753,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3968 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1137 7),(R u121 Z2106 121),(R u128 Z3095 128)⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1384,Z2358,Z3385⟩,⟨⟨(R u7 Z707 7),Z4133,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1558,Z2648,Z3658⟩,⟨(R u90 Z908 90),(R Z1842 u44 44),Z2780,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,Z2205,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u74 Z479 74),Z4072,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u90 Z1431 90),Z2392,Z3469⟩,⟨⟨Z764,Z4149,Z764,Z764⟩,Z1606,Z2670,Z3715⟩,⟨Z966,(R u37 (R Z1888 u5 5) 37),Z2800,Z3907⟩⟩,⟨⟨⟨Z187,Z4005,Z187,Z187⟩,Z1210,Z2261,(R u128 Z3305 128)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,Z1495,Z2483,Z3528⟩,⟨⟨Z809,Z4165,Z809,Z809⟩,(R u37 (R u1 Z1672 1) 37),Z2689,Z3776⟩,⟨Z1018,(R u37 Z1913 37),Z2872,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1099,Z2031,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z328 71),Z4043,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1279 121),(R u101 Z2320 101),Z3333⟩,⟨⟨Z628,Z4117,Z628,Z628⟩,(R u90 Z1538 90),(R Z2592 u122 122),Z3619⟩,⟨(R u90 Z892 90),Z1761,Z2758,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3972 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1148 7),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4059,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R Z1392 u123 123),Z2366,Z3401⟩,⟨⟨(R u7 Z722 7),Z4137,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1563,Z2654,Z3665⟩,⟨Z919,Z1847,Z2786,Z3880⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,Z1189,(R Z2219 u123 123),(R u128 Z3198 128)⟩,⟨⟨(R u74 Z484 74),Z4076,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u90 Z1436 90),Z2409,Z3479⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,(R Z1627 u28 28),Z2677,Z3746⟩,⟨Z980,(R u101 Z1892 101),Z2807,Z3912⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4010,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1220,Z2268,(R u128 Z3309 128)⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,Z1500,(R u121 Z2525 121),Z3577⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 (R u65 Z1704 65) 101),Z2694,Z3783⟩,⟨Z1023,(R u101 Z1937 101),(R Z2884 u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1115,Z2048,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4047,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 (R u74 Z1326 74) 90),Z2330,Z3339⟩,⟨⟨(R Z651 u69 69),Z4125,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1545 90),Z2630,Z3635⟩,⟨(R u90 Z899 90),Z1799,Z2765,Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3976 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1163 71),(R u74 Z2152 74),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z431 65),Z4063,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 Z1423 90),Z2375,Z3427⟩,⟨⟨(R u71 Z740 71),Z4141,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1581,Z2660,Z3690⟩,⟨Z945,Z1859,Z2792,Z3896⟩⟩,⟨⟨⟨Z161,Z3995,Z161,Z161⟩,Z1196,Z2250,(R u59 Z3229 59)⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1447,Z2450,Z3506⟩,⟨⟨(R Z782 u14 14),(R Z4157 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R Z1631 u28 28) u64 64),Z2681,Z3756⟩,⟨(R Z991 u28 28),(R u101 Z1899 101),Z2815,Z3919⟩⟩,⟨⟨⟨Z290,Z4014,Z290,Z290⟩,Z1224,Z2275,(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4104,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1515,Z2541,Z3599⟩,⟨(R u65 Z847 65),Z1726,(R u37 Z2716 37),Z3818⟩,⟨Z1041,Z1957,(R u128 Z2894 128),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3963 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1124,Z2058,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u71 Z361 71),Z4051,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1341,Z2341,Z3373⟩,⟨⟨(R u74 Z689 74),Z4129,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1554,(R Z2644 u123 123),Z3652⟩,⟨(R u90 Z904 90),Z1818,Z2770,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),(R Z2164 u122 122),Z3178⟩,⟨⟨(R u74 Z473 74),Z4068,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1427,Z2381,Z3436⟩,⟨⟨(R u71 Z748 71),Z4145,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1590,Z2664,Z3708⟩,⟨Z956,Z1868,Z2796,Z3900⟩⟩,⟨⟨⟨Z180,Z4000,Z180,Z180⟩,Z1200,Z2255,(R u128 Z3301 128)⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,(R (R Z1472 u25 25) u61 61),(R (R Z2461 u44 44) u64 64),Z3514⟩,⟨⟨Z799,(R Z4161 u127 127),Z799,Z799⟩,(R u128 Z1651 128),Z2685,Z3761⟩,⟨(R Z996 u28 28),(R u37 Z1906 37),Z2839,Z3924⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4035,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1233,(R (R Z2299 u41 41) u61 61),Z3318⟩,⟨⟨(R u74 Z574 74),Z4108,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1528,(R (R Z2563 u49 49) u58 58),Z3611⟩,⟨Z859,Z1749,(R u101 Z2736 101),Z3826⟩,⟨Z1054,(R u37 (R u7 Z1974 7) 37),Z2908,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,Z2011,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3327⟩,⟨⟨Z597,(R Z4113 u127 127),Z597,Z597⟩,Z1534,(R Z2588 u122 122),Z3616⟩,⟨Z877,Z1755,Z2754,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3969 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1139 7),Z2112,(R u128 Z3096 128)⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z4056,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,(R Z1389 u123 123),Z2359,Z3386⟩,⟨⟨(R u7 Z710 7),Z4134,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1559,Z2650,Z3660⟩,⟨(R u90 Z910 90),(R Z1843 u44 44),Z2781,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,Z2211,(R u128 Z3186 128)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4073,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u90 Z1432 90),Z2404,Z3470⟩,⟨⟨Z765,Z4150,Z765,Z765⟩,Z1608,Z2674,Z3739⟩,⟨Z968,(R u101 Z1889 101),Z2802,Z3908⟩⟩,⟨⟨⟨Z188,Z4007,Z188,Z188⟩,Z1212,Z2263,(R u128 Z3306 128)⟩,⟨⟨Z535,Z4096,Z535,Z535⟩,Z1496,(R u121 Z2516 121),Z3534⟩,⟨⟨Z810,(R Z4166 u127 127),Z810,Z810⟩,(R u101 (R u65 Z1692 65) 101),Z2690,Z3778⟩,⟨Z1020,(R u101 Z1932 101),(R Z2880 u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1100,Z2033,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3335⟩,⟨⟨Z631,Z4119,Z631,Z631⟩,(R u90 Z1539 90),(R Z2593 u122 122),Z3620⟩,⟨Z894,Z1763,Z2760,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3973 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1149 7),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4060,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1393 u123 123),Z2367,Z3403⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1578,Z2656,Z3666⟩,⟨Z922,Z1852,Z2788,Z3881⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,Z1191,(R Z2220 u123 123),(R u128 Z3199 128)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4077,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1437,Z2415,Z3485⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,(R (R Z1628 u28 28) u64 64),Z2678,Z3750⟩,⟨Z982,(R u101 Z1895 101),Z2808,Z3913⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4011,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1221,Z2269,(R u128 Z3310 128)⟩,⟨⟨Z546,(R Z4101 u127 127),Z546,Z546⟩,Z1502,(R u121 Z2529 121),Z3578⟩,⟨(R u65 Z840 65),Z1712,Z2696,Z3795⟩,⟨Z1025,(R u101 Z1938 101),(R Z2885 u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1118,Z2054,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u90 (R u74 Z1328 74) 90),Z2332,Z3341⟩,⟨⟨(R u74 Z679 74),Z4126,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1546,Z2632,Z3641⟩,⟨(R u90 Z901 90),Z1813,Z2766,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3977 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),(R u74 Z2156 74),(R u121 Z3150 121)⟩,⟨⟨(R u74 Z467 74),(R Z4064 u127 127),(R u74 Z467 74),(R u74 Z467 74)⟩,(R u90 Z1424 90),Z2376,Z3432⟩,⟨⟨(R u71 Z742 71),Z4142,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1582,Z2661,Z3691⟩,⟨Z947,Z1865,Z2793,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z163,Z3996,Z163,Z163⟩,Z1197,Z2251,(R u59 Z3230 59)⟩,⟨⟨Z494,Z4083,Z494,Z494⟩,Z1455,(R (R Z2456 u44 44) u64 64),Z3509⟩,⟨⟨Z788,Z4158,Z788,Z788⟩,(R (R Z1632 u28 28) u64 64),Z2682,Z3758⟩,⟨(R Z992 u28 28),(R u101 Z1901 101),Z2831,Z3920⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,Z1225,Z2276,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4105,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1525 u14 14) u26 26),Z2553,Z3604⟩,⟨(R u65 Z849 65),Z1727,(R (R Z2722 u49 49) u61 61),Z3823⟩,⟨(R Z1044 u5 5),(R u37 (R u7 Z1962 7) 37),(R u128 Z2899 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3964 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1127,Z2060,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u71 Z366 71),Z4052,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u59 Z1360 59),Z2346,Z3380⟩,⟨⟨(R u74 Z691 74),(R Z4130 u127 127),(R u74 Z691 74),(R u74 Z691 74)⟩,Z1555,(R Z2645 u123 123),Z3653⟩,⟨(R u90 Z905 90),Z1831,Z2771,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4069,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1428,Z2382,Z3437⟩,⟨⟨(R u71 Z749 71),(R Z4146 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1591,Z2665,Z3710⟩,⟨Z958,Z1869,Z2797,Z3901⟩⟩,⟨⟨⟨Z183,Z4001,Z183,Z183⟩,Z1201,Z2257,(R u128 Z3302 128)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R (R Z1473 u25 25) u61 61),(R u128 Z2464 128),Z3515⟩,⟨⟨Z800,Z4162,Z800,Z800⟩,Z1653,Z2686,Z3762⟩,⟨Z999,(R u37 Z1907 37),(R Z2856 u127 127),Z3926⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4036,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 (R u90 Z1265 90) 121),(R u101 Z2304 101),Z3319⟩,⟨⟨(R u74 Z575 74),Z4109,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1529,(R (R Z2565 u49 49) u58 58),Z3612⟩,⟨Z864,Z1750,(R u101 Z2740 101),Z3827⟩,⟨Z1056,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3952,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1083,Z2025,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z322 71),Z4041,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1276 121),(R u101 Z2316 101),Z3328⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,Z1536,(R Z2589 u122 122),Z3617⟩,⟨Z880,Z1758,Z2755,Z3832⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z3970 u14 14),(R Z61 u10 10),(R Z61 u10 10)⟩,(R u7 Z1145 7),Z2117,(R u128 Z3097 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4057,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1390 u123 123),Z2361,Z3388⟩,⟨⟨(R u7 Z713 7),Z4135,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1560,Z2651,Z3661⟩,⟨Z913,(R Z1844 u44 44),Z2783,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,Z2214,(R u128 Z3187 128)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4074,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u90 Z1433 90),Z2407,Z3471⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,Z1609,Z2675,Z3742⟩,⟨Z969,(R u101 Z1890 101),Z2804,Z3909⟩⟩,⟨⟨⟨Z189,Z4008,Z189,Z189⟩,Z1213,Z2265,(R u128 Z3307 128)⟩,⟨⟨Z538,Z4097,Z538,Z538⟩,Z1497,(R u121 Z2519 121),Z3572⟩,⟨⟨Z811,(R Z4167 u127 127),Z811,Z811⟩,(R u101 (R u65 Z1698 65) 101),Z2691,Z3780⟩,⟨Z1021,(R u101 Z1934 101),(R Z2881 u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1102,Z2034,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u71 Z331 71),Z4045,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 (R u74 Z1317 74) 90),Z2325,Z3336⟩,⟨⟨Z635,Z4121,Z635,Z635⟩,(R u90 Z1543 90),Z2594,Z3632⟩,⟨(R u90 Z895 90),Z1765,Z2762,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1158 71),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z428 65),Z4061,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u90 Z1421 90),Z2370,Z3408⟩,⟨⟨(R u7 Z725 7),(R Z4139 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1579,Z2658,Z3670⟩,⟨Z926,Z1854,Z2790,Z3884⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,Z1193,(R Z2221 u123 123),(R u128 Z3200 128)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4078 u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1438,(R Z2432 u127 127),Z3500⟩,⟨⟨Z778,Z4155,Z778,Z778⟩,(R (R Z1629 u28 28) u64 64),Z2679,Z3752⟩,⟨Z986,(R u101 Z1896 101),Z2810,Z3914⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,Z1222,Z2271,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨Z551,(R Z4102 u127 127),Z551,Z551⟩,Z1504,(R u121 Z2532 121),Z3589⟩,⟨(R u65 Z843 65),Z1723,Z2699,Z3801⟩,⟨Z1028,(R u101 Z1939 101),(R u128 Z2887 128),(R Z3937 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3960 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1121,Z2055,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u7 Z340 7),(R Z4049 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 (R u74 Z1331 74) 90),Z2335,Z3353⟩,⟨⟨(R u74 Z683 74),Z4127,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1550,(R Z2641 u123 123),Z3645⟩,⟨Z902,Z1814,Z2767,Z3864⟩⟩,⟨⟨⟨Z88,(R Z3978 u14 14),Z88,Z88⟩,(R u71 Z1167 71),(R u74 Z2158 74),(R Z3155 u127 127)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4066,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1425,Z2378,Z3433⟩,⟨⟨(R u71 Z745 71),Z4143,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1584,Z2662,Z3696⟩,⟨Z948,Z1866,Z2794,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z178,Z3997,Z178,Z178⟩,Z1198,Z2252,Z3231⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,(R (R Z1469 u25 25) u61 61),(R (R Z2458 u44 44) u64 64),Z3510⟩,⟨⟨Z790,Z4159,Z790,Z790⟩,(R u128 Z1641 128),Z2683,Z3759⟩,⟨Z993,(R u101 (R Z1904 u69 69) 101),Z2832,Z3921⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4016 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1227,(R u37 Z2278 37),(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4106,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R Z1526 u14 14) u26 26),Z2560,Z3609⟩,⟨(R u65 Z853 65),Z1732,(R u101 Z2729 101),Z3824⟩,⟨Z1050,(R u37 (R u7 Z1971 7) 37),(R u128 Z2900 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3965 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u121 Z2093 121),Z3052⟩,⟨⟨(R u71 Z368 71),Z4053,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1362 u25 25) u28 28),(R Z2353 u14 14),Z3382⟩,⟨⟨(R u74 Z696 74),(R Z4131 u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,Z1556,(R Z2646 u123 123),Z3654⟩,⟨Z906,Z1834,Z2773,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),Z2198,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u74 Z477 74),Z4070,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1429,Z2385,Z3439⟩,⟨⟨(R u71 Z751 71),Z4147,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1603 u127 127),Z2666,Z3712⟩,⟨Z961,Z1870,Z2798,Z3902⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,Z1202,Z2258,(R u128 Z3303 128)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,Z1475,(R u128 Z2471 128),Z3519⟩,⟨⟨Z801,Z4163,Z801,Z801⟩,Z1659,Z2687,Z3763⟩,⟨Z1014,(R u37 Z1910 37),Z2859,Z3927⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4037,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2307 101),Z3321⟩,⟨⟨(R u74 Z576 74),Z4110,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u90 Z1531 90),(R Z2567 u58 58),Z3613⟩,⟨Z865,Z1751,(R u101 Z2745 101),Z3828⟩,⟨Z1067,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121),Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444830 ok2444830)
