import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (lf 8707709976289488486540) (lf 12470404363979179180050) (lf 139104396091597)) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12752142502) (lf 14967070875) (lf 974947)) (node (node (lf 121508719730837) (lf 11543273516) (lf 121508719730837) (lf 121508719730837)) (lf 4362592317) (lf 141302345490593) (lf 1153060609606910172)) (node (node (lf 12148056197) (lf 16643981379) (lf 12148056197) (lf 12148056197)) (lf 8560226109437932765320) (lf 66527500738633) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3244383) (lf 10000343173) (lf 10000343173)) (lf 11745452199) (lf 990910679573217428) (lf 69826572574823)) (node (node (lf 46730922074131) (lf 11543085063) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 51132995575837) (lf 137454121795762)) (node (node (lf 53330676293663) (lf 13087703092) (lf 53330676293663) (lf 53330676293663)) (lf 46734412161093) (lf 15772475619) (lf 140204578824415)) (node (node (lf 11879637157) (lf 14228774996) (lf 11879637157) (lf 11879637157)) (lf 1794243) (lf 16712016101) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702701) (lf 66526426865737) (lf 8855513644349823500462)) (node (node (lf 98966516703364) (lf 1597464) (lf 98966516703364) (lf 98966516703364)) (lf 35738221912093) (lf 139103053717709) (lf 8389615723)) (node (node (lf 2617548835) (lf 13893058618) (lf 2617548835) (lf 2617548835)) (lf 125907840311429) (lf 1062977070778040516) (lf 141304224686305)) (node (node (lf 58827831861283) (lf 131955623329876) (lf 58827831861283) (lf 58827831861283)) (lf 13758931085) (lf 16040943843) (lf 3359035))) (node (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466531) (lf 136904298930377) (lf 141303419363565)) (node (node (lf 10404369013426501148690) (lf 10469531676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905906333) (lf 17114587355) (lf 16846119099)) (node (node (lf 55528357404707) (lf 15301640256) (lf 55528357404707) (lf 55528357404707)) (lf 57729259970569) (lf 131407143526599) (lf 3449251)) (node (node (lf 33538393350181) (lf 136354877866086) (lf 33538393350181) (lf 33538393350181)) (lf 62128917192721) (lf 68727060930637) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3227987) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 1744981) (lf 139104127590573)) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (lf 8120705049) (lf 68725987057755) (lf 1007699)) (node (node (lf 8117414155484147122316) (lf 13892943916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362575905) (lf 9445746397716005126304) (lf 1153060608667254972)) (node (node (lf 125906229502117) (lf 17046683715) (lf 125906229502117) (lf 125906229502117)) (lf 647245) (lf 128108608659657) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 14967054547) (lf 69826438324271)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026805) (lf 123709890978005) (lf 2039929)) (node (node (lf 35736342732817) (lf 116560312827956) (lf 35736342732817) (lf 35736342732817)) (lf 55531042086981) (lf 1876069) (lf 1153061709118554302)) (node (node (lf 96768164659336) (lf 15302516836) (lf 96768164659336) (lf 96768164659336)) (lf 1679437) (lf 16175145161) (lf 3522861))) (node (node (node (lf 109960827576452) (lf 3457383) (lf 109960827576452) (lf 109960827576452)) (lf 16174686381) (lf 53332287234073) (lf 1974385)) (node (node (lf 1677893641) (lf 14227767320) (lf 1677893641) (lf 1677893641)) (lf 68723570810925) (lf 8265136760400524181660) (lf 8523833435)) (node (node (lf 87650737709102135901454371) (lf 126456320278586) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670170696942895236) (lf 1062977070777794724) (lf 1157564758855909600)) (node (node (lf 129204227498147) (lf 125359358771296) (lf 129204227498147) (lf 129204227498147)) (lf 647239) (lf 16846250155) (lf 3277119))) (node (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (lf 4094074901) (lf 8255152219) (lf 132507192074449)) (node (node (lf 14631256219) (lf 13892812828) (lf 14631256219) (lf 14631256219)) (lf 35738356244527) (lf 53332690051105) (lf 1711436586065690684)) (node (node (lf 55528894275589) (lf 16912449600) (lf 55528894275589) (lf 55528894275589)) (lf 99135754527527676485877768) (lf 1044962122311188646) (lf 3547567)) (node (node (lf 59926672416781) (lf 138554572243056) (lf 59926672416781) (lf 59926672416781)) (lf 132506252353741) (lf 68726792429613) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 12544200349672429731860) (lf 9298240007368016167084)) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (lf 94902964506261946789871642) (lf 68725718605853) (lf 679987)) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (lf 581699) (lf 6913040483) (lf 14093884496544902529118)) (node (node (lf 56628003266595) (lf 116561655005256) (lf 56628003266595) (lf 56628003266595)) (lf 876635) (lf 16175145191) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695688749) (lf 14967005383) (lf 132507192090855)) (node (node (lf 46731190509573) (lf 16912449543) (lf 46731190509573) (lf 46731190509573)) (lf 33539064504365) (lf 121510733455517) (lf 141303956185305)) (node (node (lf 53328528744465) (lf 131953475846196) (lf 53328528744465) (lf 53328528744465)) (lf 117111747322053) (lf 13134568226422340206628) (lf 141304359002361)) (node (node (lf 127555161342088) (lf 16644694136) (lf 127555161342088) (lf 127555161342088)) (lf 5436448781) (lf 7449960547) (lf 3309873))) (node (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (lf 1466419) (lf 14564368585) (lf 62129722499121)) (node (node (lf 1269787) (lf 16107044888) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 69825498701915) (lf 17114833147)) (node (node (lf 15235063971) (lf 139650460008506) (lf 15235063971) (lf 15235063971)) (lf 15503794375) (lf 65428391780423) (lf 3195139)) (node (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1695943) (lf 68727060930667) (lf 3440961))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 103915996995733) (lf 6107586587) (lf 141303419314353)) (node (node (lf 85837127663781805736280084) (lf 126454307012636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956063) (lf 12986944728738600517664) (lf 141304224768237)) (node (node (lf 12148056227) (lf 1695939) (lf 12148056227) (lf 12148056227)) (lf 128106595147973) (lf 62129454243941) (lf 3178765)) (node (node (lf 90673421238059478307651596) (lf 139654889193596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 123709085524113) (lf 139104396091627) (lf 3162443)))) (node (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (lf 91277957943850287122169894) (lf 121510330785941) (lf 9298240007367613317292)) (node (node (lf 5570207763) (lf 3473791) (lf 5570207763) (lf 5570207763)) (lf 94905178115550791936065562) (lf 68725987057741) (lf 2056371)) (node (node (lf 18144022470681) (lf 139649520484396) (lf 18144022470681) (lf 18144022470681)) (lf 1630403) (lf 6913024035) (lf 14093884494345342271550)) (node (node (lf 1433767) (lf 131954818023496) (lf 1433767) (lf 1433767)) (lf 1794253) (lf 136905372803301) (lf 3359011))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 1777753) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 12080021528) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860061) (lf 123709890928797) (lf 16712007896)) (node (node (lf 10805805200) (lf 12482773050) (lf 10805805200) (lf 10805805200)) (lf 117111478853765) (lf 128108474425541) (lf 141304358969569)) (node (node (lf 32438613270563) (lf 17047347326) (lf 32438613270563) (lf 32438613270563)) (lf 14832771277) (lf 16040960235) (lf 3506485))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (lf 1482931) (lf 16711885001) (lf 13577312605488510795824)) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 12913288357382577569822) (lf 17114816747)) (node (node (lf 15235113123) (lf 647232) (lf 15235113123) (lf 15235113123)) (lf 40136939708425) (lf 108203214782563297027211302) (lf 3293443)) (node (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (lf 53331750395977) (lf 68726792478765) (lf 3547567))) (node (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (lf 99517749035156) (lf 16846135515) (lf 9445818464107209818288)) (node (node (lf 88521223397525) (lf 139648446742556) (lf 88521223397525) (lf 88521223397525)) (lf 12819325103) (lf 123710025212121) (lf 141304224653533)) (node (node (lf 125906229436579) (lf 15302418532) (lf 125906229436579) (lf 125906229436579)) (lf 114912455598217) (lf 62129454243913) (lf 3211535)) (node (lf 130304812916909) (lf 1728595) (lf 139104127639725) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260753) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709974640019669132) (lf 1745107) (lf 139104396091565)) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (lf 4362510361) (lf 9224371956933029675162) (lf 974931)) (node (node (lf 8117288054694580748428) (lf 13087637548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592305) (lf 9445746397716005191888) (lf 1153060609606910140)) (node (node (lf 15369412773) (lf 16644595832) (lf 15369412773) (lf 15369412773)) (lf 8560262138234951729288) (lf 66528037642313) (lf 3490065))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (lf 12819226795) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 46731190509587) (lf 12080021511) (lf 46731190509587) (lf 46731190509587)) (lf 9224218816401005428890) (lf 68725718556701) (lf 8523817079)) (node (node (lf 18143888220177) (lf 109963242962996) (lf 18143888220177) (lf 18143888220177)) (lf 55530505183301) (lf 15504007331) (lf 140204578824383)) (node (node (lf 15637733541) (lf 15033172047) (lf 15637733541) (lf 15637733541)) (lf 1925315) (lf 15638241481) (lf 3326247))) (node (node (node (lf 9731907717) (lf 3359079) (lf 9731907717) (lf 9731907717)) (lf 132503030849709) (lf 48933972287513) (lf 9372026984762365821102)) (node (node (lf 116558702747780) (lf 13422362648) (lf 116558702747780) (lf 116558702747780)) (lf 68723839311917) (lf 121510330736797) (lf 8389615707)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (lf 125908377182341) (lf 1062977070778040484) (lf 141303956250849)) (node (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906611405) (lf 16846282987) (lf 3391803))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 12550824099) (lf 1117015867454554312) (lf 132507192107217)) (node (node (lf 120409073885339) (lf 13087506460) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429913260) (lf 1144037465621479630) (lf 9372081034554964132026)) (node (node (lf 55528894275619) (lf 15435874368) (lf 55528894275619) (lf 55528894275619)) (lf 48933703852041) (lf 131407143526567) (lf 3482023)) (node (node (lf 26941055082509) (lf 138553901154406) (lf 26941055082509) (lf 26941055082509)) (lf 101553310987325458780586000) (lf 68727060930605) (lf 3227975)))) (node (node (node (node (lf 13020446852) (lf 3277139) (lf 13020446852) (lf 13020446852)) (lf 4228259887) (lf 48933972369477) (lf 130307497500845)) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (lf 171531867521076) (lf 53332555816989) (lf 1007667)) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362477601) (lf 9445746397715736690848) (lf 2089087)) (node (node (lf 125905692565637) (lf 17047249022) (lf 125905692565637) (lf 125905692565637)) (lf 745549) (lf 15638257893) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 1777875) (lf 69826438291503)) (node (node (lf 46731190542357) (lf 15033171975) (lf 46731190542357) (lf 46731190542357)) (lf 35738222026797) (lf 139103322218715) (lf 8121147497)) (node (node (lf 53328528777233) (lf 123157382692916) (lf 53328528777233) (lf 53328528777233)) (lf 55531042021381) (lf 57731139018789) (lf 1153061709118423230)) (node (node (lf 127555161342116) (lf 15436734566) (lf 127555161342116) (lf 127555161342116)) (lf 5436448837) (lf 16712016073) (lf 3457327))) (node (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (lf 132503030833297) (lf 66526963769369) (lf 62129856946257)) (node (node (lf 2214797321) (lf 15033171992) (lf 2214797321) (lf 2214797321)) (lf 68723570810909) (lf 9298167940976811278492) (lf 8523833403)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (lf 1630279) (lf 1892455) (lf 1157563659344281824)) (node (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (lf 778319) (lf 9224444023324234498218) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 3391859) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557072917) (lf 6376087635) (lf 141303419363505)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 53332689952801) (lf 1711436586065559612)) (node (node (lf 10773132750418740527108) (lf 17046683712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 99135754527527676485861384) (lf 1071984270166769830) (lf 3178761)) (node (node (lf 59927477723173) (lf 139654083887216) (lf 59927477723173) (lf 59927477723173)) (lf 123709085556881) (lf 59930162339885) (lf 3424585)))) (node (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (lf 4228243495) (lf 12544182333624451366932) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550665770) (lf 53332555767885) (lf 13651140118577370775602)) (node (node (lf 6375596059) (lf 131952938975276) (lf 6375596059) (lf 6375596059)) (lf 680003) (lf 7181475939) (lf 14093884496544902529086)) (node (node (lf 1324083581831888902) (lf 123158724870216) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 12175328519692063703106) (lf 136904835915977) (lf 3391773))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 1827027) (lf 140203907735787)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 139103053766813) (lf 140754200363224)) (node (node (lf 53330676293657) (lf 136351522422836) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 13134550210374361710628) (lf 141304359002353)) (node (node (lf 127555161325704) (lf 16912449615) (lf 127555161325704) (lf 127555161325704)) (lf 5167947789) (lf 8255299691) (lf 3375413))) (node (node (node (lf 9887797121270329483268) (lf 3211631) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 16711885013) (lf 62129454063665)) (node (node (lf 17044376608787) (lf 16643981336) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021045) (lf 53332690034719) (lf 16980599019)) (node (node (lf 11476983971) (lf 548928) (lf 11476983971) (lf 11476983971)) (lf 1035941177416278210) (lf 108203214782563847118798918) (lf 3227907)) (node (node (lf 1053944579064430763) (lf 139653010145376) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1827023) (lf 62129722712109) (lf 3473729))) (node (node (node (lf 13825851536) (lf 3408249) (lf 13825851536) (lf 13825851536)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 9445818464107210014928)) (node (node (lf 85837127663781805736280076) (lf 131951865233436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823216705583) (lf 12986944728738600452128) (lf 141304224768189)) (node (node (lf 15369281699) (lf 14227767363) (lf 15369281699) (lf 15369281699)) (lf 110514274869385) (lf 66527500755045) (lf 3195149)) (node (lf 90673421238059478307602444) (lf 132505178546321) (lf 132507057873069) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3195229) (lf 4630814725) (lf 4630814725)) (lf 11879702699) (lf 117112149942421) (lf 1957999)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 105016045559979) (lf 53332555702301) (lf 1859795)) (node (node (lf 35736342749213) (lf 102266661453876) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 15504023779) (lf 141304358985919)) (node (node (lf 1892519) (lf 136352864600136) (lf 1892519) (lf 1892519)) (lf 1925325) (lf 132506789388489) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3424613) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446929) (lf 53332287332425) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 12482723864) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977645) (lf 139103322218701) (lf 140754200363224)) (node (node (lf 15033704604) (lf 12482797626) (lf 15033704604) (lf 15033704604)) (lf 125907571875973) (lf 125909316706469) (lf 141304358904033)) (node (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (lf 15906513101) (lf 15906726115) (lf 3522869))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (lf 12550840499) (lf 123709622493385) (lf 13577312605488242360368)) (node (node (lf 50031738707987) (lf 98966515908636) (lf 50031738707987) (lf 50031738707987)) (lf 103915996946589) (lf 15101321435) (lf 17114816731)) (node (node (lf 8338730055520019054755) (lf 1695808) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 57729796874311) (lf 131407277777123) (lf 3326211)) (node (node (lf 26941055131661) (lf 138553766936676) (lf 26941055131661) (lf 26941055131661)) (lf 62128917192781) (lf 68727060930661) (lf 3178821))) (node (node (node (lf 5435957257) (lf 3506553) (lf 5435957257) (lf 5435957257)) (lf 846776247694688404) (lf 14832853147) (lf 9445818464106941382832)) (node (node (lf 103914654638235) (lf 98967589650476) (lf 103914654638235) (lf 103914654638235)) (lf 17114325179) (lf 123710025212113) (lf 141304224653501)) (node (node (lf 12148121765) (lf 15436636262) (lf 12148121765) (lf 12148121765)) (lf 128106595131529) (lf 66527500755017) (lf 3244303)) (node (lf 6936768500368374268044) (lf 6107603027) (lf 139104396091621) (lf 3457357))))) (node (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 14698586323) (lf 132507057627309)) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (lf 8120705077) (lf 1810525) (lf 974899)) (node (node (lf 8117414157133615939732) (lf 109962706092076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592289) (lf 8302034753247350751392) (lf 1153060609606779068)) (node (node (lf 15369281669) (lf 16912449603) (lf 15369281669) (lf 15369281669)) (lf 8560262142083443769480) (lf 132506789404901) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 16040452267) (lf 990909030104334484) (lf 69826572574767)) (node (node (lf 46732801122323) (lf 524295) (lf 46732801122323) (lf 46732801122323)) (lf 9224227823600260169882) (lf 68725718491165) (lf 8121147495)) (node (node (lf 35736342732825) (lf 12080242740) (lf 35736342732825) (lf 35736342732825)) (lf 55531042054213) (lf 15772442787) (lf 140203773386943)) (node (node (lf 15637815463) (lf 15034081376) (lf 15637815463) (lf 15637815463)) (lf 1925339) (lf 136905372803273) (lf 3309867))) (node (node (node (lf 13490004101) (lf 3408231) (lf 13490004101) (lf 13490004101)) (lf 16174686383) (lf 66526426865689) (lf 9372026984762097385646)) (node (node (lf 116560313360516) (lf 647192) (lf 116560313360516) (lf 116560313360516)) (lf 68723839311901) (lf 139103053717661) (lf 8389615675)) (node (node (lf 2886000675) (lf 123157785346106) (lf 2886000675) (lf 2886000675)) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 1157564759124410592)) (node (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 15906480269) (lf 16040943787) (lf 3473723))) (node (node (node (lf 647185) (lf 3506545) (lf 647185) (lf 647185)) (lf 1482805) (lf 6376104027) (lf 132507192107185)) (node (node (lf 12483526811) (lf 109961632350236) (lf 12483526811) (lf 12483526811)) (lf 1135011022429847708) (lf 1843297) (lf 2072701)) (node (node (lf 55528894341157) (lf 16107044928) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527527676485877828) (lf 1071984270166999238) (lf 3514795)) (node (node (lf 59926672416805) (lf 139653412798566) (lf 59926672416805) (lf 59926672416805)) (lf 101553901283135817486237712) (lf 62129722466349) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 46734814781461) (lf 139104127393965)) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (lf 171531867422744) (lf 68725718605909) (lf 811091)) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (lf 11806208975238779502624) (lf 9445746396616225063072) (lf 69827243663423)) (node (node (lf 125906229436549) (lf 13422420040) (lf 125906229436549) (lf 125906229436549)) (lf 745551) (lf 136905372803303) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 1827033) (lf 110620845065368920025317422)) (node (node (lf 46730922074117) (lf 16107044871) (lf 46730922074117) (lf 46730922074117)) (lf 35738222026781) (lf 123709890977949) (lf 8121032793)) (node (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (lf 97926090784102505085681668) (lf 59930162274341) (lf 1153061708313116862)) (node (node (lf 1044931881714614408) (lf 16107823216) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6241787981) (lf 9150666052579048063176) (lf 3506479))) (node (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (lf 16174686353) (lf 66526426767385) (lf 62129856913489)) (node (node (lf 5972959257) (lf 15301640216) (lf 5972959257) (lf 5972959257)) (lf 68723570745373) (lf 9298154428528259072156) (lf 8255266875)) (node (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (lf 12027628456416746422278) (lf 61029942616135) (lf 3162371)) (node (node (lf 129205167022243) (lf 131956428636256) (lf 129205167022243) (lf 129205167022243)) (lf 909391) (lf 1941613) (lf 3375425))) (node (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (lf 33538661720085) (lf 8255168603) (lf 141303419347177)) (node (node (lf 18143888236565) (lf 123155772080156) (lf 18143888236565) (lf 18143888236565)) (lf 69823350956091) (lf 53332555735073) (lf 14020088513050138345532)) (node (node (lf 10773348923200854310916) (lf 13422362691) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 114912455614661) (lf 1071983720075411622) (lf 3211529)) (node (node (lf 59926403915789) (lf 138555109113976) (lf 59926403915789) (lf 59926403915789)) (lf 132505178579089) (lf 68726792233005) (lf 3457353)))) (node (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (lf 7449468967) (lf 12544200348022960848916) (lf 9298240007368015970476)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 2056419)) (node (node (lf 6375858207) (lf 136350985551916) (lf 6375858207) (lf 6375858207)) (lf 811075) (lf 6778806307) (lf 14093884496544902398014)) (node (node (lf 1368227) (lf 125357748158536) (lf 1368227) (lf 1368227)) (lf 1695949) (lf 16712016103) (lf 3440925))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 1728711) (lf 140203907735783)) (node (node (lf 46732801122309) (lf 10469212184) (lf 46732801122309) (lf 46732801122309)) (lf 33539064438813) (lf 123709890928845) (lf 17181909224)) (node (node (lf 53330676293649) (lf 138550545711156) (lf 53330676293649) (lf 53330676293649)) (lf 112713432342661) (lf 13134568224772871192612) (lf 141304359002337)) (node (node (lf 1400875) (lf 16913129596) (lf 1400875) (lf 1400875)) (lf 100344827939109294114897932) (lf 7449960491) (lf 3424565))) (node (node (node (lf 86321394720901) (lf 3244399) (lf 86321394720901) (lf 86321394720901)) (lf 3959840803) (lf 15101272265) (lf 13577312605488510992464)) (node (node (lf 32437673631771) (lf 16912449560) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 69825498701855) (lf 16980599003)) (node (node (lf 15235080355) (lf 1597504) (lf 15235080355) (lf 15235080355)) (lf 1646665) (lf 108203214782563847118798886) (lf 3252619)) (node (node (lf 1053944579064422562) (lf 126459138850916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1958095) (lf 68726792478821) (lf 3506497))) (node (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 103366241173668) (lf 14967087323) (lf 9445818464107210014896)) (node (node (lf 85837127663780156267462668) (lf 136349911810076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823216705567) (lf 12986944728738332016672) (lf 139105067180253)) (node (node (lf 99517413499043) (lf 14228676692) (lf 99517413499043) (lf 99517413499043)) (lf 119310502125705) (lf 57731273498697) (lf 3244301)) (node (lf 103915728511147) (lf 132506252353681) (lf 139104127639781) (lf 3244363)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3277149) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 119311307415701) (lf 62129856929895)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (lf 138001528627387) (lf 68725987057693) (lf 1859763)) (node (node (lf 35736342749209) (lf 12080119860) (lf 35736342749209) (lf 35736342749209)) (lf 1859779) (lf 15772459235) (lf 141304358887615)) (node (node (lf 15503515811) (lf 138551887888456) (lf 15503515811) (lf 15503515811)) (lf 1794255) (lf 16175145189) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3457381) (lf 40133852274697) (lf 40133852274697)) (lf 11215908654132681342992) (lf 66526963769429) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 524312) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977629) (lf 123709890863261) (lf 2056315)) (node (node (lf 15033704592) (lf 13087752250) (lf 15033704592) (lf 15033704592)) (lf 125908377247941) (lf 130307766132933) (lf 141304224751857)) (node (node (lf 32438747488291) (lf 125358553464916) (lf 32438747488291) (lf 32438747488291)) (lf 14832738501) (lf 16846266603) (lf 3211577))) (node (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (lf 12148170915) (lf 136904298930389) (lf 13577312604388730732592)) (node (node (lf 10404224882845128286226) (lf 102265050841116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971885) (lf 140202833862875) (lf 17114816699)) (node (node (lf 1351717) (lf 14227767360) (lf 1351717) (lf 1351717)) (lf 57729796874309) (lf 128108608643271) (lf 3350935)) (node (node (lf 33538124898341) (lf 139653278580836) (lf 33538124898341) (lf 33538124898341)) (lf 62128917192777) (lf 62129722662989) (lf 3195205))) (node (node (node (lf 5436088337) (lf 3539321) (lf 5436088337) (lf 5436088337)) (lf 103366241058964) (lf 14967070931) (lf 9445818463007429755056)) (node (node (lf 103914654638229) (lf 102266124582956) (lf 103914654638229) (lf 103914654638229)) (lf 17114325167) (lf 141302345490653) (lf 141304224522429)) (node (node (lf 11611185285) (lf 16107044931) (lf 11611185285) (lf 11611185285)) (lf 8560262142083443769540) (lf 66528037642341) (lf 3260687)) (node (lf 8707709976289488486564) (lf 5704933395) (lf 132507057823949) (lf 3178833))))) (node (node (node (node (node (lf 1597573) (lf 3195219) (lf 1597573) (lf 1597573)) (lf 3288719403) (lf 1794259) (lf 139104127590605)) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (lf 8120606745) (lf 53332555817045) (lf 1007715)) (node (node (lf 8117414157133615939724) (lf 11543371820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362575921) (lf 9445746397716005191840) (lf 1139548160517701820)) (node (node (lf 99517413499013) (lf 16913031292) (lf 99517413499013) (lf 99517413499013)) (lf 8560262142083443753096) (lf 136904835916005) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 15944596496389) (lf 13422362631) (lf 15944596496389) (lf 15944596496389)) (lf 1548349) (lf 105181121517887267174711324) (lf 8523800679)) (node (node (lf 53328528777241) (lf 13893009460) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 8634112179769926238370) (lf 1153061709118554334)) (node (node (lf 15637733513) (lf 15301640271) (lf 15637733513) (lf 15637733513)) (lf 1053962173398220994) (lf 16712081641) (lf 3457325))) (node (node (node (lf 13490069641) (lf 3424615) (lf 13490069641) (lf 13490069641)) (lf 11879686289) (lf 66526963769417) (lf 9372022478413690945710)) (node (node (lf 2214797333) (lf 1695768) (lf 2214797333) (lf 2214797333)) (lf 33538661785629) (lf 139103053652125) (lf 8523833451)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 1157564759124345056)) (node (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 663631) (lf 15772442795) (lf 3522875))) (node (node (node (lf 647199) (lf 3539313) (lf 647199) (lf 647199)) (lf 4094074917) (lf 6241869907) (lf 141303419363561)) (node (node (lf 14631010459) (lf 10469629980) (lf 14631010459) (lf 14631010459)) (lf 1564735) (lf 53332690051153) (lf 1711436586065690716)) (node (node (lf 55528357404677) (lf 16643981376) (lf 55528357404677) (lf 55528357404677)) (lf 99135164195684672269221896) (lf 1071984270166999206) (lf 3522821)) (node (node (lf 59927477755949) (lf 136355548954736) (lf 59927477755949) (lf 59927477755949)) (lf 123709085556937) (lf 68726792429645) (lf 3375433)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (lf 4228243499) (lf 12544200349672429731908) (lf 9298240007368016167116)) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (lf 1531963) (lf 51133398294557) (lf 811059)) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (lf 565315) (lf 1859683) (lf 69826438225983)) (node (node (lf 1368103) (lf 13893173320) (lf 1368103) (lf 1368103)) (lf 876623) (lf 132506789404873) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 35737416622125) (lf 1777863) (lf 110621361578709332567638062)) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311931) (lf 139103053766869) (lf 1693419988264484952)) (node (node (lf 35736342700049) (lf 126455917625396) (lf 35736342700049) (lf 35736342700049)) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 1148555359906676926)) (node (node (lf 127554490237064) (lf 16643981391) (lf 127554490237064) (lf 127554490237064)) (lf 7315529805) (lf 1925227) (lf 3178801))) (node (node (node (lf 24740957888517) (lf 3441003) (lf 24740957888517) (lf 24740957888517)) (lf 1080961229026328720) (lf 15101272277) (lf 62129856716849)) (node (node (lf 10330573015638421438472) (lf 15435874328) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916399665325) (lf 1826911) (lf 8255135803)) (node (node (lf 12013838499) (lf 138550948364346) (lf 12013838499) (lf 12013838499)) (lf 12027736546106338197510) (lf 61029808365639) (lf 3187075)) (node (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (lf 1712335) (lf 62129722712165) (lf 3408193))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 11363464594523139899412) (lf 6376087579) (lf 141303419347121)) (node (node (lf 85835946946058649289785356) (lf 125354795368476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823350956079) (lf 12986944728738600517712) (lf 1711436585126035516)) (node (node (lf 11611185315) (lf 13423370312) (lf 11611185315) (lf 11611185315)) (lf 119310502125765) (lf 1908841) (lf 3227913)) (node (node (lf 90671650296583557193433100) (lf 139654620758136) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 132506252353737) (lf 132507057873125) (lf 3490121)))) (node (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 12544200349672429617172) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (lf 94905178124558541550600218) (lf 53332555767837) (lf 2056403)) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 7181492323) (lf 14093884496544365527102)) (node (node (lf 15503515811) (lf 126457259802696) (lf 15503515811) (lf 15503515811)) (lf 1679555) (lf 15638257865) (lf 3522845))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 122060287918278) (lf 132507192058031)) (node (node (lf 83418980840614172431630340) (lf 11543085080) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 68723570860077) (lf 139103322218709) (lf 17181909208)) (node (node (lf 123705863938193) (lf 139650057355316) (lf 123705863938193) (lf 123705863938193)) (lf 125908377215173) (lf 13134568226422339960868) (lf 141304358969585)) (node (node (lf 32438747504683) (lf 17046683727) (lf 32438747504683) (lf 32438747504683)) (lf 14027432133) (lf 109412288176133265261609002) (lf 3473717))) (node (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (lf 3959840787) (lf 16711950553) (lf 13577312605488510992432)) (node (node (lf 32437539397651) (lf 17046683672) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 12913153249393756454942) (lf 16980598971)) (node (node (lf 12013887651) (lf 13422362688) (lf 12013887651) (lf 12013887651)) (lf 44535120453701) (lf 108203214755541699262988326) (lf 3285391)) (node (node (lf 1417261) (lf 131956697071716) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 59930565189677) (lf 3522881))) (node (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (lf 103366241173652) (lf 14832853203) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736230924) (lf 138548935098396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732696719070832476190) (lf 12986944727638820388896) (lf 139105067180221)) (node (node (lf 125905692565667) (lf 15033983072) (lf 125905692565667) (lf 125905692565667)) (lf 128106595147913) (lf 66528037642343) (lf 3162383)) (node (lf 130303739125925) (lf 8265082710607389065360) (lf 130307900350637) (lf 3260747)))) (node (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 990910679573217476) (lf 69826572574827)) (node (node (lf 15944596496403) (lf 196615) (lf 15944596496403) (lf 15944596496403)) (lf 9224227824150620029098) (lf 68725718556749) (lf 1728691)) (node (node (lf 53328528793625) (lf 12080144436) (lf 53328528793625) (lf 53328528793625)) (lf 1613893) (lf 15369789603) (lf 141304358756543)) (node (node (lf 15503581351) (lf 139651399532616) (lf 15503581351) (lf 15503581351)) (lf 1925327) (lf 136904835899593) (lf 3211559))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11216124826914795126800) (lf 53332287332377) (lf 9372026984762366017742)) (node (node (lf 117110136283269) (lf 548888) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 139103322218653) (lf 8523849851)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 117111747289221) (lf 130307497435301) (lf 141304224751841)) (node (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (lf 15906480325) (lf 15906726059) (lf 3227961))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (lf 1532083) (lf 136903762026697) (lf 132507192107241)) (node (node (lf 10404368998033204142098) (lf 10469507100) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971869) (lf 17114603743) (lf 16846250171)) (node (node (lf 29140078338083) (lf 15033172032) (lf 29140078338083) (lf 29140078338083)) (lf 44535120437257) (lf 131407277777063) (lf 3416479)) (node (node (lf 59926403964965) (lf 131956831289446) (lf 59926403964965) (lf 59926403964965)) (lf 53331750363153) (lf 62129722662957) (lf 3227973))) (node (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (lf 1564839) (lf 16846151899) (lf 1007735)) (node (node (lf 121508719763613) (lf 11543248940) (lf 121508719763613) (lf 121508719763613)) (lf 139650796044462) (lf 123710025113761) (lf 139104127525053)) (node (node (lf 15369347237) (lf 16107724912) (lf 15369347237) (lf 15369347237)) (lf 7969930299079227113608) (lf 62129454227529) (lf 3293455)) (node (lf 8707655931444491223180) (lf 6107586579) (lf 132507057823917) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da5b2c699166d2d8e1f28b6180d61ff443f87768d671b44359899f169e27bc5afc5ab16bb116435c4b5b8fae0c325acc21b03a52d5e0cd828096ab1abc5018b0296a30e0421783868ebf116435b46b396921b4434c86b313ba1d7c379818304e91d7e368875f16632c9c4f748398b0a150a3afc6d10d662ce44ee46b38da21acc2c0857f13de27ac37bc73d14311ace37b86d1169e27bc41c875f087210ec3598ae98e7e274a41cc6d1169e27bc37b8b49013a1a6435a86f304ed1d8e1ee84f68ebf1b445a789ef0dee0c945a4898b0d321ad437886f30e7a1cfc13a89eb13a605741ee88390ebe1fa459889e50a2214cc41e87631026105c24b8ae911f11bde37b8b5096a7057413c47f58fea0e4a5a8c6d113de2d3e3688b27964e25aa591c1b5052520e6407883916791bde5a486d10d321bdc3798b4c93fb2a2459d49f7931627f237bcb490da21a644fb86f7169927de35b832516921b4434c89f7107a1d8c4098b23013a09dc16f88f90156235a591c439082e115c24289d30e12125c16f88f893ef15bc1928b490da21a644fb815d1566246450c859513d627942ef8a9f8a2214ba4fbc6b708721b444b5856f064a2d244dc898b0da61a6429985370a2227942c689eb0bbe246416e827716461c2404e89d3090a27dc59e83dd11f2203c0968a9e969b262c5264b4b850625aa5a4c6d1168f24dc5a2c96b0506235a5a1c3250afe14da5a0c0b3167f125c59d4b3d8a661a342094b3b88760c9420b4b398b421ad259bc2e705012cc636889b90da61a545988365069615a42b282290c852cc634a831f064a2cc259ac58b0a852cce2d4867c966315044ee4b2f8c0e150a596c19505011fde19e85468eaf0e4c3ab87f6941b1a5428e8a0d0e012cae19d854496530b5c0e582029617146c2c58b0a964b2c540c28b24964f0a2446b4b25835e150c2a283bf004a0d12591c7090e061b4c50645898a360d442c485689643162c0d54b1f9072221458ec5310d0e1ba23e4c25b04e90bde03582f70efa215c3e44b1b8afa176c3578a050dd12c660c281ae962f0cf420f4b15830a0d0c2a24b1389be1c9a588c4db0a052c3e26d8407086d28de51b87c0961b101420f4b0b82e6150a122c24500e52c262f78b078a3a1502582c6350336159a3f8c331083d1d3e3a787f107252c0e2888530960308ec57fc3e10cb92bf635f86e895f71a442094719831e066c4f085110d4e155200fc1ad003e020c02447178e3219fc38b4af98d960a4a57bc6850d161c5257ac229043e06c2579c6eb144e0c32573c889102321dc40841c580e607145734af18c421952577c51f0a852bb654a865c95d71fcc1c94ae985be2932573c2f9053d2b96398870495c70aac4a74ae18e6a2b7e26f872a95bb05bc0ad4adb838e0a8a56cc4c50806108256bc6210cb52b161508ac505452a7e3af8a9e95ab1b4c36a83a695a7293c4414ad1892a13da567c19900e52b3615f88d49597071c0fe4ac985760afc48b4ac7849205fc0d94ac5844601ca561c173035d2b0628d8540957f05d413d4abd82ea2aca3c9c8870f252aee2fd8542957312143804ab782f609240d94ab5877e0ef43804ab385ba09d2558c6d10e012abe3af8aad90e61aba555c6bf0bd21ba2554c6c50dd52a9e34486ea954b218c4454aa3866e1512550c5110ae614ca1c1c00b062e0c641c14a9f905613da54ec83d10c6204a54dc83311192a6610e80728f2f1da43cb4a97901e221c42e47a790c61e9a501ca0310712a5642e8a93910e20e2548c17104e92a3e12e8274951b180c3814a8b892e10f420b478d91021e32544c4f714b329644074a29945220e2543c8ff04922592542c6090e052a0e507887295031a64383497592ea002a53fc9a100e520ee43b883a94fb24f40054a7b8e6a257a53cc891061929de20386a094eb293c4144a7384b209d2538c25904f529be29286a094db188c30e8a6b80d60e4c3bc8a6991021fca533c4530d6d299625c842094c713143824a618da21c0a52fc7d5106320cc4184a5d89e2296e4428a59910e20aa52bca2510b92956527885a94771a7437d8274912328ec448484790ee211a529c5a10a85294624b812d09e1293e4498890949b27f413a4a4b90ee21d2524c51b0b16159a523c4030d41291626287069487114c35c4a4184b2066c14085690ad614841158642947f10143504a3d854e17343814a3b91261f323ddc7690f7528e62018436946f224c4414a3589461baa434c8690d2528ce03580410eee21fc3b54a31817a09ea3c0c05904091d76035875d0f0128be24e84f0945b0c7c2094a2b8bfe06242a147658eca2052514c8870f9d289e3e78a25910e2212511c183143928861fa8508943f20dc421c893108528762ce824d0366022c33e4a1b82a2149a50cc5a70d69285e07b80f1009e035c06a8775800601ac3a888810ef11d5607b80f100a6035c3ba875380061d543a94a158f6e284e431883c8faf1da43eb4a11895e13041d34a0f910e203a506c4ab09760e9a505c00307261d4c43787f48f6b12dc38047618ec21ed2504c6c50dd1281e1fa824d0cf528164428a03910e21ca3d7c77710fe1eba500c6d90db60e9a4ffc13700e527f60b88181001527ee2c8819b036127e649f894712860c9420743a38746002a4fbc4b3098e0e9a4fac3db093613da4f9c337083d) (ReplayFast.packedGroup 6 0x309e39e8c258b1a1ad2611c009101515961a885650d3610da610ca4f0e25307e0048850983b002453e4c1b801220925c4c00912e92bae41184d69317002442749878372260e0db877492ff08dc32e497192e2236415588dc92f7161c28d89798a8a150c4bbc3bf068925c615682c111f9020602683df010125be24e812d01e1255634b8420924308cc2e88a6a92070fd439d867c8f030b543c048e38eba209a460c63b0a42172a449c1c7180e0022443c86108962142440c51d0d4121fe13183a0834f069c140487787821092437c25f05f61b7414f44a58086024a248c6ef0dd2124425286c10fe921b634b842290d71a7c212479b862e10920b6c74d0ea61e6c3fa85e702d9218e4ad81cb000e071c42641c585aa07121d3c6d517110d4e1e88352869f0f241a7434d87920d321a7c311069d0d36188834c801300241d34007800e0e9a005c97f001521864bb800a90af261c00548519182002a427c983001521364aa800a90932484005483392f6002a412c8e30015206e4bc800a9033262c005480b9206002a404c96f00151f2e4b8800a87430e8400543198632002a18dc31b00150e5e1cb800a862f0c5c005431d863a002a3adc7cb0eb51e8e3e587a28f231f2c3c8406b904a01aa001c8250005200e42b8802880321bc20047bf90de1efa3d0c86f0f411e1643787848fc721bc3f1477b91021dea403c88115d51d4644087508fbb220440d47d991021f723b9c8810ee51d9e43f8766803b1f6400e47a98fb21ea2349c8770d251fae43b87ea8f57221c3d547c3910e1f0a040c83301011fbe41987ee8f07218c3c143b590c60ed23bbc8630eed1fee43188608fdb218c42447ad90c61fb23ccc8930f3111ce44984728293224c0a4469390da1a4a3d5c86b0d2516de42785b68f3321342db478390a216da239c81908e5100640484008eff202c200477b900e10021dac7fb076908663d682188eef1eac10c41498f320522040c783010101ae3bf806a8ecf1ddc03547598ef601aa00ec7670039000e3ac80028eb71d6c0014a17856a285a592c0071649071612f81c48c5b0f343164a33806628ca506c31d14192ebe2d48bae971310145c44b298bf22ca2581c57316052b1e2ce8ac6832700d40c9440186261002317c3cd0c5d0f961e383e4865f0c3c19744d98796136226bc3cb09ad0cb6187832c808300cc020403f806600fa1a7c037069d0d3601b834c87c70f1c1f14bb987aa2ee2534c2fb14d12af612e8abc868b0c5c1a243f7879e0fda320c3d50c81138e1e984e2868f0c5c1a34349862e0d2231fc3d50c7d190e1ea86428c8b0f543224a1b863a286a293c31d0a4d191e1ea864686a70c641a94bb7844a2eda508c6d1142130461e983cf1821306631088758a221552407c87510e621dc4438889101e305e5bf86ea982b0d442b2477d8efa01aa534c6dd0e5d0e4e1c98a69103d1d463a880029827010c0d44c118a0a2692607c61b0aa9303643c8a130a6d1f1e3ec87c68f83224c3e04a99811a2a62605c51f02b521a644988689813071c14f4c078dbe0a7a0e4c1c902b51fce1f885048c5b0e4c31687f31102214a602ca4f10e1300e3888c01899e10da5ffc47908ea1caa5fec69905012fee26f872e97f32de43754bf784be1b7c0e5829e97eb18cc3944bf3940a1b9a1dcc3b9078619e25f8c6a50aee1aba5f7c24117db091c03942438496090c0394beb8bfe15225f4cbd7081d2f9e2ff8be582fe15225f1c63b0e512f8650286ea97bf1afc37544cd872a0e74266477d90ae1df25eec43d088a232a5edc6050cf12f6618f8548840701740be820297af1a34206853297ab111445e4aaf87aa0f442b54885955e22125e5c34b17952f4e22088c297a30b9c5e7c61b0e2511de23b8475086d2f360cd858911992f2e18f837c97931cb439583d50d32170c140819b0c812f1e13f81a8978b0bf40394a9b850e22f2355c6810d5614c240ac81515361bba5e1c87510e621dc4438889101e2f063758bbf8d12103a5dec5e90bc6275a5ddc3dd0cb92c660228b1894031b7456f493d8dba24f45004bb98a3614743234bb78b8a07425dac1850a852ece0b781c703f52ec60e3815a975f09345d6c04703612eae44486e697531afc38a474d90fe1d3400147df90de1f7a5d3c57d0d5d2e960cd856717471c741404ba190ea21dc42f476f90de1dba5cfc6350ac92e7629186a09737021c5ccc02100912e5e2018424972b1b145c9c49d0dd51fe63fc83929723096c167827a971f1ae435b85a50e8d2c7e4438b1e971b114456c4b8b880611442104b89895e120a1b9c37308452e1e1578a0886f700941bd8048970b00e40ae81a8970720f42984b81892a10425bfc68908212a7e1928a9e96fb0b6c13a4b7b8dda2de6573841096ef115c35b4b758dd22dce52b865c847b08f43d7c7af00d52d2641e852e954b049c27b483d954a20f256ac4490ec529362ed86e894231a644c58b4f16921bcc526478990ee1e223c5cb4f0de21b444dc86d313161acc4e38a1115aa1a5c34a833d0a8e1094015817300151da63b4878a96df0a244f74b6d88ba1ada5a7c6d1169e27bc4dc86d313161acc4e38a110d2e2db45b78b7188a610825b7c41d0d6d1de63bc806a96db1b444c589b90d66271c5a789ef0da6284434b8453083d2dae288855296d328541374b67817a)) (q (ReplayFast.packedGroup 6 0x1b4c3814d818456190254eca9d081d35fe39f8b769afb1b4c60e4d7b88a227ca6bcc4cf0fc1316e24b83dd087604b462d4c038806300a6bbc1550d7206ac0d7845f011201226bac02d063935ce36886a09ae3057468f4d6f830205c453e4c5b89ee316c32e4d6d8e621ada6b5c51b0ad135a634f84209577167455d4d678d2622226b2c2bf055e246a69cc2af1a71358e2d586b89ac308dc2f18d5f861a1f4e32e87fb0fa5357605584a316f233ea513c2370bc60c3451386e8991b323415489349ab324e415c8ced056e354e46f8d4f9a3623fa604c1830a891f862298a3884431a0c1fe85570ea21f841a641d1844207424d9c263181107460a981d0848b093412248b19a9e2ddc2d5899d0b42276c192859513c614442218d5313d2353c055856f0e7225a44f881250c420a0c49a88b1122e177c11b8c5f0a5d22c628889b3130a22c46ac8d5b129e0bb464a86cb113a22543eb87c7141e2a4c1868413082e14bc119823b0d22119c25085cf052a03545354d5b82f6096c16782749ab30a9c15e82ad126a253c0bd87c89aaf03c407b811100a635563b987789aa7353c6a8c74316ed353e6a785a713d1353e6a785a113b5353e4e88497024e10fc0558c8f0b5626726a6c3ef070d352e20f8d498842351e016834690db21b41de89549a8b07340ad4d4384c20c5a6a0c32d0fb21db25edc24b07da2f6a69fc3371a7e15125fac6df0e760bec5fa4d3f8d36108a69ecafd1a77295c32b4d39854e0afc16182c5123623f446e825914e609dc0ba8cbc9a6f096416d827714e605d467e4d359426222c3744d338dd2295c32a4d3185b629ca697c43b082e32041908a6a9a0b02ac2518d0519f534b60c48bea9a5714bc346840e9a530964673890d14e609dc0ba8ce09a4f0fec2468d030dd525de62b89770a89349647880b91065348e47280b91011348621f84951a0a1b9a68fc25904f134763d688129a370b6c4804d1799f6296c68b4d19887e0f840988ad08b6316c4434411981aa04640784d1788860f740938ad09a2b197432b83e107b629b2688c4950dce2224408883b1a21344e24a83dd0dce0dac3f5888892030964539827700562402688c25914e609dc0ae809d0a621a345c04d0f94e6061c0ba800a9a1b10fc5c04d0b944a1baa684c0d9021d341e05584a319f60c7c682c8891022105a681c8891022103a680c18d02f20c5a67fc3fd082533f605c89748f57095428a87aa99f71b1415c8a3499f3144c2974cf78c661b643934cf58fea14543a94cf38a4606742b34cf1821633be02e885099db0abc159891c99d70fec20746298c521c4a674c8f305b6244a673c8ed05b62432672c44d1321338e30f871299c323b405c886099bf06340c4817910153376189830f081d241e1e383cd0ca924060ba884c9143241c450890114d5336e30e855299b3147c18e4cd78a3e151a66ac5dd0b9e14b43fc875b07fa02842094cd384ae1d4a5b0c6570cba08545b083e299a326d4004800710ad2e264d08b88983f1b5436988c7000e307a667c5fb0e01332636986d5186133166648cc4999b30c4300896499970fa42844cc98bf6181c663c9ad0012001c0054cc593ae26a43008009000e206a661c18f0aa930a661488fe9983133c3934cbf82ba29ca65ec0b914f932ee07580c2983f231c36986d5183d32e609584f6988b197462283e10ef132de12982a9052932d605c88509967121c2784cb185be237a657c25904ed32b626984f094f729ec4b54cab995627ac3a089d299571cd439989cc99530f1c1e6865a875b0eb41d58416994f0b7416f88d8994b0c6c18e86a0993b0f1c1e584f488e70fec06c848f193a11ca651c313061e104a650c96b0e66259264fc6090e0d2bae3be8aea993b0fec2328410821f0fec24384d108e50436086810f0e2931fe36584d518fd311632e865707b6311264dc6cb05e618943894c998c36159a64bc5dd0fe932561768c5296bb16945ae4c93818609e2623c127092e0f746234c9188ae2742647c3dd13f9323615382ab191729cc48b8187191305d442b4c878bbe245a642c6210d4e1c42641c4f50c9e1c5a640c3fb090e104263fc2f50e2931f64d887090e0a17c430086d5131531ee270872698f30344267848294ab295432b4c778da617d43834c75831a05e44274b89800e2e22639c2df0e09040e074810298e30a041738c529863256c6184c6f88ae257a60dc007183531b617782f10eb11d3e1f2874f0ff931ae1928813142614ca634c8410a65319e22c893e98cb181c2fa8c33924e30ca631c5b90c813186099812511d9317e54a865698bb138c21b4c47988e196a62dc83110c9316621f80ab092e104262bc51b0b0e150a62ac0050185314e3658c4298a3167c5ae4c4f8a1e0c7c2994c4d864a14ca625c48709261fe2448c891188531261ef83d91875311e432883109ed311630f88068b2711642c986b898871a9c3108712988314442ab4c3f82a21a8260ec007183930f630187089317001c4c54c3b89a213545354149837214640a44c23800e308a61cc3fd082130de398896a986b249c38487050be2180436a8c338012001c4244c318012001c4264c298e0a1b54384860d0bf2256c6148009109930be05c884e985b177c5a14c2b84ba05d413a47a587b629aa0e1c0030f4a070a614c7050e121b4c36a860d000d) (ReplayFast.packedGroup 6 0x2dfc3734a3185b628c2702c6c10baa1ba2701c4131c031a342974cd58a5a33541fd84129bff122c26884f09bfb063c0d44dfb87ba13ba67ac51319e92e0e5c18aaa8fb7122c26884ee8e9b1d343ed832c9bf3280c2984209841a08242aa4ac18b0a2b026fbc6310a4230526fac6310a42159a6f9c3510ad5250e4a186e89be30f5c33d4b99973209e25b8c40316e137be36085d90dd137b639c8b769bd716542d583529bd31d5c41184d89bcf15c44fc4de591fa17a44a34d0d907a2bf2553ca25141e12545538d0c9bc701b40244921847617844904de18266377e21f849509e135be38a8a7509e1299605e8a6494ab29543894c67912a2a4c2974a57814202b43a849f99886188452a494b8e6e28624a4c6bf0dce295c57848dd813a35c21b8c371143223724a1c6870a5d237646e894a927f0f7424e8b7291bb27e448d83711b1e252435a85ab127e2ce44a388dd129e176c2b78c6712862a7c41f8765064a1adc6b78de09ac334e40998d6093f327e44a18c6786e2299a4fcc37113f22ce44a34b7396e61bba4fccddf18ce23744a78de31296176c6ef8439064a115c45d8945015e27e43448d2093f30c942bf83550bb614a4204849513f2204c4088a13111214bc34386e69bc7169c1b886b49bc310e446e894f082e125422b89449bbf0dc435b4ddd8502186c6614c6b8a2231aa6edc2ef05e229aa6ecc5ab1baf117c35c4dd58c4a187c5354a5d94ba1baa52dca5b0dd5374e010802b035d3746012802f035d373e1ee857915e137360938a2e945328a41864b5d8b2a15aa53ec71d04560bfa1b8c8bb06e223744a78a7d12961d0c39b8939128a254469c81330d7e2d7449f82831236169c35c845312861254375888f111222343b48811106213dc6e580cf1adf35bc04e8d1e9b970d7c06484169b930f645354b5d94fa2d744a54a7d94fa24e268ecd1d06d5344e2ed83250afe34840648d129b8b293c3884d879b0e20aa5ecc5db0afe2dd253eca7d17b2370c4a24bd99b8a251c53e88dd129e34e445d83710d7204cc46e894f08b2114c49f894307ba1254568882b141e289437786eb0b9a178c34488fd081e05fc5ec4dc594fa23744a78d3911760dc42ed8dc5128a04cc35c845908a624fc4a183dd092a2b446e3ca5b0ddd371653e8dc388ae1ae253ec8dd129e34e445d83710d6229f44a88739128a04cc2ca89490ade23744a785ab0b4224fc1a989470bb614446df89431472100c2678a3d10562a4c512852f0dde0c7c242841e9b7f176c1ee8a9f15a220c441f4a7d91ba253c69c86bf14fa0b9c2ca85a11292251c62185db1b7d37065128afc94fb16ac53e859506a529f645d8a7d05020964141891a9b7f2b4c57e4a7d8d621c2c46e894f0c921d1c2d5893f1a7236fc4a18a39080613f420f8421005a065453e4dbf8ade23744a785950b4225244a385db15fa20f454f437186e222ea6cac5710d4e18845b54c198ae230621b8c8dd129e0dc469c893886e336544a5843911ba253c1b885db128e300e2d086b886e310e435c8371128a11242d5893e86e323744a783710dde220c5278d9512961ce4601895086e336544a5843911ba253c1b8873912a22bf435c8883149e300a6cac4390e862514224893f0b4a1ae2601c8dd129e1afc21c85ab0b2a24fc1a9894908861a9c3108c03128524f62678a3886e3121421c88dd128225143a3843f0892250c49f84030842107c35c802d06e20cc46a18a7d1b2a24f435081550e3e0a026dec6810d0e2fce5f986ae9b77096468f827702ba0a9c2988db9907a1bba6dbc37f1b6b0c7c2974db38c4234f26d7c4950ddd007e124801f0cee07f40cc819b0b8a191a00fc249003e08126d4c3450c0e0ef46c9c7070d2a150a65ec51f0a8a150c3038344947b0f7427a47a58c9e1e94363871291bb35fc49c8a3d0e621cf44a58da9129232f42b78daf127e25141ee835312a218846c988bb02660a0c48d8d6f04b22acc13a88fd05be08dc46e865b188e21944a188310fc236c626784f49b5f16ac65ec939197a246c6d6c283117532f66d48949147a1cc435c8459127e096465e828105fe08746b781aa997b096451e873d129615e421c873112a2188449c8d7f128a065465e88dd08a622ec4a18c47046e23f46d5c17b156532f616f8cbd04ed36a651e87310e7a24e46d386b1085e22ec141891b128229026d3c5950d71369621785689b3b1b1c6ce47e786ca154c42187e6992f1f8c2e78c969b47100c20f4da18c42310c38b86c71875367e1ee85110bba0c8c5788a950a5d36763648a6a9b37225444d889915261fbc3fd853306d6196c0ae8039045a06a26ccc5210d41365e25784209b2b1f844a1843f1175364e22488ba8f4b0f843d24a3d947a28644a54d918d1a14d26c6c67d0ce6087c3234a3d917624e451e823711fa363448d8d8582f636126bec12d09e528f63af893f1b22246c6c789490af235fc4a283dd0d6a1adc2d08439128e22ec51e865b10ba2a4c5338943188e2a7c46e85cd05be35f26c0c5b91b0128f649c8d7f128a22ec09986b708721d7c49f8d8f129215e41ee861b0c4225445a787270e52133c17384f5106a20bc3eb87fb061a28f432e4d919b1a22ea6c7c5950d69363614189389b17177c32b4d898daa12bc3824d87941e10426c2c2dd14e535f64a087090e0612cc2638d7c9b07))) (q (q (ReplayFast.packedGroup 6 0x347c4828221165a0b9c17d8e91144d088648285db0a221ce44c9896d114e027415382591012348c00680bf017212744c88e11087e2a9c40a82811cde21140c78161044139de12c85a10e721cc40b881811ced29fe2ca873713320d4c53f8e7d82e206040054a7f8e1639f42d0873713ae16544ef8739139a399c12c86b11a3e3a5453f89c1092a3a3c44486eb0dde1b145de83711ab6244a53fc0bf001607e6596871f147104c65af813114fe07e2763c2b911bd3b160998ad1154e20aa73cc127093a371e6e384f694ff1ce4398825914fe05c40c081831cef05ec76147d39cf225a44ce89d113c6276c73b8133061a0f742bc85df0fa53b0e4268ca51012218442b881b10161af41ee823705862f6253fc6b91c2e114c35c873904b209e413a82a71bc21cdc3988ba314fe03ac16d80b9049e06544268ca510663384691880b10ae1af42bc83dd1d7f08dc2f18b74849f06ac044824e9bc3066417e828094ff096413c82750186374c0cc8a7e974710b47614a7f8e721cc41b882e51d7a29fc039898f136a269468b88e883f304c435c87390e6e1c2c5af8e7d1cce27344d682591746275c0c1827504f20a9c04e845313822a9c4158de1099e3afc0058259030609e413a86b90e6e1cc405c8021005a385c0d985491d8607e41724ebf832a2cb40448bc497471cdc35c8ba308a627025d1c2590e6e266439c89cd0e16399c73e8ebf13be066c5d18b5c9d7f125412c87370a963a3c444882d1bc2133c76183711a722aa2747c5750a220c94408883b167614cc728c09d16a536fe7288e6684d310fc2ed85711a2636fc54f8689026609a448e478192ae0a0c491413196be1e0409889569c3f176c69a8e5a981f06ac01181b08263247435c87391c521cdc2298e610262258c0cd8b5d0c7a387a098c6b908721c2c74784951cce0f740578c0f105613bc26787e912b2229439b854b0af23afc08f80cb02620dac18f832512c23b0c1b88d590d8a38bc5fc815d07f6152426c85cd10462dd4699820d0ef93b0e36e82fb04be29a4140819908561904760c5c10d41303e24a8a0f144a2cec20b8e07181e258275fc579092a0f745688dbf105625845078a25082e381c607c31f0b9a178c2a4817f11fd1e0635c84390e7238a439b873116be0a0c0998923126a24c41ee84531cc2125456888291056210c51287810cfe1a1c362837105f6097c140818f033610b44978a690af2303a75ec247008605f40d94b2d84c22cb2714ce2912551e0649386e70dd617342f185db1a720b1447d892d0dba236c0e2817f048e1e0275dc04506760e02736c283015e23fc1648e6d17f13ae61768133061938be21f82531c5d3ade2f18afc9cc339844944e2f815e12547174eb5925e3ace14189629d63066c2b38a7d0501379e35386210bb615c46f3865705ce216c14088431d5f063c71f4ead925a0a0c4b04eab9b4e233a754c075026a01cc1868199166d3a9e35382ef0c561c4a752c045030a06ca751c4390d713a8621786b89d3f17342f185db116e2f944664d87825a125c6c34e9d83063a6413a8a8f0d3a151401688509bcf1afc2ed8de69d37060c5514e9984fa3a5e0b8818110a13a5615387c91a713a4e37786eb0bc61b1445b8d5b06e13a4636283709d1f25ac72f8968952309745484e8d81723a12745c5db1a79355e3cb8d56902b02ac251881508213a2605584a317f134a637586e90946178c6944e8793962246448830c9d0b060413e4e83860a2972740c2c3155539fe13a8279054e02f4375849d116939f673d873d129627c273dc9e90e6227aa73cce77046e30dc4b44e77922e1cc448c4e7592ba08dc4854e7392c608dc4884e7192c208dc4874e6f8bb6396c41f883b0eca22247034d0d8bb6343472d4e6d8d2238ba735c261109939a64b2873d12d1399e4b5873712c939963a189649c5f38bc1374e638072033a730c28312b9397e39886b49cbb176c4664269892a20fc41d876511122e0413486ee9cb7176c72b4e59830605ec4668aab116d395e28885710a61361e6c384f09c97176c35f8e4a9cab1a9c60c4e5392ca394614189309c9f2d2c49b4e4d850625a2230c6b908c21ad2725c6e71c831a9c720446188c21d1a724c9270506256a723c84905062132722c5b90c8d390e04e8d209c83188444188431c7f14442b885549c7b0c4c18784149c770f2c3a88753103e13641768293061a081c03b87589c73011c0d940df8efa1e3c53580df0d9a0a5271bc2d3129a0bb44b341bf8fea06fc3ac4e3589ba1b6c3954e3395a62ea2610c6bf0d4e188457e8d3d11060c0c6104e31892a1baa717c7b90ec21d944448c169c5b098418c4089835602240d74e2b91b60a0c46f4e298506257a713c0e7054502a605980a9119138966c7819b0b2a158438e8e130cd606c25f6c21d17d9388e24e8a5c9c430b2c15e896897271afc5c94e178b2a1ae45ae8d8f0336385c0d88af50cd6066c70fcda50e3b1a7429082810e3a190a5aec19b085e2d7270ec51b030a05cc70dc3190ad13866192857f0cb621745078a931679385e2ca8e158d7210bc709c19b0b2a2abc5ae85690d2a1a742918281194a08ac02180729c231cc417d82e4983723a460d4e0f936218042f8898a9be7165c6f94e0d8dae1b846684e0b8446089c0ad4a778db629da547c179151d382615a82949c0f) (ReplayFast.packedGroup 6 0x36fa4fec9fd1919347668e8b3a9b7f1b443958727045636fa4fec6d10062363c35b8649034e2d7c4fe82591bc2115c2298d790e4e36fe320839b074a16e4380870305be13225d2c2591bc236fa4fec6d10d6e10e435a856f0f023ad4288845708a638a473083dd064a371c1b580c9019627f42e68a9f108220fc3dd8765167e104c59d8691090a1c145d28dd1854e247446f826f02ca0b8447f49fd87ba1b44380848513f9371e19283dd0fd21fac5078a93105a14bc2e68701090a2cec06384f6991b00c435a86b70c92069c5af899d044225a412c8de1191a36fe2168bc8991b15bc17382fb06e2323422b845313a2271445888f71b7229cc16d8917046e177c6af4db982e236060c088569abf04cc1ee8d5e96d3177c0b28b691cad35e621686b69a2b1bb44448811107634aa660c2c902ca09ba5a0c57f064a204441d8b411c052f0633f86e8968309ac5a141a780622d7c4618b39119a28644688d8f119e069c5bb88cb054e1adc21c86b50ade2f0446a86d10e0617345a088bc9783069c5e088b916ea22f264cc0bf10a12f060d384f3857e22f20d3c0311b1e233c35b84391432234435a856f167223345af88c309e6235436888bd034e1c1438185cd1682232c27c872b1b021c9a5a0c6d11781069e45e86d1119a1adc21c88d111862ddc46583dd193217342ef8701116e121416e82e1117222d409684f71056283c5a081a69933230c46888cb117a1b4446686b708721ad42b78bc1974a2a7c0d34ba587ba20fc41d883110be197432a830b0c36330451e44f3806228644688b39119a176c6c788cf0d6a15bc5af88c316ee232c09881a794ce2322098c4951b722a7a018cb5f0e621cdc39c80311186235445e88d111960f740988b75034e23342d08e9d174a22d416d82d106e21b1427985791c2e233a5d2cc0308722dd41ee849d025a13dc4158a251d2513ce45e88d51d7e22da0d3cb7516be230c1ee857f0bb6069c46484f3087207e445a80bd1d320b6c16888b706e208dc3628bd889e72d7c461857f16ea1ae42ca88cf06a614442794b759a720b0c437cd5b116d13ce2ed83dd034e23243e980bd116a127409686ef111a20c451c84cf09e51f4e6aa853b86921a7c13c434982e2060418d41f9893a04b46e341a787ba10ec0da413196be00c4461873911961cdc46883dd117a1cc446a88b9057e04c4464843b034e15bc2d08e5d0369069e39c803111961cc446a8131119212545af88c3087622f445c82bf0e6e23441ee81a7033607e474f86ef111a0d24418830b15a10d26377888b0ff62dcc2bf88cd0a36326432c41f9833637441a48d430a362e920d3c7390062232c39888d50262232424a8b5f118610ec45e88b9057e1cdc46883dd119e15e40da85cd0bc6176c74f88b7119a0c7c0bf85430d2a1a6c34e851d034e378432081f9105613bc267826984fe1cba0fcca0f144a2f020dac49516e61bbc185888d10622b42098ca4316be00c445e813111721ce4465873711a21cc446a88c30ade1ac42d08595119a0d4c2ed81b5093a22d405d81f910a106d615f83dd16e61bbc185888d106235e427941318e62235445c88bd057e1cdc09888d0834f168439b88d1117a1cc446a88c705020bec38d8bc506e21a8404486c50a7605fc74f88b7046e2dd2098ca430ade1ac42d08595119a384446740318e721cdc398870b16be04c42b786b10b4216540da8e491c521e047568eb5089214441108dbf07ba09a42ed8e610fa6345405d8e4d0506358405d82a71ab20b2436e82fb04be21bc15088ff034e038c0e2817d00b200c44314e4d836a1ce47148b5f0f0204c42d0873104423ab42ca8eb50e161cdc6df82691cc21f4c22483dd0bb6345405d8e490d6215bc48e8e11054e34e416186dd05f6097c15088fb17ee069c07181c502fa01646198031867e00c2708c5db0a2235862018d558846108418f84851b7214ba68acd15123a236c1628e789a2b0a0c46f82cb1cf129fe2118421077a0d1a3e9c731036a0884098859516be0d4c3c087391c52112475a85a11d5a1ac439b8e47165a0bec38f8371086e1f841fc8e6119da1b1424a826917f202bc49842219c9a24d20dac13116be29fc73b8a73054e347c2ca85a10d6215bc39c87310e160d4c0da8221138a22c447b82db0172215c3e98b0185ce2cb2110c0bf03f2215a0dac3531a3e027453982a704b21ce439882211aaa39bc2ed81b505ca384468a86dd165a1a2465280bf160233844dd844310292c061ee84491cf2237c76288ea836b1ce468f8a73054e39bc2ed82590e620b4405e80b906e23b0c3628195165a1ba4173871f1106222421b87c110761a6c0ad81b505261a3c297832512162c044ae83dd1ac139be04e89611392243c1ee84490bc63b1473c89bd017a23ba6aac2a70e72356c16d83710d8a34544e488ef1a2e26f405f81f91035345639c85db1a2a272c4788d2387ba112473c4d158bb61ba4444883b0e722a7c58083dd089239e446f8c6113192c064dd80bf03f221824c6c5db0dd2222441d8a9f111a20c41ee84491cf228f46bc88ea8443347c04e8a73054e1ce44c68957114e25b44c98997132a04cc28885db0442075c6ad82db06e223945ca849d111e2224445879710761fec4b780f7023214bc58080d90766005468a805304663552110c9570e72264c0998a73054e)) (q (ReplayFast.packedGroup 6 0x7c72789b90a9a170c40c401f8b4e290c1b38a190e861cf40188b5f0d7e007c1738b2d02be239471487810516069c723428b892a112435f869d04be0dc41768ced123a1bac0578e2f111205744088b3b082e258418f8544834f38a424a878108920b9c140819b0332091403980431d7a06cc0ae81851cda3ab448e88fb0bd20c040d3415f803e0b9c59686bf14321d0c2d3803116be0964140819b0cc2057c14589a50b862182145c2590e7a169c145896d10990a2e24a82590b4e06042758a731a3e19bc12282a7005a1bac2a488891d1e26a20afc5a7131e170c404401f8d7e0d9c50c87430b4e2d7c00f87811326255c24a81330a9a1dac404401f86ce28643a185a716be007c714854d02be128c6708d1f036b0604430415f94321d0c00f895f16be0d9c71485a70a9a1afc43081810ed6347c0928ce0803f0d9c22186bf0b4e00c45af849502be225444d8a0f144a20c437586e70b9a06d400f891d015e099c20b8b3b1cda0c7c5f28960803f0a9c24a85a7050604cc16184f711f60f5c00f817d02de391a0dac2a7092a096413a8277030605ec04e8b3b12c20b0c487415f8b4e125424c861b16ba0f341b386bf148628640188b5f0cc21a9c31586270e2a057c0ca854d0886239412281ab02ba05cc0b78ead1cda23ec19285750bd224741618d1482bf134424a84430d7e1d0c39e85a70c920a2c723815f050604cc48f88a3189206d427b81851056289437586e70586173447d8549004a2b1a0afc00d09a2125422186bf0c92254c452891d02be2a1c47f8c4902fa06d40d9802517d5057e057844303ae0b2473686eb17f2057c44483fd0ea620443fa89fd8642105a145c6a904ca27f44a9828b109a1ef40c084eb100e347c54383210bda390a4fec259092a04cc3b5896d892a0e8c652831d062e0e843718d5b10160b0c37588891d1e302440d476b830213ac74a822d15e519861b385a716be3ad44d5854d1066170e12284ea8a9b09642e1449986ce110c35f8a190b4e00c45af87130d061a9c24c8b5d12c63ad412c854d0b8705c40ca808912d9153641981811a3e3a547448d2489d706042a644998d4e169c33584991d6a09642758199032a191c2e185c10d4220cc1a4854d9a3e00840d944eb835606c40118171106512662d38e1513f50d9e50c87430e7a169c0188b5f1186235c45e88d511961afc4fe88b9159e220c444888d149e1fac408883b1062323424c84cf174a290c46483670e261a9c56888cf0cc22d721b3c8c31d46290c46484951746135426786bf117e227c462861b16ba233c5dc8ea70c4e13ac3b38a6b1a5e1dac19080b5007e0d9c2a6836a95a3169c751849515a12ee635f88c3117e227c46288cf06a61a9c75387e10e26232431384951746372427b4ba59186231c2d382e705da2cb41b8825f0502066c0cc824500e6233c1a988510fc2010c46481b302ba06144668a5b8aea14446264499991a169c5af88c314321d0c4658ea3159e22344188883149e00c446b873d11aa1afc45e88bf113e23145d28bb905ce0bb4178830505de0dc427884f504be12641ef828114d6066c52d4bb9974a186c5dc4c8d8b4e28643a188cb1d462b3c4418a4f0e7a23544fe88b9117a0afc01888d70d7e12242688ba50c3629741828bb98e2a1a9c5ae88ce974b1c5c38882e705da1a9c1b888cf04be2d5a5aecb5d0d712e8e1ef813509ed2b462d386b911ae1a0c353840f119e0c7c1928b5d0c6e23345dc8540959f286439e88d513fa22e445e82bf0062235c35f87431196169c3758495148623224fec03111ae286439e88d50d7e1d0c46588bd16be1aa41328b7504b20a343de87bf159e27f444a8a251cb22b425ccc45311912b463758e7f092a2322567c259118e227c46282e718da0a0403a8ace93fb169c35c84390e7a235435f87431196230c45f88c508a6232424a86eb1112204474b8d1f013a2cec20b8b8119022334190868313fa201c3898a5b8c4e233a4fec5a70d72060c62b851b0cde17f42a281b3004a114c1a2498d86460c9c505496d973206ba472ce49118d229e016834489e7235427988b8836b08843c08ead1c523ad47308325092a15d40da84f7105620b450787eb167603241b541b5864a032c0638d1c834f393c11087811d5a38a475a8e610d7e0c9424a85751a2900c64a58031036a229c4f48d8f0d6e069c6468e52914f06d40d3803116722d7c6f688a7129625944e689991ca61ad435b8d8f0ade277c47282c30bd204c453389c091cb0964489817b1ab629cc74a837119d2114c5ca849d13823a3c44448a79296275a0dac1a700622ce45af86b71b1e27f40da896116ee26544e483dd026610e43248453174626f41b88d39092a2b443628a5a836b27f401886b708721ad42b78d8f0c92069c5af85db08ae114c5d183710d8a2634453896d0f02265c4c9895713222e9428881331a72125468882e70dd206d46dd8d1514ba289c441888f1112027419589050f82210c3eb879710222dec64082db061a1a4434183fd11ca193c14980f7023215540a28e3a931b0dc436285db131a38a44e5895f13762a7c69c883d1a5126361b886c507ba344c4ae89bf1cc204cc69c8353131a2f6469b8e749c9b1b7417d87289c2318740dd85b69b8f3a343e549fd80622ce44fe89db1b1e1adc32481a71d5a323622b84531af2) (ReplayFast.packedGroup 6 0xe6c30c4ca99c7a34ba5b0cca916c1336e6588dd0988f05446bb4c3b8886311a4c6c30f131904c62ba8130964b0f346ea44738d9e11ca4bbc3cb18751d3634d89768a9b110c2a641f9858a07e21b1c3631b9504ae187874c810304ac040489384c6224a3d6c7ad164933562c58e1c972b0ae45ca4cbd8b463a6a64bc2db1a1d32363618d2699071b3c684414984aa05224b7c2c512dd212e123884a953f15d454f4c4d8b463aea624c5a31d4920e628d8838984734e46ac4c1d84c63512087c6c9021d304e732895e9813163c6fb4ac18bf62b025f2c0bd19f9230636c88c0977324246114ba5928230724c5c9b113152e1636f8e0c929b0dc44a64b0b9372001c58547e587f60ff43ad87e50ff20d3466d4a8d8e7a2a325b2c18104f12cf641b8532963330dc3824b0b9372002440c4b0788ba0d1257ac40313852bce28885750a611f9e01287e715a30a0c567c28712cd2a260cd866e945b010c4274925815e228e1928412909705f460947e7804a24cc144891c8f5b168c58c47818b46150238ec3370b462c1a337c58b1ad50f2620187e1079211d462e43c99486114c20187e118ba107c23f85390686350c51f42678da617d43814025804a1c7201ec5e313b500964258025006a1e042bc86210d4e1f9c01e828307ba11241aa84e50e16254c4ac8ead04ce14442e1896911fe19bc4ae80af064a15343158e2b05c2228c11683c915e2173449288130f5a284c1b58b850a6524961928b3b08261214344870716ca310a1e4c85d10be283c54987eb07922d02451c0af0cb6386442e885f02d2058c5078cd51681212e3c085790c421f9c01e828307ba0d542d08a4312ba02bc451822d0cb6212c1738b2d0502391c34e8b24914706ac60781731c8d212e2bc86210d4e112442d886710ba210c5278769141e1c4c38b86870d12154c208841306b213a406740258f0200f4451884b0b42290c59c857905060f74224835509ca1924385874712ba02bc0128e4702e632f2425c28312c20d542bc86210d4e0a0c1ee844909ca1c2c71f8845109619bc54987ef12ba0f2454f48a38f0215e431086a70fce00f414183dd06aa20344098843149e1fec71f855515e2143c34385cd0e260b9c59689610b422c9418b85408fcf1e041ee818f032a1c7435386210af21f9c2d088a3101a204c42187fb0aaa2bc428785cd176a391a451c03d05061f9c38584e50f020d54337895d015e168438e8579032a063c1ee84491c8e009631086a7030a20bc2aa884310b62bc432d85cd045a00942a4482f8a1e1a3451685448fcf00f414188a312c10f26288857f015e0c9465187e706d62cf401b83c9105d228e01e87810afe066c0c7828307ba11241aa84e50e16254c45289591d6a1a9c3108e3f0cde2114425895d141e2a4c3f780af064a2a7c1b58b3d105f00ec0b18cd48e3b3ad432485950336363c5ae86b9085e15a47098af50e39170e2ef879906cf2a5457842678c421afc2ed8af11a6621741338a931cb503260448049035d00f63c08355007a15bc2bc857f148624bc496819b0a362c9470e8366807b20bc49680c90a221a9c310803d0aaa063c3c089271146247c49283dd08920d54272870b0cde24a42e183251b3e24d4315891d026632541b8825f0dae0be414082e700e6310c38b80750d121b1c61d82330cb621745678a930b9a2a7a01ec0c90c4220bc49687811146247c49283dd08920d54272870b1096210c3f7883110b62bc432d85cf0bba19bc494832506d600f40658a3d123a08cc61d42f984be066417c8280819320bc49687811146247c49283dd089224bc2ca8b5d1486186c49480c9105a217c44b865b0caa2474119830304760c2c2e785dd1876320a417cb390b421e041ee844906aa290c494882f0d7a1a2435f86cb123a24d41b8813315122b4475a8621159e196c116823711f605fc16b85491b52009601281b2959f21744328a0f1062316427b8e2b090a2bca544c13307ba11242e686f918ca182420388fb046e316c32e8e2b10ca038c4188db1090520be2d08a4312522ce43c083dd08922a2448e893502662b3c41786f90de23194304840711f608dc62d865d1c56219c43287d7106213d4267848301c60dc41558eb8905f04cc3c083dd08920d545688eb515e220bc42d84f7149e121424b8c951c560dc436b8af385b21c1a568c5a115a12b3e2d0878106aa17345678eb515a3066c28d8b0b164a386a567c5cd0b42290c4948a89123a04cc49a89271146247c492878107ba1124310882f09ea13dc2428497092638ac56788fb046e174c32d885b10ce293c3eb8c43192a3a9c18083711876097c7544acf82fe0b846c9482f8c4220a44178a4f0ff6310c181865a95132ce427286490e161b943a34977883e35d4210496d85021a7c21b478196be1e023ccc1650bbe395a3b5c043036519be521840308a616842ca83530cc31f8462e839908ea2dc46a3841e8c57144444c8d9b0fda3aba2e1c4490d7e344a2a6c127092e2a241a7c0ab167d032619283dd0afe1fac408883b06d60d94064831107920d3c7018c81192d13ae5698c5289330b4c54843678a3625da145c5751881069e51286ee82bf06ec3cc401f86ce169c5af8a43003e2684730854d02be25d200fc36714321cf42d38b5f003e08844da854d10ae057e2d385c2803f0d9c2d3803116be)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1416c87028f3b1cfc35b4429847608cc2e785dd12ed0e7e03789b505a6096c4d68649073e0e546ad82750306184a038c94112b626b4038870b05fe325421489aa899b1e8463644618c3e1e0a1f0c3e1197110a61e883d503360a0434e856c879f176c2be8d2880df01bc4ad439d943e2a7a0e6c3dd0af212544a4416b955e26aa001c0030f3a05aa037c1cd128201bc15f82c3124e356c48441cd855e01ba0aac1831a3d01be1ea83d3073e0e741ca806f174a29a437289ad0c9205542b781cd135615dc2bc89b108c2263a0aac3cf13562abc0aa43cf935a23941cf839d072a01bc5d28d5b1212178c11b83d507a629a46d989b8832f08dc2f18d3c80df239412c8e431352060c13c8275135a1924038806f0ade0f3c16d8197032a093a1e7c8e51c8626a412c818304f201bc1e786e5051e09d417287cb032a32f21e7c56f135a0f441e78c4d1ba6263c0cd8579135501be37288e5051e390c4d488c704b2060c13c809d085226b41e8839d00de0e7c1e783951c9206540cb8c1b02721f2c62680bf131e26842218d1719f6128c5fc89a5099a2224341845714961abc4d84e4984b2060c13c827500e20e7c72482db0172074c60587ca9c93231c12c818304f209d41728cbd1ba6168414489b0997b09640c1827904ea01bc3e580c30a3e056c65e81f5009206a2721c155135a10a42ed86e91106293c55789ab192a38fe01889b88eeb02543ba4e3d9672300c22b87469c5f115c6014aaf833616545574e2b8bc61ba253cca7918a52b9e19285db081e2b9c3734e1d8cba2d0442f4e1b83062aea674c2d304ed323e0c48b9098bf04d43ae4b47813a057413e4b0782f629ca214c39d073e0f4c1ca83d50d8a1afc2148ba4935b256c0aa801f1359185654984391559170e169827482ab05544d8442994d226e21e2c9b106cf05544ad41cd83362aba0cbc0b90f95055614488c6818b065c30a80c512b60554214896a82ab38ac48e895312b2229444988ff12c61b5c16c83c512be1924310819505f238645968e2f00ea0b9c4b085710f32317c2e188370462293c70d40c58c2a065c583870b0dae0b641e28e2b04c619240628707090a13142638c1d06ce2d1c29281cd0b96055414f4367924e26944d083671351307628f8e1c86cf2d7c463898f026610fc0578c8e818b1b5c16c83c50b9a03144d589a5183a131437c89a116721ad44d4856f0b56263c54f83dd06cd307636b82d90e0a19241ca839f15e20f4403883d304c600140ca8c1d038e056c34d843716be1ac40644c1d832a38bc3094af182e605bc30943c58e7e12fc382415584561912062c2630dae0b640628b47039a0a7c17385250d42224c71585cd0bea05545af842b15e21ae42b7890f1ce224b44e48995119a0aec6af4155818a2d1c13186d70a4a291a062c89305b21b5c71582631b52131c39f87070b9a181c1e283bf1c7e1a840aa815102b20a7c062841f0d623072062c2e7018a2bc44878e71125a27544e48995057615e471e40c5800a16ac062810b027a2a646744e3f9c562d7c2018af1121e39c449689d51392265415d8579160238f66af88cc95e338f42b886211c7e08dc73a8905153e20ec42f890d07ba2bc271fc5710cae21745498e3f18be242c54f89049c7f24a454f89229c7b24444978e73137e272c4cb816516862bb62bf83dd15d936c611b8c5e968f224c16c86d71c56098c002800901c612cc151806102b228fc06244298dae2d1c16c82630e6236c438187050966002429285b90d421c9c21486b6968f0f541e989b90e621c9a583c1951c56098c14082fb168d1856715819704c626d44f18893122e24d44b4861513b62c1c71e8155050118564da88930c92147c30a4c5f8bbe317a71ec5df046e0bec4f8862118bd18560b985a10a8615141df8615032a1862583c19713c638ac49a89b51126245c131819505020bec5834e2b85a22a42583c969046e38ac324800513e2188462f89db02e6168459c8c030a8615142308747077e2c1a62fc7990ae2317a717c1730b42093a715c5cd0bbe276c70ec17314a5386e1ed8da09c330be40394e138e8e363a0cbc523032e165475085689a8b351472b4d0f813a343a600c7b70ec2284c4448b1c97db258414188cc9763210c5278d95190a0d2c6004adb832e2ec2449c00515b60b545f6889300be2fbc5d94bed9c260b545f68bb29c2b27644f385db13d91fde0bb860b0fed37de2fb8df69c27001456d805f00b2002436f81c49c1b18342fc8008946305d45184df78c1600226eac931188624ba6e8c5db0a6d372e19884c3083d372601783169b631cc43688da98e060f0c3824a81950209ea6cfc8b30e7222aa6cdc96b0e72257a6bbc9ef139e1cec4f34061820a042404280609aeb096c13b4adb85aa038c370887f15b535ae05784109873028461c4d598d921344388864b09dd35163108c5e9a6f19ec1dd86749a5f28145554d29892a10f45f94d278b02347619284411c05344e38a82170e21216603588589a2317a41928d149a1f283c5128e06982317bc2a14c078b7e301a266c4cd18213426140815b04460bfa371cca507460e8437145a58b4a375a67eca911d1a215a5d8c2630a4605bc5d84ce9810e06b2623c0e302111e961e387a496c300d45b04c1d800a311a513c2c3144d2d762ca8b5c8c33149460e46118c22) (ReplayFast.packedGroup 6 0x1646234e619cc2232277cc28311953bde1418acc84070a1414188d28397224c26384b31ce621442fc81cb04053bd62258bdd11913bce34e82789b4b14746d24ef18a3a17d45da4d97880a365a777c58b0a8936061538eed04fa2a446c04eed854e35d469c4eeb94863bac5334e9184f2060c7484ee59dca100c5af87e11806138c1cc84af1a953bae2d387469dd322246c8c83b102236442074ee7813a09f2772cdeb0d713b8e11b85df14a925fe2bf85df07ba25fa770c51d0bea150a5b5c57316d53b7e1168237036616a44f34e9589aa3a52035c4f7041a01aa76ec2370ec63b6e52f830c99ff029467f4ed9890e33d2576c5df046e2bb46164e839542258a19fc89305aa1a7c34b840506360a7c19f81cb000d361e48b82af11f9342e19d85489653125c0968d6f0d12361a412c11706191ec621d87628f4b05d4412418b8dae0b6464f84b3098e01740c58b29000d0c2635f830906023a0a184c6bf175235bc44a83091a1501ae03f806b0f4a1ec411f4acb82ea2b2a76bc18704f5351e2578d469b0f1b2c6c38371013a3b4a62fc12118bd3b5601483469da7096c674490990261a1c4844e318c1238c2768c325154129fe53f802f08450dde1bb83529d9f0654596851f1a123b3614d815a9b6318846d84ecb868a1502764c1750dc52e962578ba49d8b0b3c48b4ec3866e166c1be4ebf87ae13da659c4d119652e165c289b89d7722143754eb990a618ba759c16f148206a2757c6210cb6216c4218a4f0aaa1a1c62141b582e206d2756c7510f3e064a754c17103022132752c57311093a8e71b89ec8f370c6c3cd4ea18e263a9c3138976953b14441928a9d0a6538c636b8e30979f1b2c5e74b658a462d9418e4e23825a0b147114df1845a37c274fc2a704f93a7608d81290eb13a6e16b8c9e90730ef441c4ac9959224d416188fa97d30c945498a0f17d22cea74ac12109e120e656085fb068a00bc41c4e9382e206044274e9184f2060453f4e898d721adc2c687469cff066c12c852302e234221e9ca9104ee0f4c13a43818da63662011c023005e0e0256cc0bd15b138fe05f8ca48f970a1445e43958d3a066c71f8394837f1f2c45e8285037d39e62608e729cef00b42a24e73800e00244284e6f8db21b6c004463d8c7a0bf43974be38db22f8a736c9f10d4e278a63dc6db18f5397639b8739139939660038009103539262588cbc9c630b5c3814e258cfe38c20dfc7cb1c4a234a0dec3b3002a06fc3a981bd038229aa4fdc24513f530ee61d8673012219d2716c4b5131538960188e24958706545614c1b9c5a306a69dcd3b0dd1390e34183250876103a712c7cb1c4a234a71fc58b0f5938d62ca8dc29c5b0c945a448e58c6e2392712c7cb1c2e2b4270ccd0317bd2b3656688bc95a3235c35388ce8f971f2c5684e0d9c6a262a503ca07141937de36887350e4d33962228ce49b97164431a856a9b8f18ec290856c9b6709946d98ced057e24e26d9c9690552253a6d2c5f50a8d35ee36c888086df10841b784248cdf162c28d8b150cdd285650a85349a8f13046664d439a86275c2c089989a87160c2be89948cdf1a841cac19b1c5a19ba1b3c40906ce0e5268bc6db197a1512668c40308a2372a666c0070012218265ec343067a32e600483169923147c350433f89860cfa62ec4bb0956262a626c9650be2333261dca0d0e5218e40394c1b8cfe29322d5c5ab133d2fbe4e48a9f13952d2e2d38a428f9700c43e58b4a95d32fbc57489f097df1cc439c89d0978b18d42b34925888624925d2c4c118612c3e2428b7095bb209c26c4ac5899e29722e4c5c902b52abe2018d7a804b009470c4a99804a383254ac0251bed224e0128892848b00941224007804a001a520c02517dd00260128008943f009454c4a0d804a2f12121c025048527fe0128a0c9373009456241c5804a07124dac025148101ce0128072936300944ff49ad959225a416488fe867f02ec19f84269357388447b82bf11bd26a605d83a0934b212c56e884e9343335459048c78b16231a19ac19b0b2e11541a88b0f0ad21484291898b066a213a3e5c6a30f96263e141896692b7107c0168420929312bc260898a9283107c2108ab51a8d2426509852e8f971a9c75987cb08ae24243858d8f124f007c3a349098dca165435a8909050639a2484c26505061f9c4af48e983362d742ca82f911cb38946d248c78a3633543d680c88f97369c3538eb28363022c04881b08e9b1654521462b9806275223fc31f172d0f5636986d513150f4e015884e866b0cd41f3837c87a332444f643c58e861ada0b5c9e115ea270c4cd835102d628e462e847f08ea1a8420f8421005a350a1cfc6d70e0d0e564e288f7098612c46684367898a12bc2608c1a82d7148c34d835108a228e462e84750e9901c64f085a713bd00960128367136238fc353816a804b00941e2406f953e2a5432a40259c7e01bc4da83d5004a2d744d58b5f131e01c46bf89a480e326b42bc86210b9a0f7432a885b149e01c41cf88e4804b01bc4da83950e7e269446383d107a61f844d08e3f135a256c5af898f02d618842bc802504b236ac4848237187623a416f8a911b8d0e564638b77134a0e546c789aa872b2d7c4c789ad07ba15e41e883d30fc2268421f8e3f0c42256c03789b5072a2ce44d483250a9a18ac4748c951282)) (q (ReplayFast.packedGroup 6 0xa9c16f82dd05a62a741b886cb05da224405584971ade0f2c53a8867003e2d7c70b88ad12fa26644ef8e7d1a3e030c0108ac1035e06cc0c7822d151a0c32560c56f0b42275c6358b3e94eb007c5af8e1712262414488876314ea310a448c2d306e20bb436582df054e04cc65386f71c2e23cc478823711212a7627487b305a60b7416f82a703d204cc21f87c50156125c14489af1c6e253448a86cb1ade133c43389e7130e09cc3d389d9153a00840614a9d915e26044d78a3b031e066c4f08a8d061a08b476f81b308c6266c1a9856f086e0fe454e4a8d8d961f343e78a4f02921e4c7538a17009a03da51dc2450351261e12c88e99d2609e23e2c28911e91ece0f484e90f6632bc539802b19761f12433c2ad087e04cc24b87c7046e3b7418687cd0f9e1f4452787930f12326c07b804f009a28cc067483987ba15323e2ccaf14e600ac3ff87c506e220e415582ed0d9632bc0998237061a1f345278c950e26186c5488b5d1a491f16769825b04ea00ac36b87c490732a4437b800a905b0a7c6578a730056053465247ff8ffa2a445398d850056202a3feca9104fa06040bd880a8f8f135474a8d6f1056283c5bf47c5952232923d9c4e903d20a243d7c25907a50ebe1d583af1b2118a61f287ff0ffa201c3b386c70c5113a6007892b03d213a437b87e7126113a60f4800f073f0a2449941e9801e22e446581e911a60b6404e801f073e2d7c46888b5118604b424b843b0f6220ac5078417167e0c7c46681830b422ce42a28a3b0a910b6616c88cb003e0e7c5af8e9911a222d446182a705ba04b424b843b1dba22da0f4c00f1172232c5ee82590df208fc45a849703d20bb427488ba83d309646d588b707b60a9c16f82d304e622d445d812d0d9607a44688237061a1f343e887d5149e292c41887130d5e193427b41e9916a02743d388cd03d2233c2c8819b1ba6030a3d3c5fb0b3a152401680c287b709641ed41e98ae61abc43e88730fae1e5c549830d01ee07a458146f984b2173e74b827889d30b4c1edce9704e90e7e16f823f1d310b6617382ed06e2096414082d319d209d40a5802b10a108fe16f8a911969003e00781cb12bd080e109855483ef183461841f38a360e5475841cb917a099414387e71ca6062e00f896680531c4c0148714801f09947308203001e0a0c09ec01f11a1003e007820303160dc4176813c8317080c007818b05ce0a0c32487471196235424a825f1672363c4668281119e063c725418b8406003c09ec2831196235456686bf092a2f7c4418a4f09d1003e132800f1cc1045e0f480ee820b333c41c8ac0801f003c77c40f9809a03ba05ac82709ad003e141800e81531ebc11f40a589260f6c27b402989aa2c92007c203118a22fc44f800f05ce0bb417882ef06e2097c00f8b5f06060c1414082f911a2230c0c7819b07ba233c31085790cb6216c4328073108620c403a85550f621d7428b8c4a801f2a341018029003e2d7c46888c301520b8400f88d116be230c1ee843b113e22fc46280f91176094c0f9889d112a226c44b87bb141e1fbc08288cd064a15fc5a0836b0bba029467f85cf001e09ac0b18c81141502961928a93087609bc05a80a50a663b645f4410582fe0412054c43b116a385c054812d092e233c3d888291056293c5078b7f188503e612f86d716be230c21d801f11a2062c0e588cd073e33c467785cd022e03e45a082a30fa220b444b81f7061a1ec4249813c83e71b2c27441058c1216842a18d930a3a131c2598e7280532a3410188b710ce22d401482d911761b2c00f8b5f11a2230c11b83dd020a05740b288cd16721bec2748c571132233c3fd857915ad041611b82530d96227c45f88c509d222743eb87bb0f8e0c341378293024204d405a80a5130d00a61018a8d116e219c45a889f117e231401488bb0d96094c00f8b5f11a2230c21d810503e609bc0ae8165119a168459c86f91b261bc463c8121026a13a444e88950f8e283c14981bb036e32a462f8c4a89d3310c38988e9119d07ce11b86cb0f661ee43b087c1149e1d943e8829318fe1c5464d830d037613a409a8ca8820b22ec1018a8d10ce2d7c461843b003e234412988b5013a09ac57688cd0b422ce437c81050d2a307c3788bb5183a0e5a082c2370d9631e408b8707020a042c2e680d100960a540f987a70f891be626384b30df239cc28e8ef11d9531e611b86cb1dba0c3424287cd0e0e31dc3e08a4f0c0e39cc14a8715080e31e2474c61b16b9219e09684970dee2d7c46888c308763b72014c8b7151a080c00f8b5f11a2230c11b83dd11d2219c0548029116923a617c88c311a222dc0ae8165119a1684601824f11d2063c46785791d5d219e46183dd046e2bb44668c0311d2233c2bc86210cb6216c4338a4f0f76310c4dcc68b04dd00a600f88d10dca03145af88c3116e02741358aed119a1684014818510a100a601484c709663b8473940558a3a150a014c6d70e0e31dc3038e7301c60424428802900aa151434e89b8951b2a34101413d846608ec116889f117e23146d088cf0b2a04f404381b29c3b18343834a8d854e0af445a82bb116e0aa41b8818b119a1b5c54688d116be0c1c0e588c30e0e10ec1ee857f0b9a3872677c6d711261c1c30685f91ce6038c67781068317224c0c5885099e31b5c449870719e218342fc813d1ce6) (ReplayFast.packedGroup 6 0x14ae11782350ef2285c3a88795102230e21b1c2d90c5a00a403588d317ba234c46a88c5117e227c0ae87750b861b2c37c8d85013a08fc45b8971116a04b424b87c71ade13441b1830d0f9a1f3c3e887d5149e1e4c5078a4b10621c4c07b8a8b0d5e13dc028807906ba19343144363916a125c096809d02ba10240f1823701ee23443ca87a71022292c4668a8b0a561aba16cc36306e21b2c316802900d6057416c8133087e09645398d1f013a2d8c5598891092e2ca41e58a7510ce2df400f88ac96fb10fc2048a7311222ca41b883cb1a3e027409986cb092e0b7c12c8ab314ea219c5af801f1c2e26644be89df018600b45d58b7d13ad2eae59c85a10df615225bece8f0a9a225c1ef83d91d412d8e385801f13d21d1c5af86b51672363c4ce856f1162276c4f183dd11ee188416d8c8700dd0b661b183710c5a00a446a82d9047e2d7c00f88b511862344156812d092e10ec76e8d85116d0d8e014806b02ba1c2c12d83628c5b00a4035862d120b0bb4402c15d0eeb1d8c2e188bb051225323b1c8d5051227b22e1c25b0b8518b6176870b06e2096c0ae836384ea0b4c16888d511ee22c449386b480531c2c204800f005222e41cf870b0812003c01483e4861330bc47a4251922a2eac47a40298e161b94014874500d609441448495087e0c2412c84d5135e22bc4c081330d7e057413c88ed013a2f7c55388890f9e1e1c4158895102213dc20b83d7075a006c1b18713061a193c116807f13ce2014750859100e10d8e17382ef0502066403980cf00ea0d8c51942518052125403588d317ba0c2426a82508643283c1538ee7082d094612c88c5113e125435f815d0e162dd413c827517be0274441888f1112293c3cb88111496105c357831f0ade14ac4668ecf0a8a152465a851b0b9a22d446781f9025a03dc2bd8bf11d4e0eb403c8b628053125435f86e500d605740148133087e0c2448282591a3e23b404e8bdf154e22243e7878710562254408830d09ee1c4c3278b4106c6033a014c4950d7e1b94035815d0e16227c45f88c516ea2f7c441888d08b21f045278831118610ec5d183091d2a13443b1837105da1c4c014809d002e09e41288af9052a08440a18774805312545ef8883149e1afc176871309a210ec44688311746222440887c11702105c348832115f200a475082110b6a18b23b1c49516ea2f7c44688311d2a2224408888f0f2e1f5c462889f02ba0a3c12d827904ea027416782d1170222dc45a83fd025a25bc07080f70f1e078c3be82ef06190ebe1688cfc86170b6c13a876304ed01ae3858409036a0c2c035800f075e0f92576c2db04ea09dc0158ec88ec700ac64443af91aa09645af801f133a27a43a386b5167222c44ed88f715da245c0bd8b7c86171c2c204806b001e06d41f286bf092a0ebc5ba86eb111a116441888c30876007c46887470ec60f7459c830b17b223325c7c25904f206340bc86e283130b3c0c48274875f125435f870b081201ac00781b507ca04cc21f830904b20f2c26a890511da1bac441888f1112223452787d70ed220444188713061a337427b820d00fe193c5a08363019e027413c801f030622b41d789d691db0a9c1618eed1a7209d401588ec920b096421f8133092a1afc354870b06060bb4180870f129a1bac6ad888f1112222c446876910221fec41884f7120a2e3c32485e30cae1d1c2b786b4971f2d041b180cf013a02ac13b82d1003e23ca5a0cb5f003e2662482c9050f62007c4894905920a116622c8b8e91db356c548880a900b1afc33d867d0c36173447687128ab30b446578a73029632d21f2c8b90fce007c49843db86760e0a1adc5ff0cf901ae0da800f03d201ac17382ed05e20bbc182830107b610fc14489af130222bc4f6894d0d7e125452e825917be1c3c4418889111a0a0459682f9108620444188073031e066c4278c3909ee01d44f0800d18da1d4c3f185190ab215541ad834c87b7231444f88d511a622ec24a8bdd04b22f7c444888d1022292c418828105f201cc35784f7033601d474b88cf0eba09e42bb857b100a02741d683e480d71d1403583db087e04cc14489af130222bc4f686bf092a0b0c6b78a2717be13544f38883111e223452787d710621c4c18684f70c3608b4117823507ae0ebc56b867a87b701ac3a288d511a61afc24a82c317ba2f7c441888f1112223412c8a4f0fae292c41887130d5e186c2b78b41025a22d41ed86f904e632d47678cf3119a15cc4674b418586289c18684f71be22342035cb41087e04cc14489af130222bc4f686bf092a35bc26884d517d201ac4a64be99ab624525d5c893185d2d0646a88d3116e12545ee830909a213540bd8259168204b45be88b49683125435f88b7113e22fc4628d5b117601ae1578bdf1106223c4468a4f0fae20c4389806b06192b5e2ce89d8959b0b4413e4ac18f261e1a54ec893196923b656986e6875f1d7440284950d7e32cc27b83af14d60f942ea87b3864a3ba437343af8bce0ebc5d544e99d7e19e20f4c39f117106d60f484e90f662a744768125105a096437b8dab1c2e273448689cb046e0b0418687cd149e314c1b882d304b606d2416c2e705da0dc412c86d705a620b2476c7b309d223b416f8a911d1a218254ec7b303d20a244e741b5836a09d2546c2591522338413b47b389d207a421f81330f66))) (q (q (ReplayFast.packedGroup 6 0x275c43083251226356c64b83711a0a23ca185c09d036a110c0148e3504b2115c35c856f0f9a278c4ed88b10c4223dc1d7830b06e2245c36582ed1dc51f3638586bf11da219c4ea8c210bc6243c6ad837115da0bb462987cd11dd219e2ed83250dd22224408883b1c0513ae2f082ed09d50e160c183848f870c9428887c31526219c14948fb9c1e262c456c4bb0e01225e63e84bb0956262c7078d82800715fc2ed83250bc2128c16288890f92204441d852f0d1a145420a80b10146000c3a98e9d144d22462bf815d02f61f24161891490df380420a43078d7e1c4c52a8895060e37021c2c7410709219e54f81df0a65218674085e9111220ec54f4847846e362a2bac9e106aa15bc2ba857913b2279c3a085fb108e27fc5da834507360fa46c648478e8216742fd89ff0a8120165ad887c8fdb061c0ba884e8f9b2b4c2f047c9864a176c69a8dd08f8b310c6028bf082530b0409487c48f8f1d0435e86cb129a0b4c63e87030956383a3e2c23506191ef637488891076292c54f85d113b111c62b885db08e11e9e1618eb68bc30b1451a45d188821aba238c6bf18420c1c4fc431586220c542a9428d9bce176c1838c20836b1c2c14688d3050a22e412c847111aa36ac45b81b5119e066c14085e111a2174446681830b162924115824e8bc3066c3de45d184b219242f085df0afa110419286af10e6283c5498e031ca230b20dac47111aa0a3446982851172096401487c511a21d040da88cd03060e162fd89ff157506d6014847111aa0a344698285117209643e288d10e8236ac45b81b50ae614443e388c30b520fbc22a87a7031e06542e883851a9a0d2c18f8557108a211c5498897154214bc0ae85cd0eea2f3c33947c78ae6110419286af10e221cc3e08a0f15262a8454f815d03d6077c3ba827915f2027457d47c591a60a1445c88d51b5622dc0da802909ca15dc31082370ab223340c1877504ea1b2c62982ab05be27e444e8899112e22d42e685e50fae1fb43fd8a4b061a196c35781290882230c1f185a31002150c3f1850f069a154a2acc2370bbe27e46a286cb100911c614688d3050a22e40da8471119e066c2ac88d10f7b16443d3455983361c2c32485590bc3230c2cb83511369156635f84410b061abc4388873149e283c54987130c36292446685db16360c9429b8e03054e2d1a238c28d11a60a1445c855908e223422e8c04510a111c612c802908122dd42e888c308aa16a43d381950bc223340c18279196a11c406145e18b521e9c2b985e08f4f091474b81aa8bc30fbc2d484550dca0964385818f032a17842f488b7156e356c02286e28bc3144457e88831112210c41d8557179614ba2e8c6bf04b21c2c220857b0d5e21cc51286eb094622d474b827504f20b6c65a88b71d9e2aac46645598d7e0a344698285117209640da85771886225451286bf0dca1c2c5ba8c210dd6178c2ed84a3116e233445a818915d90a36014828d11721e9c15f85591c6a233a2accb5f1186007c46885791842176c2ac428d8d5206d40148265003e2d7c14688d111861ef471a88cf0f4e231445f8b750d7e15e46218c21112a17842e88a25100e1efe24686ea8f4f35fc46a46ad8e8630920dac6ad036a00a445c88d5050a35fc46947958c4215c474546f9925e23ec37c89308d5b06d418182ed05ce00a445c88bb050a097c469801f11a20a040cd88cf1bce156671788cc836b06d417682e704b2156445d88d51da60b4c36b802b053e05344284559836a0bb42ac462d8bbe35122acc8bb0b862352177caab0bd220f458141b58d7e06d418082ed05ce102445d825b0ab20b4445a84a30dd6222441d82ef02ba1ab44698183119a17a431646ad85de057418086bf05da22ec20481b50ab20b4445a84a30dd6222441d801f16be060c46888c3185a2332177c3010d7e0bb445d8409036a156416888b509461bac4448811111e1e5c441884304b61e54177809d04f10bbe46988c5113e0c0418282f105de0bb417380f701e2013c028804d18da1de43ef87e30f1a038420884150d5a1104197834d0502063c0cd8c41119d11c6010802d1a99038623883fd01c11e5625188c5113e099418083050d52347c04e80f7009a31b43df828c8df3178c610455985da22ec17385590f9118b65818b57119d156612d8caf050200ac2ac80c28a570b4c762436391760b3c45b42d982f605c40c0880a836b0bb443788ba805300a43858409001e24ac0da82a711961c2c14489cf16be007c4c989cd05b208dc1b189d1105a0b4c16f837118c2385c3658e8686c7273438586e50bc61d1c57e8d8f1672222441d8bee85b3110c4868ce705ba0b3c4e8874706e22ce46828325139106d6014870b0812003c49582d913a232fc0da42d985b20d8c014870b0812003c49586bf11960a244e7801f151a27340928a2685b300a43858409001e24ac17382ed128a096c16c43e58512232a1b1c70b0812003c014892b160e24320bcc17915dd0b665398caf050200ac0a5886080531c2c204800f005201ae45c83e5073d00a6014806b0c5a0b6429583628c53361448a452b887e04cc0ae84090ec60a243ba8981115e26bc36582591b0a09e413a8915013a0a9c16f87c5092e1f1c6b784d110ce279c3d389d902ce0584295830d0f9a1f3c3ea8a4f0f26283c41880f7069e13dc02880790c51) (ReplayFast.packedGroup 6 0x29fa465c74316d91ab6310803a806f00dc01a85568bbb234c00182510e1617744688c2715a1177645c800304a21c2c4688ad10b1a1ab435c84390d0619fc46a88cb0bba2dd424a8e2517f2222404e88111a3e390c0c188cc939301ac495425193920a24488825113921f9c1418e291afe24ca488c9c90512244251ac27504ee2a440158ca48b8f171c0ac85268edf20843b78040946305ec5c847bd952230bc3de491184a21c2c204891100060a3635389e103360a344c3491184a22724324870b00061a9c4168d7f122203ac16f8caf146216546d3842f136928c65488d249223385c63089cb11e236145af843f092e24444cb82c11db928a60038009194927fe73b897884a319243858003037e1a9c3518251126621bc49749d18bb6110c573849f0141094632480030d461a9c34186810cfe2724385825913a227b44f0819b05023a4c128894d1cfe0bfc157884f045608745248df3181e276470a899b0ade306a128c19b004a02242c5859713b2266c2218ae7094623d41288acc93a31924385886f04b2192400186a70cfe27243858e6d16be265c0cb8e3d13a9272600186a30e162b4470b88d293270ab44b8c497025a0c3452f87b090df38d470945dd95a2234c2c988c2814f0ca42ee886e803b029c00e494582e625123fbc5d30fed1f9634187e4803b0c9c00e494584c23b3a486c2611a1107ce2c581f280df15e403747ff994e1ffa482c4531dc9225e34e8b648fef1b3470847c78e82225a3e1c51b1ddd1eb61678aca8f4b147c3fb471989ca3bd2316c4b71a8d15d612e8a3087830f0476a45599b0a22e21e3c583078d13ae00a80528483090403944cd9886144463343d186c622e21e3c8cf179a230a1e2c49f0bce1b9a1d7c7a511b10e1639f8b38847716840c180c906e23bcc3d641b5830629ca056c5bb0a4d028622183250afe380c29780a1015a33d2014c5710c42176c35f8afd1a1a1e546998883047608cc1e38843149e30643898035028200a20cbc8ed088613ac0ae83ae82fb1aa427283d1078900ee1618196805313340c94003805206d4141828902fa24cc001803b13360e1412c88e90e82225c209c2730f990e160be81b5051200ec4cd80030052279c1838289050624cc6c28915046e1b9412c890d046e27642ef85711a8a24142ac403b836a0a240be82831266000c3728259005218b44f387410f8e0e1444b89d9054e3a8c16f82d311ea253409288e90e16102401d819b051900ee05583250886361448a870b081227842ba8511003a104c146401d809e059c01d801d18d1104e192818f128a14444d788af1302104c40688171026210c3cb8a130e322a7c29986270bd607b407b80ef091e035c5054413864a063c4a289af115e260420b84130942123c34883fd0f861d6c42287f90c4e1c624a2c51102c2052459e462d85120a0c4998d85122a1b9412c82370c5a09dc13c82a71d460b7c0ae818311ea27640928a29185918b6144828312661c2c204862d051924360c1877504ea0b7c47a812511dd18b614482831266361448a82370dca1c2c0ca819b185e278447a812511de15d43ba815d030618b44ec48ef85da0ab453c428d84b20a0474983d30b860b7c17f80c3043a00840d44003836a0a240be8283126609643b186bf0006279c14688ed11de266c0c187cc91df09640c18279013a09d42ce835508860dc40ca8c2f11ea04942f084a3111e22243cb881101e2105c068831f0a92151469685ef0d2a0744172827f05490a360be81b50512000c4f3828312660a34458c591033622461228e9303550a3614681b5051205f400189e713360a0c49988619d261f362d482450f9206640d547c98b52091471c80728f7b3a4c13e46f9832a213a238c19503550c2e596884e851b06d4144817d13c21d8c0da828902fa0a0c499825913b2110c1928861122a06260bd82751ab60b6c4a68d0511e9000e0da817d0ec60a2401484e50006266c14685a3060e0a24141893304b2060c13c809d04ea23b435f89af115e06243748883111e293c3cb8c9518863214753894d05e20c146ad82d1122a23d425180f101ee11bc0268aea83131afc2e685e302f22454617818906150a360be81b50512000c4cd86490ec600a44ec8e15051a0c1e19a89e0851b15c423883011841000e0da828902fa0d5414689e10336231c0da828902fa0a344f08283126609640cd828105ce110c32487630d7e26bc45789810e16276470a88910afe0c1c312800311ea094413e82a705b6219c48a80c7144d094647a857f013a30bc4338e7f05860942275c57f11da09e404e8866851b06d40be87630d7e0a24141893304b215e4146818311da09d461085e3122a062416d830b929a13ac47a428d8af219240da817d0ec61afc14489d91c2a11c418087bc82fb06d4014830b02fa35fc110417d805238d418581b505062d7c491801f1ca63ad42bc828d0d3a098412f8d651c8e308437c85cd0bb605f4529892c851b06d41858eb50506007c7298029051a38bc496430b805235fc12c8029003e2d7c71a830b132e26644ce828d1c5e2652146c57105190c2e0148e2f06150dc66e980c8861700a40da801f1c6a09641b8830b1a3e09dc0ae817b054e1f244f189db122e15e411b862c8f931afc1d789d51ce2243c2bc8621177a34f21d7c57f0f910dc622189df13d2)) (q (ReplayFast.packedGroup 6 0x6043e4486f8ee6114400746f98b2a21bc49986f9001e1dcc22d8259105b0cdc2d181830a8a34fc34a851f1c7d1be62ca85dd0df219823f6c25b059e1fb413a46f98b2a27643b9859513da003c38587af054e096441689151ab605ec13c80bf109e39fc4f08a5f13ce16a412486f8905b16543b9800f08b62b443d781d705ca16544f685dd0ee61ebc1538aab111e1f5c416800f0d7e1eb447a81251137289c18689e7045a16a474986f984b209e40d580bf0df120b62ca825911d91f0e0bc8c751a16213a3b9c595113a270a2cacb5f001d15864ad841f09d70cc465c44cd8ee613aa24cc69b0a462252146c6bf149907e62b884cc80530b4416788d8801f17740078661001e1ebc007870b00520a340fc44298d96035426a8af71c110a364c38945122d00a60fc802905a6003c38582591162261c05f8273109e065473f837105fe16b40368049147507e600780291386000c385828c801f00a43858a55001d01ae141806b1c51003e014800f005217740fc83851672060c39e85c3129a242c4dd89c1085226fc3e18c5712f61bec016827c88531654475813311de361473a41f983f200a42ee870b12261bdc4168499129a1b2c48589bd115225cc4dd89c1026611242148561137d165616f8e8d152225d22b0cd8f0b2a09645ae89b50ac23ac2214c57f07ba1884621889b113220c43fd8a3d1b9e10a432d490b84a2000c353825913be2d745ab8a7d1b1d12666ad84991da6249c4de89bb1382242c5f2857f1cea177c47582c11abd249e12880030d4e385c4ef49139afe00a2416c99104a226623cec6970da61b543ce46ad85ba30f20fcc5dd03f200a2007c70b0d5a06fc6bf800e8d5b24a412886f7126107e6141882d00d635fc495402980521774330802903f2244c3564917817e213a356c0290d59244e12c818304f21c2c13a894504b2227445889c3053a38fa47bcc431d4e02a2479c5ed0bb21fe2465c48d07f62fe20fcc02903f21ab644e89c3005217743858283126609641e988b1130e02fc05e884f11960b922fec0bd159907e601485fd139e27b44ec899b11e6097c2ee844902661afc457898105060be449983d300e60a9c16882cf00ea23d448a8b931c4617a4513888303f2279c52783d90d5a27843538ea091e7097c01488ed85ce22c62ee8283113a0c2c49989c3030202fc13c45fd805217f445889c30bba1c2c141893304b20f4c201844f130e299405f82e50616213c465c19505fe378c75948b18052227612889e70bba0a0c00189330d4e22c44f045fd805217744ec85fd0cc30a0c499461982ca2baa2fec25f005227b435f85dd0cc217f44e18af5089e29947488d5b11ea02fc48a8125109e3a4c2f48e81144e065430c83711112279c55b856f0b2201c441d8da30a2236d22fec2f904a2279c35685fd13c11ab60cd859100e63a4c044466184be00a41738b5713c20c2c2fe89c315ea113c05f8e908bfb1a9c001452b8bfa15021d7c5170aa50dee0df800e80530dec014870b124e2ce21bdce2f005105f60c78e54821702ec08540298bba0a0c01485dd06f624d4229840313b61c2c12c89c90d72299c0be8a650ade27a447b8125075e3a446d38deb017e278c3f088570c42133c27e8a9102e22cb40ca8da305ce0f041a38717077e227444c87d70ff60c34423822d122e14ac57781fe875f0a9c1608c8a86f700a438583af125a114c2018eeb1486299c6d388cb0ade37ac4ea89d70fc213f46d188950cc22cb40ca8eb31ab60bfc036837a8cc31ab448743af8cc20abc4a682c500521c2c2298403075e2b2446d889311e623b21d7c40308a60b1416182a713923bb45398a65017e0eba479c4b9112b107c4ad83168f5b096c1688b668cc300a42ee870b0cc2272471a840308a60d4c4978d510d721f8412c8a6713be15bc2678e9109fa176c05f8da315fa20cc18f888311122cb4527883b05ce14bc3408ba88cc3100c229870b0a961a9c52f83530cc222543d688cb024a23ca44acd5112611eb61a987e1099e114c38586610806096453388cb09fa39f47488da312b627341a38b2d032a0efc1738ba9113a22543eb8a25061a2aac11689130f5a2a64577c15912192b4605e853b14c92b3629d8e90939b02fc00548f39262299447949c988a623b63308e8906a5198622984030cc123964ad80c0805300a4437c2830bb900a656889c915a21c2c01486a7159a23b44df88e510dd23b6353825111da278c47289e891db0944476801f13ad23b612884390d4e1a0c12c88ed139a125470c8325168127364e689cb11cb169c0cd88e516b900a600f802895db09f413a825d17c92b466a88ad095d717a45c14ad180521a9c22b8acd8d72369c4df825100e100a60018929137a000c4e289c10e16096443788ed005226fa2eec5dd11a52b2e28e8c10956f12a47164a9987820d1c1df81fe920b1b5c74d4539883e14e4350479d997a107a2eec5dd117206fc00188c915322adc46a870b0f3a241255bca99156e300c4664ab791720afc54c86b91b4e169c4678a5f11a12a86213842106720c6a54cc8b9037e000c5cc4a8d8176214253fc601183d29e654c870694eb0abc16188bb191e22da2eec2650bba1c2c46488d314ea235452aca55120929d65ba84530d72300c2d388cd11a23aac52fc6a70051295622e879c8b1b16345214a538806) (q (ReplayFast.packedGroup 6 0x1d74013882705ee279c1898829106a20ac3b48797141e033c07b8a17082e28cc1b0814903da316a189c497087e02ac3b98a510f621364519846f0626033a17bc24500d20bdc252439384ea0e4c74943cb85be0e4c3de43a980621d8a1c9c73107190e3e23e86a0871b1ca43828bff071336a438185b9145108962e282250c810c4e560814c86132b8403389ce80af096402b40678e62019a17bc7330cd21ca20a6c49701e1039e36886dd129d00ce3b980331c9e0a0c0734111952e195a073c03305120196018893280671dcc01980650d321af4088895105d20bac5b7877312a20abc073814c82230a2408842478db21b6c0038e6f0015090e390820f848619e20c6c9b1097a2882088c06505ce00cc4a682af02221a646f086d90db61af4039818d0c9200c4372874b139e2f24099843f092a2b120c6c03100af262c4f3830b1d2609141f68057008609e404980b9027504466f689af05ce019434c8de1165a00cc4a682e9055e1b6436d86e51bda01cc18588af131601d474983d3001a0ea413c809d01720c24172812519f6128c0eb8d57111d016e2728ded1aee279c36d86d913162cb434c8de103aa137c039805b06161cb41228e9307a603ac02b806905ca197c0ff405b8d32378459686d90db637b4039898b145a279c47a824507ea04dc02d809280cb0a24019894d05d20bac032877313de253436282af022205364e98133087e12543758a5d11122234408883113a612544db88b30dca11644cf8ba30eba209c26c8c81191a02741928b8f13b904463b9825913de253436280e78ee62ddc6e1874313d61dcc2d585a1032e2772032c033129a0bac17482e700620192070c259165a329407080798302347a033cd790e5501964a686c5055e1dcc45789af00ca23d409280ab19f6128c447888d0f2e20c407b80f10096036403389cf087e1fb427b84d900f2238a033c25909ca22a403388ab0c9205ec5ab8de100e6190412385b90b8a07fa032c94d0d8a0abc3728065139e04cc21f849514ba133c395872f0e96199c335863900d30c2c03981810ed501964a6806905b60192034c6c5055e1dcc033c91509ca2b7c45588a90e76186c2f182370dd2222c3fd86570ade09645ab8de113c219042b885790b7227643e1899a80cb3a4c13e80b9061500ce173803307960a244d78111134604cc03288e7058a02ac3f64065935e04444d18773136e1b741c7838d071201a4033806504b60b4414f814d114226cc0738ca4829b04cc21f8c9d1056289424a83cb05861fb4377809d0bd209ec4d3814d031a3292088c7730f7e26da073c0b91dad038605c8ca480670c04182803280f702e440c40638056052c40c4033851e0b9c3b9882d03ae0a241d180ab0946018c21f8aa70fda1e1c415811509ee033c019807b05ee085c10780e1130200c44c440e1894610fc0558aa7105613dc3f6843f01561dcc07385ed0bb203843da8de881c3223c4448797102225bc5c08c81194603843c888f281cf128c05586ef102a2224445868906261a341fd88110f0613641d6839280c71dcc173882d03ae0a241d184a301560c0c14780e70d7a1b7436f86e11136178445989ef1616178c4478b5f07521e5c4cf80f101ee110c0888063009a0bda073c4a3015603ac0eb825b051e0b9c3e380e70bc61bbc447888b0f2e1fec07880f701a204440268051054a0bdc10b86570ade018c21c88b1165a2eda031c11109461bbc44587fb111220440558815082e038403188030f1d039e12d886f0502218444e82a501ce12043958e5d1aed22762e281d090c3227445543a384b6218446c829f1aea0a040a981d1074600ac53948d985a223e401888f480c7018c10b86590cae0d741f148618dba1b7c370886111f22c2c59680b9072d22c645886b913dd22c635c88ab97f6273a454cd7715bd227672e872891371b74437c9d313d635444f748618dba23e41688cae905b1dcc144880b9ab61fc648c803112291fb6553882b1bbd00a60148d5b1522202c74688d88f8f22bc45988ab1b3e28023dfc73914011ed636187be8ee70a2400741b984aa06e457c424b8212017c02c8b84838b092c0e245dd9b0e0b0c57144f391aa13cc53a82c505860abc45a88b7153a22ea29ac003119112362468cea860f0b7c6398a7f0e110be62d4867a8007003c351800282d7114456c400f8b2a1774007866080ef1a3c29a400f8b2a01dc007806b91ea0b7c3d7400f8bba0be4035816b0b2a2184007416b8b2a1ebc2ca89e70e1621bc03b86290bba04943b98409001e0d54169894d11de05aa17cc59500ee1dcc007845b0fda0c1c4f3874107de1f1c17c87b4860f16542ee8661001e01dc2ee81250b2a18a43d782d3129a23bc1834629846e18a23f6c45b096e1a5c3f883d48df31b5c169870685f31d0470786ff162101de2ee86f900d61dcc007807704b221bc41640778bba165437c89d900d616544f682f9122a01dc157889a80ef0be444e8595122a09643b985dd0df2273c09989ed0d7e26bc457870b0f5e1fb416d894d02f623d45ca8279093a220c447809d017e293c3eb879701ee213c186811900ee39fc47b89e0913b165417c891505da226e3f6894c85f316544f685dd0df2273c09987730d7e003c1618aab111e1f5c44d859513da0b0c12c800f05ce0bb45ab894d13c2297c4f3830b05f2) (ReplayFast.packedGroup 6 0x2ac09280270ee6012c34886830d121a341fd85e1144e220c44787f100e60c2c3e088430fae1e5c6ad81891d7a01d4006830d01c203dc4a6856f041203541d9829314d607043aa404b8ee6357440a894d0bc6202a009c283051224cc12c8de1002610e422183011336137c03983f1008e3a4c28587c9011a2f1c5e4401385120a0c49982591bc201ac0138013139e012c0cd8b5705f628344a6805713ce019c1d48d850c52264c4cd859700b73a4c12740578c6a164412281b10cf5012e03582890026273c24b82831266049401387730812012c3598d850fe2015c4f38dbf046e133c76d84f080af361412c8de10812015c2fd85f11c1e028417d81d309c2283412c805b14ee286c3e640a1965a1cac056838e80af361412c8de101d61024381870105a6015c5068245023a33dc0e9805b01270fcc599405b84b2118c1a984371d2609fc34d8a3b02b628b202bc64904b237845ff87290c66015c039404b851227840358013139e125c141893304b237840558125004e0ea407887ed0f9e211441584cf061a13dc02589e71792194c327865105f6283440a894d0d061a346618066809701ac1448013139e125c1d48125015603c441584f707ae009c3e7830d045a1fb44f080eb02760a0c49982591bc22604457877300b619f42e688150dde1a4434483fb07fa220c4478d210f821e5c034807312de03dc17d8113009600544a680931c7604fc516405b8b5216744cd89d9064a04c40c485e90fe1004e14482831266096403587730026016c0cd8b5705f628344a6806707521acc12c819b014231745588d8516ae28346f084df066a37dc74988c7049e184c2ad83eb0d4210ac28140a18c760e046e384310e4d019e14489e7050624cc12c812501d6009c3b984090d8a289c3f8817b1096324a02dc28900260a0c49982591bc201ac3b9805b07521acc0338c631625019e144828309ca01ac49982590026016c1d487730d660c24506807505f625346c287f113ce18a44f08981135e22bc0558701090a12ec255898b0b5e019c0558125004e205c409879701c203dc08c80d701b2013c0288a6b1416188c0804067895612ec4c5848508220fe426f86a10b8237da02dc9e7135e22bc0558125004e128c02d82fb141a253403a86c519f63414513888f0fae1e5c18680f7023208cc1d9806680b7378426f8bc880270a24141893304b2004c31a8b570b22281a009c28900d603ac3b989e1018e19241448981135e22bc141893300d602ac09280270ee60ea425180130b9a016c17d8a0d129a01d436286ed16f6220c44788890d220fec1fe87c10f2e204414980f7023206f420b401380d60ea42518289130226bc4578283126602ac09280270ee6063409782fb141a09144a6807507ea240c36286790ade16a42ce861b133627642888325082e345440b88130eca02842f385d50f2e284c07080f7023214cc06b80d914d6004c0b68143032208620c6c3a905120a0c4998773045a04bc17d8a0d129a240c68285a90b3a266c19289d8825f192402dc4e511521b7402d411d8e4a11d41dc84c8820306dc0c88776819b101c06640df94062a7a063c6b3018e040426f8cf711f612ac06f410197ea0bec70640df880e137c066c0e50905031e30088ac814317342f48ad7120501ae01882890506009c3b9893311ea22bc4d7898100d61ef412c83a905a20b6c4a687f10d8a028418089cf0266125406f40a185060a2403583a9126623d43de82d1129a1b143b982db0fe2063401384e51aee052451385e3023a04bc06680c70142266c12c8de113621ef426f8073060a040447440a1929a1b1437488891022232c050849f13f90c1622a87f28143253436286e9111220ec4088981135e22bc05089d903e627842bc8a6d1a7506361448283031a0ea4018806b80d624ca0c6c031031a0a2401387730cc20c0447a88af135e26044e787bd04b204cc24a82d105b625343f886c501bf2974375888f111222343eb881110620c3461c84f7046a08bc06f809d11d1037e36286eb1112204444187c111962fe41d68691052a044c06f418d96ee0a2414180270ee624cc47a87bd04b20b4416d8de1129a1fc4362818d13ce289c2f18237019a031c4d884df00e60c1430d8c7b0e4e1b644c584bd07d61422182c6e911161fec44488111a7619641eb85090a16121422a841706ba266a0c6c8f504b2378426f818d00e50bde17d82808053075c014418d8e7626c4510818d095a262c36c82f68603111421f89ce85ef1c9c3198a29097a332a0a4c915046e35da078c9ed154e273a033c4cd0ef1018e16f803384b22d32013c0270ee6393c3b98033004e27c403380630df61acc12c8a3480c7009c3b98e4f00ce009c3b9803313e20b9c0788ae90e7a39ec12c828102921bf45398063195d05264f886b30e0e0b7c47c8b2d16be27dc40c899f1a3e0f74016854d13ba16842a440f1804e1dcc5b740e1824a02ac0784067804e1dcc72780270ee600cc4f886b305ce019c4e9828913de007c07086b5167227ac47c85ab10722772033c0270ee62ddc5b7402785060a24032877300660ea4359830306020c1414482e704b20f2c1c982d305ba25343f882e905d6019c3b986b311ea0c24272813b092e10fc12c8b5713c20a040ca8de1015622bc4c089af031e1dcc359884f00e600340c0807504f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20444ab83cd12c22cec46e8360879b1cdc39e8599171e09cc05c884d0a3e25e21e5c9650e7a04ec73480ff0dd60ee424a895c877325942cc8a4287632d2437343af8bc60b34377435d8d821754373414d824e10fc25180ab12b2254c1d1882b09ee28bc1ae881710221e5c444814d01ee2e4c3da86eb02260ec43608de886bf072c4b3803112d50d76055843f0946105c09383a3105613dc18f8c590d060f5c439878706be259c357856f06ba0ebc4ab43b38fbe20021d7c0cf00722d421afc127087e20ac25184f70f0e02ac067835f07532d7c4ab43a3941e289460b43498a6a003c3858285117209641a485cf033609645ab8c9904e6148c7668e7e8727224c45b438f88061a8412e889486932a441a443859d2e1dd21c0c43908821e744644367895e39e21b0c5e90f650d6e30e83ae8693326413b433585022ebc506432f9126076a189cda514ee151c3038a288617003c4e3800d11ad0a6e14d8223039d0bce54d891c80cf019c4b28ea903162472108c2f305260844389418b917a0a1c0c5416f8e0a1c0c6d484af0bea30c2033c02b02de019a163ca111631031670f8c011371019e47f80671d5200ac0604067858e3aa448e802b013a057445e884d02e62584033893904a609bc3db8a130f32258c143874d12cd019e45e80c512d2177c45e828712ce019c600826f00621a3c30c896a818b1b9406242c79d522474015830b11fe0ac416482c71272237c45e884d018b0314567430b805605be0b7884c86130e641d28612860b1b5c382430188a6368a123c4b7083d08664218a4f1caa36546218c85031e0d2c17384cf12d9082e3888717041636720edc0bb109906f624e8eba836f065475941a78b3a0d6a081c591160903fe4b0896911fe24e42f48a08801702f40058b9704b202f413c8d01017a096413c80ff1b920cc412c80bd04f2100c0de40ff817a096413c802f04ee0b4400583c1068e0e6407f8102827717744b488ff056e24e2032ce051bde243a005c403036e0b6c16882a7098612c425c80bd01d6019409d825900161b64350852500f20c72005c48506ce3334618898b000e00245dc8e59060a222c4a58dd90ff6002c4bf88088277019426184b104b202f46bd898b08a604ea032c1b705b60b4415384c3096213142428259017a03ac0ed81a71af628a41b38007001204ec18c8a890d7a08642b7818300c9069e12c84b10986069c185824706020c245378a28861702f403c4309906615cc40d43018db239bc0038e590ae620ca123c56f032228a400380091cb21a5418c857d173e091a0d3c4c5017a096424284b1098606dc15382d105b6076c0d38191000e00241448850834f02f412c81a7060209e2182c6eb0dde1b146f24301817a108c2618259037a3722120c6a90ec5069e26280bd04b2121425884c3036e0a9c16882db03b6069c6dc8278834f10e410c867f0d8a1abc47e894710e617a40d3421988723aec35282078512233a0edc96911fe24e461886c50db2064444086a112c6258428786a50ae617a475d81c1887235520dece6f187d06de12c8b66832f3a0c4b041918db2366207fc0bd04b232bc13c80ff030205c43cd418d8db6120a0c4c1830b3a06ca0a7cbe117e1052e0a5814f050105b62228ba682930f3442c862e828712c4623413b8846392421040558bee0152098ca43099e37ac3f0412f82f6347a08ec17f1b49040607580e481e313841d340e18b5205fc19b8bea818f022412081aa815332f42a340a78bb6348a050ccbd0a5501ee0cd8dca80d738fc13c406982e606aa033c56f1485019634a8d1680c714ec2298e9080af0f742bc865c80a717a40b28af2807b1ce45b64029846e211c01e8656801b1dcc00682a70052393c5398caf152205ec03d8919058223e2014c00d054e1dcc144801304b200a415682c5129a0ea407382fb072500a6014894d055e0aac3ff83a880530bec01483a280971eac1974033952a151a013c34904f5005652c8416801b009c3b9800d0512393c4f7801f16be27ac4cf80150dca3614031891911f2385c11b89e50af200cc4ee85df18b6274c5748b768067018c47c899f070a25c44e940158ee6003414489ef003e27c400a8e3d13b900560068773051227bc00f8b5f133e110c4f58e4f04b2065c2ed86890d8a20544a888d90065004e144828300c900360188289002601ac0558125004e1dcc1418933001a0c044e7849700961ccc6c289e70fe218a476e830d0f9e1f443ea8793141e1e2441880e101ee105c528811308de013400a84d90ede033a025c9cf092e0c044d788af0156049401383a90e9603c43f686490f9e20ac267830d09ee01fc029894d05f629a4333804a80a702ac67d86c51aba220c44786910f821e5c14980f70232081c0ed80a8809708b4141893304b23784034400d80d6004c141893304b237844d788af0156049407580270ee6102427287350e7635dc1d484a3009610e4221899b00e601d402383f11d2609e4061800d005a0e1c2b785a313b23854377888f11121f5c3cb881110760c3407b80a7029208dc11980531ab61dc44a681190ecd012e03580130e6a0ea439d828312660964025819b16ae0bec50680671299012e03580130e6a0ea43b984e51aee1cec141893304b237844f0804b05f628344a6827f00cd012e2518283126609644c089af115e) (ReplayFast.packedGroup 6 0x1ce639c83e488b7116c1f2435f8e661d041af47df8d2e1b4c36a85608ad30d442b447d582fe13aa35ace5f0d6a1cfc1af445788ae0f923e8cdc510e11f2e2238bf0867f224c19f889486bf1ed41af800f16890d7e1f2835f0f6b0a1c3e54415864a1054346858c88ff10b424143e58f6a0f944e743b382ba1f321d5c48508fd0cb61d5832d07660f8a3e7c67f0d0e37e435747c78b462caa3e1c53b08411efe12f82f68f1f085c31745858b0a146c3c747bd8c6a1ca23dcc51b0d410ace1598a088f6f128c68847b58d5200c44e9800f12bd1ece20e82788f6318d439347ab846e2014357479d8b2215aa3cdc1e70a6d0f961f2895e8c5b147c70d45618c5a15823ccc8e508411e4e36985210c62172a3b3c19b0ecd06e62fa871c81ab06e406a417d8f0e05f414043f38a460fca3c8c6350b2230ea3b0c19d0ca61bb65e882808c23071c4498e268b8f075c30844cb8dae291a21dc43b126107460e8828088770a1c46840d5856a0352086c4d5021a13c21d0c451086d0c16426830190a200f601e885706360c741448e4704b2003c6b98818807b0a240078819109e00344ba828310921b941cb83170742002c01e84cb06010b2e1698304848f214418b831b08721114443824712e902ce25180b3059609be21d826f0f721d843b2888916fe1bb221dc68b0d222dea1d8c4950afe0c942ed843b0d121a341d8454b8d46003a049c54b01250d862a585c6844b152c112402b86c200aa275c4eb0055040e081802a832f152c0cb4191832200aa3c7cbc500551e262a58c6280f701ec0154499893200aa2b2c565005502b62a580ac8f0f2d5c0154105820a00aa0f9c1f300550dde2a583768f07225c01547779cfe00aa3b9ca4900550e561ca802a8ee327ec015463d8c7a00aa3b7cbe300551dae6e3802a8cdf19bc0154767934200aa3aacda700551d36463802a8e7b152c6ea473795b600aa390cb5d00551c5e6f9802a8e23335401546e19c2e00aa335c54b1b1919a660a802a8b27164c0154667981200aa330cdf5005519666c7802a8ca733cc0154651918200aa327cb9d0055191e590802a8b131624015419f833e00aa0cec19d00550d461a8802a8c6f18dc015455f8abe00aa31dc63b005518c6318802a8a47148c015419b833600aa2c3c587005516462c8802a8b17162c01545978b2e00aa2c7c58f005519062a586408adb15b4015456b8ad600aa2b3c567005515a62b4802a8c7f152c31f46358c6a00aa322c54b0c8915762ae802a8ab7156c01545638ac600aa293c54b0a4d1486290802a8a37146c015462b8a96191a2d6c54b0b590d4e2a583528b0b1614015443b864a10ec24a8ae70c332424207460b801a14d20eac00903a917f641e8a4c8bab1b142ea402b919e00ac75a45f7892a2aa2136c1bf0d5e21cc5128a93141e12542ed85f70a5609b437745f7892a176c703420b964a082c32b45ed8d86232a2f3c51f07e70984350409387e601b42d4867b1c8a024a034c19500d117863998ab08bb31b0c24486e68bab0adc71545a584fa09d434e89fe8247013409180f6840f02fc13e4151892e2a920a5c0bf00f101c616185e9128500ce202841b006500ae4b1802b040e2782015c5a504b201c413a827700561aa4419814b02a2100c53386a10e361752038c6a900e2272c2ec89bf007a17522ecc071139617842ec86b68bc31ce43a189e512c624444ef45d980e2115c4e5407180e216962d289be88530bd421440718d5201c44b1800f13ca1cc45334071854e278c22980708bab2794007896280e3233c6ec89970d52096435c862b00e2029c2fe88f08b8b20ec2c645ab852a28dc374410b80ba042a2d2c963001a233a2ccca9519ad00ce34d8033063516362ed857f0a5d14f650286ee8a5736f429844eb8a362cd2266c5810afe12c60a1896688c31b2c0dd8460894b12741d740d58d960a5457c80d501ae260a125c0e30212092c02e887e88fb1b4457243498692233a22cc6d91d821ca2215c33909d50fb61f5826102b507de0fb88fe87d71a6c292856087a7002400383c9862e0c6c20f432f8cae197431083dd1b3505be35c832f096e1cfc3ce870102de181c1e4432f9ada0cba1e4c5f50a7a1bfc5868c30865f1ae42c3859f065d0ee630585f718610cbe1a983c88287050c19741cb8e7e1cc40e5437b89461b9c44680ab0eca105a1b0c6351c990cbe50c896483ef17e40fb42e38c5e1552100ccc9098e237a0c5c18b12c9072e1bd896a838b097455f41439cca259439b88bd1cd2304c73382e30286071446f814d12ba1cf41b041c585c6346c0e541438e6e1cf41538c23077224741bd89ab065e224c426805d028607142618b70838b30c443186df0be6071410043b9854e2402171c1cb05c60a9c1e542e39cca259439b873d05c60d862d283b913910b8e0e588bd05c623fc6098e6912ba0d840a683cd85a2237a0e5c91d1cce072c60942e385c625947338e6507990d867338e690d7e259439b8c131cca1cf44ae837b092a10fc48e8a73195e11640ae802b12ae0d844268a8f12c10f3639b8b4b06f624741e5cea914e50b8e4b2873d05ca0b8c09d88ff1cce39a41e5895d0b4a0ee405e895712c2347c2f48aab02ba222441d8af30b1a258a1e5c9650e7a0b8c45e82e511fe399c73486bf0e6e304c7328409092a10fc1e5888908b2)) (q (ReplayFast.packedGroup 6 0x24ca485cd030bed1a2e347868705290a46148868b052d2426494860b126d17f62b885110bb61b142fe852e920f1f2c482cba112fd240e142800e9153167445449018d960bb465b41af832a05c40d742b184a60ac247ec4a307450ac61588b68918b113c20188c48d67003420485350d6523ee506872a8f8f116c1f7850c8ce70fbc3394393917622d41c98a8c8f5b232445d87ad11690f361e68938830b06143e3407d80fa13c247bc333199d23ce169893891e317ec383407d80fa13ba476c2891169218e22386ae8d631ac435a434587d20d123b3c4470b023aea0cec19d0a4615a2388c5a315451bde0cd82510b161d9c10f824514821c4412746e19c6224143a484b6840f235c4b5800d138e081c37089dd02aa02fc4a2803c8dc31b844fb8d1e8dc304944f88d851232235c4b5800d138e081c15380bf007a2cc437b8dd9165a27ac4cf8a6705ce15fc11b85df1abe2ba22d3c079007904964fb88d712d600344e382071a3e02fc01e8125128a2772092c96b11ae00344e38d1f017e00f40ca80bd11f204943728207054e2c9c4f786e11bb22cb42888353133e0dc4533840308a60b9c21b85a713d6139427e8da3063e1634420883b0fae22241868a4d046e1b1448c8d5b12a120666cd87f28eb717a4377464b83062b2a103ca9113ee081c40c45159526283c2be85db1c0512861eb864b1b6d123e431852a814717ac2eb88ec802f11042c083250a5e347429b8cf90d1a145400b80a3081e1d6c24784a10e7909362c8824c8163283c549840f082e0fec1fe80b117ae23b60b0880891d7283c5498d2a91cf1d6475c48e5896e1c02471c13700e523762598c72849b1484318819b0acd024e1268092856f0adc50448d989761c02467c167064e14ca06cc0d701b22022465c6370c6a0bfa463c17b0336164412481aa918b137c21b48c185ba29823c5c78b0a6122ce4ae88af916622bc01889c28c1f0e641d2860e916721dc4e348ad89b6140a0d1c1a3199d22ae26f872a91531c9441a4877801e0a2429a482d895612ec44b4805880a12a44f943a188060d4441683a08f17143c084c2590d4101860308877021116562678403100901066a0804082df114c0b743338f160ccc0d186a90b2a060c2d0886f8d6a24723f8c06d0c5619e206ac7f101a91d3e3f8874e90131fc450548078fe2376a3fcc7f113a11fd63f88c5e8fcb1fc43f2423d8fe208f23c0c7f113191df63f88ca88ef31fc462247738fe231b23aec7f114d51d5e3f887568eb31fc4403473d8fe21fe237ac7f10eb9151e3f8877c8a831fc43bc44918fe21fd21eac7f10eb10ef63f88920872f1fc4248438199ca2f4a1a0c3e90a19068e1a081a284a3066c3b941a38dea0944199878b0daa1b4c35e86990d2a2e24004800707aa37242a087810b1616740d18809198e110459b87c486830ccc0c28173072d094636986d50a5233143c58607000e002437a8b8904a22132199c78b0666003c36a86d30d2a259c61885a1165d0cce45683810daa1a5463285430b1622b41c086d50da630cc34a8c650a8e0ccc49186f512521e2c35185430ade174443883410d7a167452788a90e790e0643786950c0e151c1de82870666230c1c083410f161af455d84eb11562342458c285125122b634c82790dea22b44ae88af85122322456c6951142181c2a3802d06661bd43c586bd0c16255c55d84eb08822594455c7c511530b9c596839691431b5436988969137003c4b348498012001c18046f58da61b5465e86970d2a21242a08545162a181c2fd86f515e21094180806690931b4c36a8cbd0d2a21242a38607112f00240038304909316840c281730306213c3da8848818303ac060486f850e307a1bfc3f106fd219e05c886705b621bc615884c910f137c3d8486f90de219a440c047118521be05c800d10a205d46984867916e003447f482185723aea1adc4d90fe2208440f87e3100e0d341ad480f887a125440786ae90c71bbc0ae8e9e90c30a9c539437d87de163c1a8845506f9216628d81830b16150a42bc4530ea911de228849906a2199c23b842a8cd3163c334483d88ba1ada416c58f105920d6122867a9067011c039482d87de116c26d83510cce10ac1be480b8806352a402c3510741023e283808f0a05200e39f86b68fff137c67b45618ac21d2c2f887008fe7115c35b47f192b21fc44d7800f006226da331c6630e4d1fc614488c4871f12641c747ed89be1c9a105c9070415035615a80d48fbf15fc43345ab8d8a16aa197c579065d0846365821081ff04ec07f4035806a3ab2050c3990141158622d85608e97116c3ef47478b3a2f9a272c4e50e8d1d16272874488c7139423144c989ca13223a4c4e50e91142e272874a87ef13941fb44e389ca138a1f2c50b07c9141628283e48a1314241f245078a0e0f92281c50307c9143628683e489b7136c1f244ad895a0f92255c4ab07c912a625483e4889f113c1f2445588aa0f921fac3f507c913fe27f83e487e30fc41f243ef87de0f9227dc4fb07c9140628083e489bb13741f244df89be0f9227ec4fd07c90fa61f483e4896b12d41f244bd897a0f9225dc4bb07c90f9e1f383e48e771cec1f244b989720f9209bc13707c912fe25f83e489f313e41f247438e860f9225bc4b707c91d063a083e48e6b1cd41f2445d88ba0f9239fc73f07c9) (ReplayFast.packedGroup 6 0x14442c086a5088e1abc4388843006e21cc5498a0f0a6614bc0ae816502ce05842eb85eb01e6036c0968133007e1d643a883ff04060856243840e807f04cc09a812d0d4a111c3578871108600dc43d87ef10e6283c3b6803f06d613b40f28203919222e445a80bd1a3d079620783fd07f620220efc7ad1171076e10b820281b714442c086a5088e1abc4398a930a5e175c2f4853303d607940b0816502ba21c4421887d0fae241c354830d0ec6036c3cf885303be076a109c2130325077e17682e903260b8a06dc6a90d4a160422386af10e62a4c28885330a5e17a40f588711086059c0b0876301e617ac2eb81df02ca057401b87c10eb21d440ed86cf04ae036c14c40a38916028a0edc289035f22e42e188ba81e717a42e686a50b02111c357887b0fde21cc549887d0fae241c2888311061e25f44c2853306ca05940f281eb123e03cc24284ed0bc21be4186820705da24ea079c6a50b02111c357887315261444187853302ca247c0ae85e9130a173450780a319ba23844b982df017a131454040a3888e1a942c086af10f620c45d185d70a2221c4421803710e62a4c43e87970fae241c09682c109ee13c40518311061e0c541458533042a079418681150e1e0522051c5eb0bae14442c086a5006e05e41ab853302ce07b407980f708de025405141798a2200dc1458553042a25dc317814910a6134c3ac40b18bd6175c5078581064a337405840f58c6a30ea06cc3250882105c40b88130f2e284c7688a9f02ce05842f581ed01b203d20b5c3ef06890186030896105e61bec37986fd02d602fc7548271109a05e466b841d083614e20b5c403084a0d0c66c85c880c31bcc37e87b5123a01840b5857d03aa177c6b881af14f61a8c20184210c2a1e2a0d7cd7104b215f40ea85df1716255c22384030f161a84549887317e21e0a0b5c96519421d046b8825902d62e2c2018957084a1a842668c4e82d71a8c54988731716255c266886280c301843da891d11e61bcc37e88df013a02fc7548271109a05ac4b28ca10e820d1c45e844b024e1a8c2b986af10fa1da47318195035e19c40d4416b83aa177c0b5887110e621e44218a930ff615f40ea85df0c9214a43548403032a1e2c1f981670a2214bc18f841f03b625ac6f0824f08a216b20edc5df0c921c2c3108d950e92195c32a823906ae0cb20b5c8bd08060fcc5f884390896107c53d831f0d962c040fc40618752018416f82f280c301844ab83a912ba131447f816b14c61ebc38486d30daa10ac3098009017a30d41438a8c82d72574262816b123a0d7c557895d11fe332452286130b762e3448881da922708e457f442b8d2e1b4c36a842b084924461308a468b4f05cc2d3416b82d6257247fccd112b923a605e886b16cd0ea603083a900b5062e2f2865480c3257426283550316247405e82df16ce2bb4030886a8317062c13288bd0f6a259c018896b0fce1cfc53348b78f6a259a29fc449088e234a1a3c523148d01860178061148a0efc29f834680c300bc26286970dae1b54074806086730ce405f84229123100c22784208fff1cec3ff480588b620122d8c5b30b6121d626f83e4847b195c11e86548f9f1f3c58d484f84b609ea3dfc4550a191ebe19987048edf29345d88882847b01fc11e476b831e21d40cd46ff8a2218846ca852f06ae1952336c3bf0ca3113c6d1464f8aa6155c10a81928c8f2cb471f45c984b2291a0cec5970339169e28f871083ab075447f8289116d167e39d88aa8863167c6eb41d583aa23fa1c7cda310160edc28642f7895e1b542028940853712bc58641d5922a003c018891882a71bfc369876f0c761944393829b02ae193c0a984310ed50726720828c8343113c28640838a4a1724350405b80b60e3c4698967001e003414189ef138624cc12c800b0f5e378417b87bf0502068403985a70356347c48b80e50806191c17280831af6147c60587a514ee0752041c1a9010606ac2d6866d134a1a8453b81c903aa1c8c38d8bda8cdb0d8429281ff0c0a19b432f8c7b1315191e20186d101e21a8428f85250b5a252470785e08b4f259c46982831d2624ca17bc8d312ce0a0c499800d1386065448b85a68343234c4b382831266003c4f782591bc2016c03980471d2606a202dc8d300b6266c4b3800f001a0a0c4f789c3126609640d0800b0f5e0bdc52082e511d21b4412c82f7001638fc0728451080603c4350852512920faa314c5a30306093a02dc8d312ce003414189c31266068402d824513cd06860ca81a1122e347a02dc8d312ce00344e1828312661ebc12c800f13de002c17b8a4105ca1b4402d81551c7e100c648405b92ce003c4f788d3050624cc12c838f0c9237841aa85ad00b50e3e469819b112219244b3800f001a0a0c4f789c31266002c12c87870f5e378417b82e7141a0a9c1c7822d1482287c048891505ca1bdc4ec85df0c52266c2bf8d5f0e6a12dc26f85088c53165c02d438f92ce003c4f782590f0e28340cd838f1336165c5d6438f91a6259c00689c30f5e0a9c00789ef04b21e1c506819b05ee002c47a838f13da0b940bd884b0c8e06a44ec80870116029c427840309be113c1f9871b07c90e3e4698967001a270c3d782a704b21e1c173800f13de361431486d1122a1bdc4ec85df0afe357c25b844f071d22464f3859103362244487c8d3131e))) (q (q (ReplayFast.packedGroup 6 0x20c438a8713061a04a4267861b041a08b411b88d1083a106c2f886fb0c0219ec44b83d7074e13dc068849b052e06ec4bb441b8806186c12c841b0cea19dc37983d70d4213dc24d89770c4e12640cd842f0ad510762d485910002230a20dc4850dfa13a21fec00f07fa103e14288b887fb14d40c183fc87ff12dc21c85350806179c44a43fd8c5a326468f43df8bfe07521d4c87f0d410e7e13a806704ed0e5e25b8706872b1974106865487231a945b541e982f207a21b6c28911710d9626085e086bf1f44357435993d6003c0a1431993ba003c4b04177880a27ca004c17703a9001e004800706310d5e00688cc868f28ac0ea43458a460c72193c33315090c564fa875c862305fc0ea430f96be230a171cdeb14850a66053895685230b3440a428b8bc6195a11ec5170fed08d6128819b072a1bb2117c6a31d4a2aaa109c58304262e845dd42138b06218a101c87b106221cc5128871149e12246ac85d883e30fbc456856083df12dc6d184df0e6a28e41b6850283cf24740bc839e83cb344c03e8540820b0ccc08241798d52004e009817883bb066c3a641db892a1b9a0ecc3250d7e176c57386e70d1a06be2e28888802722e4009891c832712746be4179923a003c49b4149941a0a020a3ca570a81051622b86ba827f188411e4135960e075208bc511064a0ca43f24113806223e2079c25f09961c6201fc8a111c900de00085110d4a160435480f308120c9400684410ba2182c43888731086283c5498037007e3b4454f81610b9a17a42eb85eb0bbe22fc3b181e50d6632ac55c40f380020d5402940b78bd20ada051c44f1471025e12c8b2d19323a42029c6a50d520a1414480530103113c464405386a614a403288c91172100c12c8d1f147202fc64c84cf09be136c0ca8b2d040e020c1b882e71ce616b41f484b514762e6c024850d00da1d040298e3311a9019674b88b880a7232445c8d1f1472326426f8b2d040e0bfc740828f024100fe2c088ce80031a942c08907088e1abc438887310f6210c5498831007e0c3c1918053025a020411782350002019404b8391042e0d5c0bc40978a221604352803707aa1e8437a88270eba175c58181610326155431384d880cb14442c086a5088e1abc4388843006e0f543d08323061e21ec4188873152613c427a848b06ae1d7432785d702c22c0a000c053025a1a942c084470d5e21ec4188001091632b2000c6a50b02111c357887d00a6028c1448285010208bc160812d007e0c9c1918325061e21ec418887315261e5c43888430f82144435480650aa615541ab84f709ea127408980010bae2c0c0ae81d905220482000c75909221e7c3c281930002058405b8117160501963528581088e1abc02980a3010208bc160812d007e0c8c187887b106221cc5128a9310e21f044838065012e0d5c27a84d50226239c14482850d52175c2d985b516060a5c0ae8120812f241c3528581088e1abc4398a25007e0c3c1918081045e019443e805305120a14160812d064e2a4c3cb8871149e210c3e08511051603cc2eb8b0302c2025c069803481e71d643cf88530c9e18bc09f84290a6a235445c88bb19323b4a051c3030101025e0b081e3032600d4077879f012e02642d887588103014c160812d0d4a160422386af10fa1f5c01f851110e2210c01b887b1062241c18681db01460a2c2aa835706b203cc27a8081022a1c3c0f340a38b021a9428884470d5e21c44218053058204b443e87d7061a076c01f8323061e00dc43d883110e628943d480a302ba14b40b081930f421e8c1cb813507aa0134040829903e20d6439e85b50aa504d614482850d520bac090c1af0ec5028e2c086a50a22111c35788711086014c160812d10fa1f5c18681db007e0c8c187803710f620c44398a930f52241c58185d701461d643cf8853042605140f7804d0eba201c08a878f09ea0d5c2a94053807e0c7c19281490d4a160422386af10fa1f5c01f831f064a0484117851110e2210c0ed8135026621cc5128a9300a617a415b81de826b0c341618148824300fc1918325061e14442c086a5088e1abc4388843006e21ec4188873144a2a4c17185530aaa0d5c090879f040613dc10b8147094e20743ab85d7026a2c0a0a3c5e905862c7409ac161032504863528581088e1abc01f887110861444171855306ae0c8c192830f063e00dc43d88310622051c3d087a303ba1cf410b8121026a0f5210bc21709ed077635286af10e628945498a4b0a22175c2db8b0303ba37bc0a44147888e1a942c086af10f620c42888871108600dc01f830f064a0c8c171855306ae0c442aa814710d20c543bd800103250c463ee83110eb21b0436384a709ee13bc09087f515b90c56235846709dd051e0a38192862311b423484ee85c7241c3528581088e1abc4398a25007e0c3c1918065064a0c7c0a4c2850512235446488b9116a131416f88e881e7111c35285810d5e21ec4188299072214444388843006e0b8c3d080f302921c3c38684f109ea119c1ab88690516051c32740f38d4a160422386af10f620c443888430a22134c07984f109ea11a4233835710d2051c14542e390aa1dcc317429997460f7c10bc46509e903ce08a80f309e9080e09081350a81079e37a8adc81e70d5c327406583ae14a42f48e810586176403288e681b7079c0f08b02807f) (ReplayFast.packedGroup 6 0x22e40bd80f304b2356c13c82ed017e32643bb81950f8a234412481ab035216a4024806d05fe2cb2079c1d511720f445834093812622ec02988d501430b0c00786bf007614d42a587b51172025c4668e81163608bc44488d10336292c01286af175e1604461409784b21c2c0c1815501e609d2049c05311aa0b0c0eb800f007614d41478093045e23343da88b9030609640aa8275017a0b92049c00f00a62354176854b0076024c4688591051e1afc29a870b0336025c4668e81110622245278a4b0f6a1c4c35788b90c3616043bb87710ace15ac4618c9906ea1a6c1b940978b22066c330851b014239cc402874c8127003c176854b00760b0c35f87a70f8a2c6c44188cd149e08d2029c535096e014c60f866d00a61b5c45d803b0a96003c19988cd0a6a1d2c46185810d5e240c45c82ed0d7a21c452787130c361c54267887d0fae307c34c84b70e16024c0ea82ab012e23443e280d19d2e09e43bb8c98812f1d041f486790a1208b4412409392061562029c00f081e14d425b8053119a025c468803b001e024c37c88bb0d960bb43e288588127024c29a84b700a6233404b88d10076003c2a585cd0bea182430381d5112e08dc0bb88c30b061abc43c87fb0cae188429a8053119a146c2e440978e82333a029c5350a52025c468874111ca17c4300889700a6113c17b40538a6a12dc04b88d10e8223942f88601112e1014029845b07e6225204bc053012e177c01d854b001e15f43578873152614d43da88b904b2100c1f9878b19322d4a04bc00f03aa025c16e840e812f0754007857d0a6a102404b88bb010200ec2a5800f0d5e21c43e08535072e17e425b8e1d112e293c36582ed0e2a133c1d380d1120222e44398a931b2e080c05e868b055a22d204bc53503aa0e5c2fc84b71c3a225c202803b0a96003c2be86af10e62a4c04b88c308b6080c4ad850f0751025e29a84050a5212dc1aa80931a920a6a049c53508120202029c00f007614d4204854b0a2215cc357887110e621e45278a930ff6014c4688621192a211c45d81d503a2020410140538076152c00785730d5e21cc54985110a6a10243a088e50b9a17c4300852f112e0c7c040829a8077003c207800f0a6a025c01d8367096e111c461843908060ce42608c1f048e05cc29a403b8076234421c800f0a6a014c2238403118622540b887cc80a7025c01d88d10692003c35485350e161d04356830703460754466829700a6024c09c4053869214d42048053001d0a5e21c850d0f8e0fa440541738806097453740a3957a075204bc8d5007623441a484390a6a003c3858097119a028c201842302e632644a28a9082e7103c00740a38b3a10e419b8343067a230c1a984471472136c739885102e62b2a04bc03b11a2028c2f481d50492003c29a80970b52103c133c17b1a3e06ac0ca8c98812f14d4201803b11a2028c2f481d5049217341a4852908721c2c13383c1120622e40bd8b07012e347c0ff82cf04fe32641b0890c84cf10e400783490146230c223853506a628e426d85e903aa103c29a840302f6096404b84231b4609fc64c84b5010639ca051c00f069215cc28886bf0076234421c85350a96240c45c81fd0dd2220c4448a4f107614c412c815d1a3e32640ca828105ce1f3438a8353127900ee1a48535001e028c46a803b119a0a1445c81fd14bd00ee05185350692003c46a86210aee00ec0ea870b120622e4583815501e7251464c40a38692192429a80a311760bb462988990ff603cc46681b906660ffa106cc9f03a904860aa84030bce3262079c00f0aee188442381d50f6a1562051c6490692003c35485350e161b5c05188cd03a204843a480f30e0a083438141d185a60b5c45c8db103a904860908349001e028c46684390a6a074411b821f83aa361420741d18dae0e5c2e6825f0a2215dc310865713f221741738a93053e301c10181d08147192400786a90a6a1c2c37081d5046e06e4090834901460b4c20740a384be12dc36b857708720e5c63b85cd0c0e27e444b82e702ee0a841a98481014508362dd8366840712dc1cb8e1d0b9a17e444b852f063e0a6a090c6cb0d7e003c35487b500ca04820bfc8d10a6a003c46a817f119a0a1445c81fd14be0d220fec2c3055e0b140ea8393146222ea0bfc00f11aa1afc468854b0e16080c279861b04ce1bdc2bb82250c8a18fc3e2803b037a087c2dc82ed03aa22d445d817f05aa07f20dcc535066606e4201866e837306e419986e5040614d400786a90e161d24468863f0bea1c0438e8485098a230c45a83dd025a13dc41487b5149e22e464a81830ee906e61018535001e1c2c1a484470c7e06e4461420391a2003c2a5889f117e083446a84f30d7e099c14b887110e621e41018a4f144a1fec5ef8afd0f4e17340ea87d50c4215dc3e28c8505e2139c1de865a852f003c5f8825084cf003c29a8349088e18842bb88c300760cdc2d181d502fe15242e68c20841b003c354870b0e9214d410687af04ce0d9a106c00f041a22d416f840e841b2344007840f025a0b7416981d5117608dc47782508377235c00785350a961ed445c82d304b206ec357856f0ae615f42c0819b0f0e1ddc46888c30cc2232c64c83670ad614ec1b741bb801e1ed445c82d311760bb436582dd03aa04b415385350a96227c45f887110fa21ec3e08a4f0fae)) (q (ReplayFast.packedGroup 6 0x6e04080f300f6234c01a88d701ea3a5c68f82df18aa2144010802d08aa006c50640ad806a014c0408259169e1a842e788cd00a6020407980f5006a235c50682df169e02741398c55020a00b401080cd0e0202b40cd808909be156c39340cd80a60204079807b11a603d4464803511ae283416988bb05be22d415380cd03aa2d3c44f88bf090a00ac0a985af0b82036439388c309f2006e00d837e820b020407982df01ea315442840f580a6020412c80cd006a2d3c00084b711ca100c35085bb0242184c55a865081e7014c01a8b4f11ae1c0c382802b0b721fb2066c053006a2d3c46b808111820b742fc802b0e09014e39a80528103020445c408589b60332040c07b0f6a234a03dc45710050006000805391ae00d602988bc800301ec3a08035000205144694001810218042f88e7309ba02143a085030da2333c466800108aa230a042c6010be239cc26e86d10e82198a040c741156100d63a086d100f6137c393865f1561006e506804706960fc426f801b119a168c1c38ac307b5006e45e87cd11a22834068857707e2010c35482fb11760bf417388bf0a22021446a86c5055e17f470f8a4d0036220c3e088430102155c3118141006a095c434809b052902162bb86d10e6a1c9c1f2861b0f12089450f8085072207fc42181d510b6211a048c047036602441c340d18336165c044408191a615cc02188d1149a176c70f8047110634ec0ae8843045a00de3b581a8805712ac068400b941a000446681d5001623542fd8a2301e9002e45e82fb1176283400088cd005615ec021800b07ea00dc50f80870f6a062445c4037806e10e443a40378d8a0aac75d848511521422005c2fb11761b1445e82ab0086111c75d81bd092a002c45a40018102235401b802b117a000410f4081806e010c015857b06aa0d4c0798873144a020417d8104810300dc021802b0af60d541a980f310e62894040810591762e5445a88bd055e17dc005c8c9001603d63da88b88103010c015857b06aa0d4c07988711086144412f8ddd1c9900de021802b0af60d541a980f310e6289401b88d501ea22ac36e86d90db622ec73980810b9a181415b81d48103010c01580f511561b6436d8e7307d21b7445d86bd006e23542bd835506a603cc4398a25117a0abc37586e90bd2075412184850a12140c396863911c622d4251808081eb00dc46a8043005615ec1aa835301e621cc51282fb117622f436282af0dd2173414280f5117103ce07986af0ba210e451c88c881eb28341fa887110e6210c51286eb0dd212142f481d5041e186c392817b0ed614240438a3a806f03d445e802b0c0600dc0ea4103880e03940c640f58bc201ee25584bb0ffe39ca015c02b0d2a040a015c02b117601ec46a86c500861ef43d888bd055e1e442e686e91112292c07988cd04fe1612079c58110c6137a068c4bb1ce501ee31a8c7b00f617c4082407b8da21e42021c1bf0d461a9403d88b911ae096402188d10c6a034446a873318f603d446180f31192100c0c88e730c020d9207ac6350e6631ec368858f0cce03d4082c6011ce503ce0df88b90d46235c36887330d4a03cc0a484090d020d5408288cd064a04447214149890a125c63988b48223204c509852f0b9a1e42068c6a50086234435188d70206034402188d10d46235c0df88b90d4a19fc34a8523117a03cc38c8111099e388c45a8cb50f05044606888c90d4a1a8c46b804311a21a5407984950e3222f428d88cd0c6a06fc45c82590d06052453488bb055e242c1928335118503ce39d888681a31a940df88b901a2148c64c878281a31a8c46b86a50086040c46840438086034446181bf1172096435188d700f61a9434188bd01e623543688a470212232422088c304b2066c6d58e970e9a10d40ea8d1f119a15b411b809d0bbe228c30d811081e703cc35188d70d4a06fc45c8259008605dc4648a470e460bec45d88bd055e0b9c33f8685033609444668e97149a347c4418c990f822c8c0ad41778d46235c17d88bb117a0abc50680d1118606fc45c86a50d0219fc0cd81730b1623345268325035d03ce35281bf117201e612c8786808706fc45c82590d4a1e1c35188d7141a06fc45c86a50086052403c855d02e501e6352852310a21a8c46b8a0d037e22e4021814901e6146c34d869501a219fc21b8439010201e42ad81739d2e022203cca0d05f622f446688c30e4e1cd403c884b11aa02742ee87de82931a542b1826881e71a9435188d70d2a010c31e8073037e22e406886a90a46214434d869504b23a5c03c80891c7e1574231843680871a94291869501a2230c0df88b904b21a8c46b84df01e622f4428828102920b9c74b804300f206a413a8cb51c7e08b415388b512e22322079c6a50335034635281bf11721a8c46b802386a209640cd819d0b2e05240d880890046214203dc6a500f623442be83c680f71a8c46b86a50c6a01ec1a888c30b020944466407b8d46235c352807a812f28945078329177e0f1201dc03b120622e429a8a91193232ba01dc03b120622e404b88d500a61c2c16f88b5037623341fe81b8814317c43008896812f003c35f86e500a600ec29a854b0e161ed445c817f03fa096407981d50142025c466822f01a103ce583824905b6099c45a80938ade06f2029c03b0a6a003c385805311aa1afc04981d50f6a) (ReplayFast.packedGroup 6 0x2f408942dd8baa160c44242db918a081a004c337100a0022058c0b1002d02ce0b280b2843b30a425d84ab021733240fb8702805f36cc01789aa81030b8c3f0402f897208540a48081112a0c6c05d805d0216109c471802f04390836199820c85af12e40894207840e235a062c5710bb60312103c2071c9d0b3e2c08862856f1a942f48573110a0ada089c11311bd0ab6161875a83df231422781ef06a504ae298852f02ce058409541c58d2e0712089c11311da23d214dc6a319350a6605f803d19310a5e0ae8dd082ef15f45498a0f16862d1c68e41138d52237c007811280f705dc01587030d3207f2004c00900f509ce3d9854480ef17a419280af02ca01dc49286910d1a2854660407782ca17a440b88130f76284c03b8cc0816717a40594271801a008a123c00d1165081646a800d138905ce461800d1321026604c877e825f1674565412584b2100c1f9878b1c7e35c2061c5730afa0a5408240a982e624e2019c12f0066049435480310616030c05482ac818700cc3548031061622f2054cd4f015229cc0b180c282d30a5c4de41178656045a054c2a7005605144b4814d11bd00ce09282d7040a0a9c015814512d2050c45e88df006602a44ab80a712c2337c68f40a985ae08140a1802b12d21aa40b9894d0d8a0a9c2188961149a222441d80a902ba396c2c940a99a3e00ce16b803312ae117c16b80331ac6255a019c2d7040a02fc426827304e2051446f88bd028600ac4b482a702d204940538d2312c2173428f80331af60a6c054420585ae0f2a0b4c169014700ac0518305017e058c13e4169840a05a40b182d710990816102817314e50816354894d040a09641238d1e840b0b5c092820512d2050c32484e5117a237c35482cf1672376414c831885af1aa40078031040d091e05f86e2838b101420c82468153337c0544141838a050413d429b8db628fa0a0c163063504960a08124843b088c10e8094852f0d5c4b041258fe61aa409280ed12990496354873f052e003c09289f0852f04bc04e828f0e861aa41ac873f12d625a46a78c2311be0a5c67d84a311062224408883b08ae0a6c601831885371afc20a82190b26255a14bc2590d7e1d0c3548359055a0a6c22e80bf080632942f3829707e50b5667d886711bd0b3e1578ec6855b0c2c4ae429b824a1aa400788df12ba11743aa845d05350aae1df83c3083d0a6e35486bd0d2e03b44a68c0305720a5e3b7831883af075c184406183ae0182107c1d70c51075610781d4852b231c0ea427f8c220752134ca4103a900ce01981d484cf30ac0ea424f8e6e0752085c10b03a9092e12581d484930ee40ea41b7836e0752123ca7903a9069e0d381d48277075c09d41c5838a075207fc1d701fd04be09781d4823b04740ea40c7818e075202ac05503a9090e3a381d481c303840ea423f83ae227211acd8503a9089675981d4843f075c4d6421591260752102c57503a9080e42581d483ff1e940ea41fd9b5607520fdc1d7049d07d65d981d483e3075c5db41e797ee07520f2c1d716b1074e55981d483a32b1c0ea405980b207520e7c1f503a9071e2fc81d48387075c30b41bb83ae184a02ec05d03a906e60e381d483630b840ea41af83ae073a0c8c1d703a5017e02f81d4831b18340ea4189840a07520c3c1d705c905fe2f981d482f718140ea41778c0607520bac60903a905ce16781d482d305d40ea4163830e07520a9c24903a9052616a81d4828b0b6c0ea4121820a279c09081418e721fca090c10506b2279a088ca931a1e123a087c4410b020c945e185d0821b08ac32040f381e6279c082c8d10512259207ac4b90f8503ce354803106b103b66ad81d481cb0c9c0ea40dd82c605a40e1409583f6075203ec285089622f2025c02311a900661fd84d10d920e2c351835f0d5e1894438887310f6293c0878a0f106204340f28c81042a039403e84f107aa1f643c6801901da02543a9804b01b903c635186210aee0d7a072c4471bf503363638ce2810302040ea40ad83ce22e2040c4b9067d01ee2cc81d480a700346b58411015632c446d4035896e100c0f8402b85ba0752011c00b11a6006c01888d6803700ec45e400b917a1aa437287b511720e1401d88d7003628343da88b91b0a075400080430056066c01188c31d2e05cc3a68447001615bc46686af120a2342015c7b511723a5c00d82e70f6a22e46c281d505560a3c01d88d70da2096402186a90002347c11f88b5025a002c468802b08721c6429f84031932230c350852501ca0d9c07883ea8017361439987cd0016230a015c5770f55006e3da88b91b0a0754155803b11ae09646f080010086227c45f8b2d0f0e006c39988d10aee01cc74b885100ea347c05c809d017e22d44648719025a2fc43d5887110e621ec52582eb05d2283c418823d0dea11cc4fa873c80371b44394800104b237843c3838d05be1cac00d863300e62cb427084331ce63a5c3508601143a149a00dc6d10e5219043c4839b074a11643808403099100060298035169e235c4558053010200d45a788d70002096417e801b00f635ec3dc802b0c821c04393860709ba39ca03dc053010203cc16f80f502aa31540c18035169e096446b869b10a200b4189401b810201ec46980f51192010c00088d1119a15f405683f91d2e347c04e801b118611042e88a831145)))) (q (q (q (ReplayFast.packedGroup 6 0x2bf20cfc1430bbe2a7c41d885f1b9e31ba0acc1430c4200cc35b8c0312c2177c54f806f106e0f7439f89690d7e08620abc587028f115c35c407f917a00cc44587fb111220444418a4f1086050c4a988a50fe6366c35f86210d4e310c64281150b42060c62889570476110c2bc832f031e19542aa807f046220bc28c8146821700cc48e8157039630a40cf83590215055e019891d06c230a4358815706e625540fb870682af0d8461480bb00ce21340c4809502b2055c0e286f10d410dce0e586b11b2d04de09b850906ce30c209bc13706ca142217cc24505f107560bf81d4830f2ebc01240eb81d6061a09cc0eb0991044e0758138820f041c0894145828a044a0d8c1b1022504de09b811286e312fc0894367897a044a1b2c4ad0225016602c811280bb017408940bb8176044a05cc0b902250d86262811285bf0b7c089405f80be044a1afc4c302250d66263811281c7038c08943578e161d221a4c70b09c90d0e385874485ff1c2c17f433f8e16138a19ac70b0c550c9e3858642840f1cbc10343198e4e081a189c72b040d0c2e394820686131ce410343078c76081a17ec2fd040d0c1638f8206857f18cc10342bd8c6a081a15dc71b040d0abe399820685531cc4103427f8db2081a136c6dd040d044651281108497193425041ff84c21d820d3c6a306bd03760b280dc83230b343db402f843e00ba04bc49f012d0186204806082db10f4136414d801a053207bc49701ed057e366815e80830abc2fe4011802201020a8c43f02a103f62e9846081eb1a8c0b640bd84c609fa058c59d0c95023e0a981a68107113407e40318d320e7c34b869500ce02f405f884d032a2cb407a808302b6382c14e8e6f0062016c0c8824b011e07fc4ab80b112c103d634a8195165a0a7448640b1917a112408984cd054e1af436886dd006225a40c38967014e06f44b286a50529023e34c8403089e03d4748808f017e21340588e6f055103d634c839f0e960ce4125895510da09e407a84a905b230c436f818684971a641cf869500ce21340ca8b2d0106056c705829d032201cc0238224811f113c2018699073e1a547488067017e21340ca8b2d0106382c14e824b05fe01cc25a84df0e36023a154c7b5123a055405f839f128a2132125c697186211e46a542278506008a10ac8e30225071e26e8206827b04f4469418d844e081a073c0e71206081a073cef7057a044c15f82a905760a9c13280e7060a071c0c68849096611f41838dad042a26a41254307915e003417888d2860b2914457800d05e2234c398870285f71cd410340f78156049c07b427184e222ba178c28503d105260a4811285a30b4408942cb840a00c410342578586177c4bf857f163e2172113c2fb03cd086e17d8206840b003c01dc289007507be39d8206800f201422d833707de166c2018ec3161202c400341a39ace1ba200cc487003105062108d690281068631b82270ad5057e2eb815e833f12cc08941238d8a128c4104103832a0dc207ec28912ad03ee14380ac816312d458b40a18a060f9c1e98b88811b0b5c4484085840a25a2029c4df040d0076347825704aa00743a940358002014c081801f011a021401a84ab09b61b5420384830e82141c07d8704810b081c042889a811b00d425584db00a6040c103801f11361d040428507011e04e2042c44f050e242448e40538e8200d425586d511ba0b2c042403f87de19ea01ac03f0162023450f80a100a612dc3a081ef006a0a040cf8072807f00d43a080a100a600fc1f4867d096e19e42af88e50dae07bc465828081631d040508053096e00fc1f481a080a7014c44b874107d200d42c882450cf9014e3a080350da61c0c2c8805280f711045078a930161014e0818207003e1d0401a88b30c621e4c44d86750436073c18282d30ca606ba01ac103040e007c44d8741006a068c25b805300f60a14484407b8206081c00f82f31135014e01a8741003e068c416851d1c3500d63a080fd00a6116c01a4053860e1d0407e83ef0206081c32488b30c1631341848103040e22cc30582f10206081c3a086d30e0623cc6588701097e12142d788a512a6007c44d857300f6000415386a301561114357887110fa21cc3e08a4f0f2e283c08c8473082e014c19486910e7a084409186f4860f040c103801f11361d04185839b0be200fc183430b81fa0fbc0818741112e1804184c5a90cd50c1e18288b112b90c16103860b05e50bde3a588e481fb1d0417b8897105a180438483051166239434b8307089e22441a080fd0f310c1e17b88970c021d0418288b3105a1c2416f844f06110c16081820705ee225c204860b060a24743008741105a1c2416f83e906120c1c2168508860f1d04081882d0e120b7c183430987d21804081882d0e820d04183c2450fe204e217bc103040e007c3a0839b0b5e17c4369803f1166182c4ab8305123a01ec3808703090a32c417b80d8860b040c103801f0f6a226a17bc0ab00010bc64b0860b13790bb6055847283df1a64380410389be1b443a0810307ea23ea081c6d10b3e1d043ff8a0d00da07bc175850911c60bec3a087ff05d619245588103189907be0f7800d000107be36887410f6207bc45942eb895612ec61842e982e6255a06cc2a712ce254c45288f301b22582172c4090c16081c01887b500b50b8e00f80f285c3) (ReplayFast.packedGroup 6 0x22cc0dc81b310ee2f520e2c01f00b615cc352803502fe1ed42e685bd0b7216ec056825903721afc37388891496000c52388b2837307bc18c41b5919a0a244b041b38366067c18c41b3833e07ba0d2c3c309fa11d427d88970b7220d400f805b006a0f0c23a8897049a05fc2b785a9034a020c00d8052834b1a942e6848500a6067e35f8bf2830b14f4357417f8ec625a20bbc591033606aa0abc57b02ad05be0ae801f00b60f0c01a816f09520b5c44b85ef049a05fc0bb803b12d2258416682ee82ef07bc2de85b900a905be0ae801f00b60f0c2e680351166056416c8183038605a412685bd0b7215cc58186a5152621cc00181ef00a9000e0018bd50d5d056617882f282af1a8c35f8eba822304445564147843603aa028c5eb0936014419183b482871734693413f8afa211a09cc28303d10236170808c823f0a0470582fe8217293c6384107802a259c3518261032a22f40338083020e2594062891d01da07f4133893912d20a9c3658b1b12c2302c0e78004820f019c0a9800501972474062c015116d00161308195000a03b40d48281009201b417f40c192ca00d44b440bd92c202ec4398a251526176c05e89610bb600544b38259073e0a9c1468b1b163a1af4362815d127209e410d8646817b2894549801512ce1aac5e0815d10c102ee00a89670d5e2fc40df891d080609640a5884d1d520fcc018827880ff25842ed801512ce16042208325017621cc35786810d0606fc2c6891d107e20ec3b2888911462f0404e82a700fd02ee192801512ce11042ed85811526289428a85370a5e09ac343891d149a0a9c0bb40af80b2041a053c58f0ce501de05d831a802b005403b4039838e00e202ec26d04360c2a00ac01512c202bc6014015815e358c00a402f829206e405e80e3054500564ab814300ba25a42ed85110ae2032c48e81bf015e005445988a50d6e00bc34f8e6b04be256c49c8c23090a1b141598d551c3e220c447888b013a02ec0b288430f2e1fec45e8119065e348c104813f1b3500be057801511661adc29480cb123a017400f80a7054e00bc6d9821f0692086c13681e7165a149c52340a7815e0054459814300ba25a42ed85110ae235841a989570196247402e8969028602740628165014e02bc00a88b30d6e032c060884c814f00544598067015e1adc02e8969028602ec01088bd014e366c6f381c9045a37f2060c005165a09a40db80c100921f840368059060a0bfc0a481f4819702bc02e8969002a22cc0a18033117a178c3aa8d6304b2300c4ab839f159a258415382e1014e206435f8afd0432220a057c01508a622ca037c26d0436081a02fc4030556202a02ec015116605bc03780151166017c39f845300b901de00a8857116501be61b805f802a299c459405d802a22cc6b18081067e0e64257880a80ab014c18c402580a6086c1368312802b22f400a891d015e2d7c4ab805512c210240a1805f00ba0b9c01281cb0cb21adc310819f08ae0f74037854d0b9a06c438182010e11009622180af064a25a403b85db0d7e07e43ef819b1b66009412780ca80bb005448e80af00be2d7c4ab844300aa25840a1805d12d2176c35f87df1b66097c3c3839d02f90176596884d002a2474057805f16be255c02a89610812050c0e586b50d6e196422b8621033e0f742a6806f036201742e6810b0e0606945fe405f96be255c02a8961002a2474204814310320ec44b481cb0d6e1964216805e8197080c426405f8812005448e81cb1422050c00f8313063200e410d82fd0f120e6c1d289390e021c0c09c82b103610116022884c80ab01542d0814680ab005448e88bd015e05640ab85a10286229421f818512d2125462889570af20f7402a83a30bda1fa4415885d0fce346456a84ef023e032c1b5831f09b2152441185cd072a151a02ac18512d205642d08015123a0a9c1648e211b6601540d980e304d20924618805f031106ce0c2801f03660d2459c41b3830a005448e8db3054e09b412f821b054106162d0801510dd0566188815d02ae168400a891d02861ad44b4821f0bc62d7c4ab88bd02b2073463786b882b3168400a891d0d6a25a405784431672366c24a826e82af146c0ee8185033a213200ac015079605640ab82d103e619620abc157002a05641e588bd006604344b4865903061bec275415782b200540ab4159802a19644b083cb117a00cc0a18953114a056465883cd05a225a436280ff1112204441d81b308860c942c6848d0d1a1fe20acc96102b206ce4ab80150b2505661e588bd0286110c0ac883911e6366c4b484a303b105660a183251072341439f8968829b02e4426410d859a053200acb5f002900e618c810d062500560ac80150286255c2bc88bd088600cc2048953114a168459c8183103230dc2d283dd12d20a9c2f18495029a36bc5b983cd11122234116823104721b143f58811106206cc6998ad50072187408f836b06d215043be840d0a9e154452b82550d25056600a88bd12ae110c019814312c2177c1928a9f108220fc3dd876502b220644518417167e0ec4348848512d2336c1634159917a02ac04e814310320ec44b48cb100ff3aa413e4015917a255c22180330286007c0ac819f12c2168459c818302aa06d404e82a700fe0f741a486fb1962152424b8151063e005203fc03302861cfc4b485e300fe)) (q (ReplayFast.packedGroup 6 0xa5409a893900821a9415386c5037901d64b48169000222f403a81f1089615f405e80ca80eb07c400081691166125403a80f3050e247416c81f1052a1a9408781c680eb07c40b4857d02da2474124806f80822472032c7031b123132029c21b01c60a8201bc1690afa03ca017c4b5068100a601988d2800300dc017802905120002014c037005e0a240144041828a04d2014c02f005200dc0b488d5008217a4161805311720964201806508b601bc0e280eb04da086c3508079165a143c14c85731aa901be16b82e10841019602988b911aa00dc014802f008201bc12c82db00ca0d4c13a814700f101be0b488c30b0222e4021840905c2077c68f80b703962212029c037050a00ba020c28511720b6412c8403018e347c0cc8299032a2cb402982db089e01cc11280471736022c1bb83e505760fca017c029047e016a014c037116600340008037116600340b4802f05ca080445c808700b205cc0298455008609640cc8e9700e61f3403a83f101a2011c0798041012a00a2020c2370a2215cc12c800d0086080402c82c30bd2227c45f821500de141445d8485016e1b1415b804116e6222470f83290656102c1f181610d26334c400409584da056202cc2c30bd2160419280590d022d245e04029894605a428882c30bd208dc2b883af16e6220c44788891116210c3eb883b0ff614bc01483290c36092c103834b05ce155c186812902362d8202cc581064a07a42e8403f857a164433d402f806e22cc006816900a608040508043005e03cc0f782f105b209640cc87c900e605cc1fa810f090a128c10a8508805f00dc459800d02d2028432482f105b209640cc826900e600fc0a2821500b21ff40c480950172183c2df88511ce600bc1b380e9015d00fe00682010086176c2be82c5094600fc37784390702220c444804701a2210c41d81a90a2214bc0c7831f0aae0d2c1bf40a19166021e006820911a5017e30d876a807f15f42ed8184806f05a40f88143117a04dc01b82fb03de25a407985e90afa015401f88b280ab0b34222829109461a0c0c24037828600dc2048087142200d425b88e503ae014c22780550142017a043c037026e050c01fc0cb029609641cf884d01d6086c5964037826e22f40a181f102d222cc01f8969142200d40298055062608ac0398287123a00dc38085b90f1206ec0cd83bb0a123aa40438a1f035100de0f88169028604dc459803f12d200d4079857d117a28440298313050e247412c8055045601cc30d80ab088a005424282eb095616bc18385c107121a9406c810912ae0fe47548455008e0fc420883e5101a287c4218036807f22f40f88445016624741248965048a00fc0c88957036f3aa43e64137826e0b5c45e81f1050e080a09bc1f1026e284417d837103ea0bca09bc8bd03e222cc222814302d225a409b81ef036e03ca09bc8b3117a07c40f98965050e247412c805303ee066410a807307ea04da0f9c969117a07c4222814302d206de324807f12ae0a1c48e825900a601bc7548939056e165c0cd807905fa07ea050c5b90141025e2228097144a2a4c50785e9187223ac295835d0dce0cac0b086c31011064625182cd03221a2411d401790e6283c5498016828707c40a1896905f6087417941438286032c16c814b1a3e100c01882db02122134134834503660ddc0db403f83de07c42b78573099a0af401f8956833306640f9414382d2050c06582d9049e25940e3829503e21a9445982d90946043e22083250b021abc087832110e5093e0b488b30286032c0f888bd049315f42ed84a301561114088867f0d062de43734143916607c40b480cb05b2051413e809d029a09740ca828104920bf40398269036e222402c8047102220ec0c4814312ad09260a682d5005e24e211fc3091079017630d805c847717a419286191a210876015821c82f705ec44b422d857224e2111c37103e9082618487f28407247417088908403000446a41f981720c020fbc27f057e01520fac2df0e0907c600a896683d321cc5498a2500e100be136802e82d305a45f6892c805f098c01741b58aee18845f88ba1051505a60b4896083030b846574169836a06040f889d9003e275c00782c1119a05a453382a90612276c5de8d2316be26520c0c1e91a3e06040b8881a83e70bf4140406f85a209b410d806f053e08fc14041f1806606d44ec40c785b2347c14c8195018d07a6170816883cf1abc438887b10f21f0452788310ff610a414d83e10ef215042f285d30eb101461ec805080d301a42e341e180a60c4a09cc259027106be12e825b0d3206bc0f88223061507666a180f313b215fc4cd41cf850e23520e6c1e10f35072e21c8a52838709740e141c595220a647428300838705c413d41a585c206920a0c2e1028a0b5c0a041b9854e36045488298836705c423841a585ae2e2a0b7c35305b50566075827480d30f0c01a816f00d209340bb81530cca09440e14069834a007c01a817f02de016c1e185cd090a1a940e283df0bde225c23c847b09520d94459815904b209d40758069037221dc45e8445036615ec0e3c7cd12ad01a62f783df0b3a199403481ab03e2066415283350435071600f805b0d4a069401a817f02de0f0c2e68485036a15cc0e28897038611e425481531166071c30d865f03561dac4228a93153e07263e682e8838f) (ReplayFast.packedGroup 6 0x35c07c40418c4e057a005c2870016073a019c033007f0004102891c807b124c2f5804080671ed401940298002004e143801a802317a402c4001800205a4014803d002607c40088957088e00fc02188bd107222cc02e88731526289402984a512d101760f885810175014e50881f10f6a247445e88391166177c2c081248087255c1ee81f102d2177c223858112a6229428887cb00b221f4439887b10f205843cb8a9310621fec028852f1226195432e83950c3a036c0f188bd024e085c3c0875d013e034c077403f8002004c0f8801112ae111c0b48581007a00a407980c5123a010c2c8803f12d217a4166849d0dde064444488b3107614ac0cd814b02ba032201fc0f3057a16441578245007e34dc1fb808b0ee1010e079801302d20004014803d03e200444ab8581088e1a940298969055e01942e688bd00ba22cc062891d14221c045d282bf0086100c350852502963292032c01302d200a401e801112ae00040f88581088e1a940298969117a01744598127018a24740798a11117a01944208769048a020412c809d00ce38fc0ca8e630351019620180f3055e284403282d30a2207c42c08b030a5e057418f82590212347c71f8525174a04043808da308fe313202ec511069e0c9440b88130f2e284c52d852f03da07ac07b40438d3a06bc2e54011802600f4014800102d2010c0f888bd0022165c3248287123a09640cd81991d5207ea008c1f106aa254c45288bd0a2215f42ef844b024e2fc402c887110fa21cc43d887902c2210c3b48a0f152620c43fd852f13ea244c02e812b0022027c067405d822e3162029c5e9059a12740c2404381e6004c0f888bd050e24740db80138026000402986a9007a00a40b4804300ba025c2f4817e812f111c2c086a905820a240bf849d012d017614488c2808701f402940138002014c0b486a9002600f401480430c92177c2be82890046142c46a809b0142222c3fd81c5027e017407540438002014c0b48013007a00a4079807d008617a412040438b52010c45980b3008622cc16085110ae61a94120849d030a10e40e2840308263552021c40900860212059c2bd0ca60a6405b407d8512008a02cc5730d4a2d52029c013007a00a41608001025a05a4029807d0066177c11b80b300b222cc05e809b093a223c3eb830d05ce01e459685110ae20a646dd40bd846e177c02c88b3025a23544ce844912fe0f744328831026213d2059c64903b2266c49f89ec80fb01f44598dd900b501f6006807196be234a029c03d005200040b480330bbe08dc02980591166016c1548a6680b310240b9857f18b5014e02d82a90ebd004e1788029000205a4009828302ca234c09e802305ca235405988b2804f21ac0138424807b00f402c8053123a018e16f83ca80a7014c54d8059807a01641788053807a07c4029805985be016400681c51165016616f8e99152207e2029c1f1007a089c009403d805200040b480630d52014c079807d02fe17a416182f104ca00f4021840905c2016428885730512077c29d81c1056d016617082bd016d010e4598719001a125412c8043022206642b988330ee100f602c82e100e2230c0a58d1f02e200f2038c0590b0201c443982cf0512010a038ca93144a0ab41d5807080b322cc02c8172816f100c228866908ee108a03ec05301e6018c014800102d21ed448e807d05c202067548d1e80fb25a43da891d0bd222cc24a807d0dde2224408883b04b206640408573099a1dc44198956810322f44598495089602042958e4302ba071a03ec7b5123a0a9c09d821b165a3aa40a6827c80a705a403186a90052000403e817f0afa0a141b685df01420a2474b805281430b0c45982890e32125404bc043030901f603181690afa00040148969117a112c03a891d017a112c4a988a502d215f4459807f092a255c04b887317e2066c2cb819d0ad205343c14075837e15f42ef821f02ca01f43e74063806607c4014800102d2028402d807505c237640dc80b705a2253406588d50272018a065c2370bbe2e1c362888f11161f5c3fd897f118604cc68f830d02ba0b9c70f807880eb22cc04283b100e902de74c813904ed02860f88029000205a4009828302ca016c05088d50167095c6ec88c28143004c0f882e5116500ce171805a80530284014823505e2016c019822702f1028601488bd014202be11a891c81430a1c0f84041865223aa014c04100520a241418013010f00cc02d402991aa010400081690052021c09e80f305e2028417880ed05b206e402988bb0086127436287668143230c2d480c68137127416286ee810f04f407988b305e20b6404380958f9a230a043c2d9092a054c08786a502ed00a6020800102d2176c014857d05e20b640218259033202040dc81c51a3e014c1b18299093a1b140ca8073044a1d9c440408191661c6424a811080a70b8468f402982d200a42bf830f11a500a602080290026039c0b485db0002021c02d8dd911860f7404a894d00a61274377888d106202042678192812b0f7444f88bf01ce06fc2ed82530d8a2e1c6998bd91106186c11983030f8216ac14985b50e42144470f81a301360372029c28f07260524136818d04be014c514835f16e1021e45983b100b601d65af8172808300040b481f112d222f403a80f3019601042b98294808303cc0f8844b01da))) (q (q (ReplayFast.packedGroup 6 0x5e26781a68017002c008c00110ee07c2006c001002e1afc00680330c9200dc35181690bbe004400f801b089a0a2416e819f0d5e2c6c49c848510e60a9c16482cd15262474170825b004e09ec18f8296803f005c0068001116621dc03f4011807a000400b86bf001a192401980370d4605a42ef80410036010c0088289003e255c0cf8b1b08b6121415382cd05c2070c550401f8872020c201819d06722132008c409002e00cc00f8011059a069404140438002006c00680330c9205a4459887701ea11144ab88731526013400080170d7e00cc3518169001a2c6c06d81b4807b000400b86bf0dca00340198649006e1a8c35481690bbe34a403a803f116600f400d853f04260b3c144804905ba067c58d887305c20f342428a93004e0c7c0e6403d802e00cc0b4800d0dca01d401f85df00021a8c32480370d7e34a4459801b05120124225895705c2067c2428b8a802f00f41aa80410002081400680330c9200dc35181690bbe25a40218201089a1abc4388873149e2a4c00b88b3096e012c12c8079033604941cf82e70d2a1af437986d719621c4c17f861b00da15b4089842f071d012e43c87fb10e62a4c4388843001a00040198649006e05a42ef86fe802f000401986a302d200343248037007a08142ef804112d222944a9804b002e0574027c2df14e5005e00b85d0808701040008205079600340008649006600dc01e83dd02d2177c35182cf10f21fec32a861f072a244c43d883110e2293c3e08447040a22944a98969008232c447980510fb610a44bb820a807b00f40208001040a00cc006864912d2255c12c8201008622cc0a5840308b612dc1cf83c9083e01840b8819506620bdc0dd81d70b7e0fb2021c041000200cc006864902d203d443888731526010c026c0790336165c2b487170a4208ac19340439086010412c8001040a25a40068649006600dc35181690bbe188472b876b197e042c479403d800208144b480410002081400680330c9200dc35181690bbe254c45282590036112c357887110f621e43e08a4f10621fec489803d11660e7c65888f3024e10a40218c9b1bfe0c5201ec00d02d21924019803700021a8c22586af10e2293c4218873040a22944a98019007a010412c8001040a255c4a9800d00661a8c324816902fa0b9c06684910fc60d346ca859703361c5c754822b03f501166d183b71015004600080330d4605a40068649006e1abc43c87fb10e62a4c2ef86210a22016432b80110ca9010e006800102d2144c07e40418002081448e87b500670004007c00f03e1007e00086bf001a05a452688891076177c31085110ae2387c3ca8d33002314bc0b382390659003600881210086007c0b480410002226c351804d0106003414489570b0200cc35782cd1a5d00ce01988b300220232006c01f0002226c02680430106011402086a302d217a400689570b02012c0ae824502ed0116020800102d217a43728033008a08bc02c88b3054e0b3409d815d05c2213a026c011009e22cc1d08033009e22cc0208001003e226c021816900a60b345558889051220ec02640538022013c45981a50065013e0208001003e226c02186bf02d217a4008844500a6013c1bd831f06f9013e02980010b5200cc02e82590f0e066c3b8818706ea013a02ec0110086014c032805d00c50196006836706ca0934618405d8022014c02e85a9042a140431b856480c700cc00880410dca0004021801f1136003402983ef0d46141426782590f0e066c173818717522b4c07f405d80a600441f7805d0f7e014c021800d00821b94008806906ce0d940538631186101761f782150c6e0be2029c043000205a400f889b088a01042f483b300b1012e1928c0d0ba101160b4857300021a8c204887712ae037c2e8404180220076000820501810046020810500820044022801d000222cc00d804982d20b340008b93111a20c424e86a30d7e1d9c144844b12ae08bc2ca8dcc803b012c0198045000208140088041116625a412c814b08060e7c16988f3003a01e40cd824d0ee22e9412288cb05fe05dc3ce806d00ce0dbc024401d914a254c093844b00021a8c0b485110ae61abc438887d10f621e45278797106231fc6ff8053003a255a029c0010d4605a422585730d5e21cc54988b3009b100c12c8451009a09e4211815d063e065a026c25908260e7a022c001081221dc008804512d2043400d4045808a00042048877079600ca022c001081221dc0b480410d4600444a988a5008a255c2d4804300660a9c16988f3009a0d4403c804f83420bfa026c12702d2010400086a3081221dc4a988a5008a125c21e85110ae61abc438887d10e621ec3e08c830f2e283c01e883101ee31640a884f1009e013434880d50e9e1c3c0af4045892e0b3c03d8872802301140298041006622cc00881810065004600880010d7e1a8c0b482a71556220c527859100360a240a581ff1099004617086e5000205a402e801b08960044117815d109e04ea02ec1690ae6144400085e9054e08bc21c87d2808b000402986bf02d217a402086a31a52076c2b785730b02220c5278001081221dc4ab8001081221dc35f86a30ee207fc022405380660004102806312d1010e00d80008083000400784b0803b014402082b500021b2c52787c102d212443ab801d10d2084420080990eba) (ReplayFast.packedGroup 6 0x25a4438887d10e621ec16f88f310861e5c5078831024e125c17680a515aa13c408c835a801f011404780390096026c020400994f602f2001c01512ce00044b287b50052247403c8259002209d40048007000600d40f7800f004a03aa007c04d00ce01d4010816a800700544b388bd0f6a2474000800711662594014800904b206640078003021a25a400f806900e5003e00a89670896004413a81d300ce02a468389688013004412c8275010201e401780268007328408689688003003c00d828900f6003c00089650aee188445289530036000c00980650022005c4598445001202ac5f8808510e221cc43c8a4b149e283c3fd808b0b8624e436582ed0536314c17a823d190a1d743ac8239103e006426b401780360194003c0790806001c01880988027003c00d828900f6003c000896500061aa400d80af0186005c459844501562fc44398a0f005a021404780ad00561c1c00980a6805b01ec007844517e221cc055886111f9005e0068079020e001a009c357090a20b420b831f0161000e00d80b7000603141234003816e004400080f30006006c06288b30012013c042400980f6003c2bb8445114a025c05a4003800621dc0378013001d000e001807b0036027c110800f000210ec016800906a6020c03d8621001e15dc35f8016805b006c00780010fce10ea000c00f000221dc324802d0182006c4598445016e004401984a3006e0b3405f81c8806f003c2228067063e34140768938806702dc040864900520044013825900f229cc017c0bb05a200ec0ca81b303ca056a013c033028a009a016c001005e021400f80b70c920044014807f00b200fc34e8279005a0c5a017c00f0d521b941a18001116602dc00d8011010200bc086825900f229cc05d82d10076065408f402f80f61924014802f00ce054c03a8675076e0cd4035806d035a0de41fb4001806e000405b8649002200a403c8103000d00de00d800f0512010c00780b712d2023c0518037011a01840284037811e2e9401b85c88087006c0078289003602dc00786a90dca0d0c2258043018a127416680bf001a255a062c2e100f1030e0078013123902de00d806581f6003a021c07b0c9200a4017807500ce02bc0a98065008602dc33a83f700da0cd201cc07b074a00e2035c06b00f502fe0ab807a8173020c1c088c8802f113c00b8a38816b01ec2f186bf0d4a06d43e280f1033e08c411c811508ca1bd405a409780f615dc35386bf0bc634a2045c3ad031501ae1148334801b004404b800d0d2a1a74035407780f615dc05c400d8022022a004c00d08b60b5c004842700ee107a013c69d0076009c18e409b8d2a1a7401b8a288033125c21e86a30032079a03dc19b00f6026a05ec08f04450116047804511b102ee0fc814c8173178c0c2404b811e012a04fc3610362027a025c045009628a2014c02901e500f6041853f1185001e05f803c8003001c00040b7825e0002059c2730001002600480008163047400040af86220002056c1750001029e07280008143083c000409f841a000204dc1dd000102662f38000812f169c000408f86660002046c8f10001022e3888000810302c4000407f8c5a000203dc589000101e60aa800080eb023c000406994460002033c24300010196070800080c713cc000405f9b4a000202ecc490001016670d800080a7300c000405191ee0002026c1d10001012e2fa800080930cec00040458c0e0002021c33d000101062a18000807f1524000403b8a3e000201bc51d000100ce1a38000805f0f7c00040298b3a000200fc5fb000100762d080008023060c000400d866e0002005c5a3000100164ab893905ba2592001c00119be0042000c03300060814000400380520014459891d001a007412c80030002006c22586a3001600340b486bf073e052c15381bd163621342b78a870365002e000800f0f6a002c006806e80230b840a28a70801700ec00040058812002c00086bf0812000c0b48011003e1a8c1e740038002001443b800303e1009e0b180b904f5000e000800510ee0bcc0018001000a21dc0068d5280070004002887705e600140008877001a000c00ec23512d1000e00288b30002006c22286a310ee00340b484a305b2092408780c301e62a1c4ab8003033e0fbc2d488710b9a19dc0d5884300bd0016000800f0002006c00e845b000a00340b4857d004e1afc2ed8029005e00dc526828911062224056825910760b6413c82190062049201bc037028233b448d4037858a08b2017c0010036003414480ed1239009e000800d040a25a401480ae803b000410281f100820bca002c0f3000a0004171889b001a009c017400580020b8c44d800d01e6054c00e8005001a0a54017400586a6113c2018a3909fa0014017c7b5007d0016006800105b2001444a401d81e60074171800111361ed4017800d052a00fa017c0010d7e05a42b98353006e00ba020c00d05b2347c0a58001020e2132017c0010036020c006844f080600bc21b84cf09b6069c44b861b03aa13ec0224037800205a400d80830ae60d4c00681530d7e00da01ec299109900de0068001089e100c21b84cf09fe136c0d3861b0cf207540bd402785b21f3200fc00b092a004400080f30d4605a443b800d00360a1c48e82d9021e003416c800110ee071a005c00110ee002c00680af12d1)) (q (ReplayFast.packedGroup 4 0x1dc46881ef03c1004e03d8009000e1aa4000800504b206640088a7300f2000c03e817f05121a940fc82d1032a22ec0398089001600a416e82e8801f01ec00488b3000e00143548079013a000c03e817f00220a2403186a50e32125440780770af602544684009800e00140088a7300f2000c03e840305320b845968099053a03aa003c00500f200445398145000e003413480090172017465d400980f6001400886a914e60514001807d02fe0a241b18007001a22cc67d88891022128c3628079013a018c0048416801b01ec0028001001a05ba003c07b0d52000c03e817f000a0a240088a7306c61b140a28079013a018c24e8b951112204400388b30e322a2c004c14f063e019c468400780f61aa4001807d02fe0014144801114e60d8c362814500c61a9400680c7007a024a002c00305e2000c165890e8007000400a8967117a000c32487b5123a01e412c8011000e027413a88b3088a004c00b8005001225a40478a7b008a00e40078c310016229c02f400980f615dc2f18054800b01ec001801512ce1ed448e88bd04b2000400388b3088a005c03c809d002209d400981990c921a9400480bb05a225a40ca80a10009005e03d801104ea00544b385770d4a05140fe80a9024625a2009c07b002a259c22282a70aee1a944a9880f0d5e) (q (ReplayFast.packedGroup 3 0xc004824711a600041044009801a0016002800b00120212005c003000a09c2004c07b000600240038005048e04f411b88b30586178c6d7888b0ff6002c02b82e8801700140038003048e01c2002c07b0012001c00280030016234c09e8dd9046e230c2bc802311aa018c2f18bbb10ba289425286ef05c22c3a005c0030272002c00280030022014c00e800f016600ec14c400f802209e2005c00700b5002600380870009001e0028001002209640cc8009000e10e405c800b00e602440448047009206541c1400780f6003c00488b3000e000c354800100fa05fc002801114e60a2403186a5002603ac251826d0436) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h58 h64 h75 h84 h91 h96 h107 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1126,(R Z2086 u43 43),Z2793⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2317 101),(R u57 Z2920 57)⟩,⟨⟨Z697,Z4003,Z697,Z697⟩,(R u28 Z1607 28),Z2471,(R Z3205 u122 122)⟩,⟨⟨(R u84 Z904 84),Z4097,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1867,Z2661,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1167 71),(R Z2166 u122 122),Z2811⟩,⟨⟨Z444,Z3901,Z444,Z444⟩,Z1496,Z2347,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z768,Z4021,Z768,Z768⟩,Z1723,(R u121 Z2525 121),Z3251⟩,⟨⟨(R u84 Z997 84),Z4115,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1898 101),(R u84 Z2688 84),Z3501⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1209 84),Z2237,Z2855⟩,⟨⟨(R (R Z487 u73 73) u76 76),(R Z3947 u76 76),(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,Z1514,Z2372,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z814 1),Z4055,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1757,(R Z2588 u122 122),Z3304⟩,⟨⟨Z1041,Z4136,Z1041,Z1041⟩,(R u101 Z1938 101),(R u101 Z2738 101),Z3589⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3829,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u91 Z1276 91) 121),Z2266,Z2887⟩,⟨⟨(R Z625 u5 5),Z3966,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1546,(R u107 Z2420 107),(R u121 Z3150 121)⟩,⟨⟨Z871,(R Z4073 u96 96),Z871,Z871⟩,Z1834,Z2632,Z3333⟩,⟨⟨Z1087,Z4159,Z1087,Z1087⟩,Z2031,Z2767,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3701,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),Z2117,Z2797⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1413 28),Z2332,(R u57 Z2924 57)⟩,⟨⟨Z703,Z4007,Z703,Z703⟩,(R u28 Z1618 28),Z2485,(R Z3210 u122 122)⟩,⟨⟨Z908,Z4101,Z908,Z908⟩,(R u37 Z1873 37),Z2676,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1174 71),(R u107 Z2197 107),Z2821⟩,⟨⟨Z452,Z3921,Z452,Z452⟩,Z1501,Z2356,Z3052⟩,⟨⟨Z772,Z4025,Z772,Z772⟩,Z1729,Z2541,(R Z3259 u123 123)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z4121,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1905,(R u84 Z2692 84),Z3534⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3789,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u84 Z1221 84),Z2241,Z2859⟩,⟨⟨(R u28 Z560 28),(R Z3951 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1518,Z2377,(R u57 Z3117 57)⟩,⟨⟨Z833,Z4060,Z833,Z833⟩,Z1762,(R Z2593 u122 122),(R Z3315 u96 96)⟩,⟨⟨Z1056,Z4147,Z1056,Z1056⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2746 101),Z3610⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1300 28),(R u37 Z2284 37),Z2891⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z3970,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1555,Z2439,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z884,(R Z4077 u96 96),Z884,Z884⟩,Z1843,(R Z2644 u123 123),Z3339⟩,⟨⟨Z1092,Z4163,Z1092,Z1092⟩,Z2051,Z2771,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),(R Z2140 u58 58),Z2801⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1468,Z2339,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z719 7),Z4012,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),(R Z3232 u64 64)⟩,⟨⟨Z930,Z4105,Z930,Z930⟩,(R u37 Z1885 37),(R u84 Z2680 84),Z3449⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z1186,(R u107 Z2207 107),Z2833⟩,⟨⟨Z458,Z3935,Z458,Z458⟩,Z1505,Z2362,Z3095⟩,⟨⟨Z776,Z4030,Z776,Z776⟩,Z1749,(R Z2563 u58 58),Z3291⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z4127,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u37 Z1909 37),(R u37 Z2712 37),Z3550⟩⟩,⟨⟨⟨Z267,Z3806,Z267,Z267⟩,Z1235,(R u107 Z2251 107),Z2875⟩,⟨⟨Z599,(R Z3956 u76 76),Z599,Z599⟩,Z1532,Z2385,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z847 65),Z4064,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 Z1799 107),Z2611,Z3319⟩,⟨⟨(R Z1072 u69 69),Z4151,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 (R u71 Z1997 71) 101),Z2755,Z3616⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1320,(R u37 Z2294 37),Z2903⟩,⟨⟨Z675,Z3975,Z675,Z675⟩,Z1563,(R Z2458 u64 64),Z3186⟩,⟨⟨(R u84 Z892 84),Z4084,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1847,Z2648,Z3372⟩,⟨⟨Z1100,Z4167,Z1100,Z1100⟩,Z2055,Z2781,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1151,Z2150,Z2805⟩,⟨⟨(R u1 Z396 1),Z3884,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1472,Z2343,(R u121 Z2941 121)⟩,⟨⟨Z759,Z4016,Z759,Z759⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),(R Z3236 u64 64)⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z4110,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,(R u101 Z1891 101),Z2684,Z3477⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,Z1198,Z2223,Z2841⟩,⟨⟨Z483,(R Z3942 u76 76),Z483,Z483⟩,Z1510,Z2368,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4050 u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,Z1753,Z2570,Z3296⟩,⟨⟨Z1028,Z4131,Z1028,Z1028⟩,(R u101 Z1933 101),(R u101 Z2729 101),Z3569⟩⟩,⟨⟨⟨Z287,Z3824,Z287,Z287⟩,(R u121 (R u91 Z1265 91) 121),(R u107 Z2257 107),(R Z2883 u64 64)⟩,⟨⟨Z609,Z3961,Z609,Z609⟩,Z1536,(R Z2408 u43 43),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z856 65),(R Z4068 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1822,Z2620,Z3325⟩,⟨⟨Z1077,Z4155,Z1077,Z1077⟩,Z2022,Z2762,Z3620⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3862,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2310 101),Z2909⟩,⟨⟨Z679,Z3979,Z679,Z679⟩,(R u91 Z1590 91),Z2462,Z3198⟩,⟨⟨Z899,Z4092,Z899,Z899⟩,Z1857,Z2653,Z3384⟩,⟨Z1117,Z2064,Z2788,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1127,(R u121 (R u107 Z2093 107) 121),Z2794⟩,⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1406 28),Z2325,(R u57 Z2921 57)⟩,⟨⟨Z700,Z4004,Z700,Z700⟩,(R u28 Z1611 28),Z2482,(R Z3206 u122 122)⟩,⟨⟨(R u84 Z905 84),Z4098,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1868,Z2664,Z3397⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z2813⟩,⟨⟨Z447,Z3903,Z447,Z447⟩,Z1498,Z2348,(R u57 Z3000 57)⟩,⟨⟨Z769,Z4022,Z769,Z769⟩,Z1724,(R u121 Z2529 121),Z3252⟩,⟨⟨(R u84 Z1000 84),Z4118,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 Z1899 101),(R u84 Z2689 84),Z3506⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3784,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1212,Z2238,Z2856⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z3948 u76 76),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1515,Z2373,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z817 1),Z4056,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1758,(R Z2589 u122 122),Z3307⟩,⟨⟨(R Z1046 u5 5),Z4137,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1939 101),(R u101 Z2740 101),Z3591⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1279 121),(R Z2275 u76 76),Z2888⟩,⟨⟨Z635,Z3967,Z635,Z635⟩,(R Z1548 u96 96),(R Z2432 u79 79),Z3155⟩,⟨⟨Z873,(R Z4074 u96 96),Z873,Z873⟩,Z1836,Z2633,Z3335⟩,⟨⟨Z1088,Z4160,Z1088,Z1088⟩,Z2033,Z2768,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3703,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u7 Z1137 7),Z2119,Z2798⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 (R (R Z1416 u20 20) u27 27) 28),Z2333,(R u57 Z2925 57)⟩,⟨⟨Z704,Z4008,Z704,Z704⟩,(R u28 Z1623 28),Z2486,Z3211⟩,⟨⟨Z909,Z4102,Z909,Z909⟩,(R u37 Z1875 37),(R u84 Z2677 84),Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),(R u107 (R u75 Z2200 75) 107),Z2824⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,Z1502,Z2358,(R u28 Z3061 28)⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,Z1732,Z2557,(R Z3260 u123 123)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z4123,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u37 Z1906 37),(R u84 Z2693 84),Z3540⟩⟩,⟨⟨⟨Z247,Z3791,Z247,Z247⟩,Z1224,Z2242,Z2862⟩,⟨⟨(R u28 Z563 28),(R Z3953 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1519,Z2379,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z840 65),Z4061,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1765,Z2594,(R Z3316 u96 96)⟩,⟨⟨Z1058,Z4148,Z1058,Z1058⟩,(R u37 (R u7 Z1973 7) 37),Z2748,Z3613⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3835,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u28 Z1302 28),(R u37 Z2287 37),Z2894⟩,⟨⟨Z652,Z3971,Z652,Z652⟩,Z1556,Z2444,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z885 u20 20),(R Z4078 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1844,(R Z2645 u123 123),Z3351⟩,⟨⟨Z1094,Z4164,Z1094,Z1094⟩,Z2052,Z2772,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1146 7),(R Z2141 u58 58),Z2802⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,Z1469,Z2340,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z720 7),Z4013,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),(R Z3233 u64 64)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z4107,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R u37 (R Z1888 u5 5) 37),Z2681,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,(R u107 (R u75 Z2209 75) 107),Z2834⟩,⟨⟨Z459,Z3937,Z459,Z459⟩,Z1507,Z2365,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1750,(R Z2565 u58 58),Z3292⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z4128,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u37 Z1912 37),(R u37 Z2714 37),Z3563⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3820,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R u107 Z2252 107),Z2878⟩,⟨⟨Z600,(R Z3957 u76 76),Z600,Z600⟩,Z1533,Z2386,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z849 65),(R Z4065 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1814 u67 67),Z2615,Z3321⟩,⟨⟨(R Z1073 u69 69),Z4152,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 (R u71 Z1999 71) 101),Z2757,Z3617⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3859,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1331,Z2299,Z2906⟩,⟨⟨Z676,Z3976,Z676,Z676⟩,Z1568,(R Z2459 u64 64),Z3188⟩,⟨⟨(R u84 Z894 84),Z4085,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1848,Z2649,Z3373⟩,⟨Z1102,Z2056,Z2783,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3743,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1158 71),Z2152,Z2806⟩,⟨⟨(R u1 Z405 1),Z3885,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1475,Z2344,(R u121 Z2942 121)⟩,⟨⟨Z761,Z4018,Z761,Z761⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3241⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z4111,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,(R u101 Z1892 101),Z2685,Z3488⟩⟩,⟨⟨⟨Z156,Z3778,Z156,Z156⟩,Z1202,Z2234,Z2843⟩,⟨⟨Z484,(R Z3944 u76 76),Z484,Z484⟩,Z1511,Z2369,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4051,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,Z1754,Z2577,Z3298⟩,⟨⟨Z1032,Z4133,Z1032,Z1032⟩,(R u101 Z1934 101),(R u101 Z2732 101),Z3570⟩⟩,⟨⟨⟨Z288,Z3826,Z288,Z288⟩,(R u121 Z1268 121),Z2260,(R Z2884 u64 64)⟩,⟨⟨Z618,Z3962,Z618,Z618⟩,Z1543,(R u107 Z2409 107),(R u121 Z3143 121)⟩,⟨⟨Z859,(R Z4069 u96 96),Z859,Z859⟩,Z1824,Z2621,Z3327⟩,⟨⟨Z1079,Z4156,Z1079,Z1079⟩,Z2025,Z2764,Z3632⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3863,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z2910⟩,⟨⟨Z681,Z3999,Z681,Z681⟩,(R u91 Z1592 91),Z2463,Z3199⟩,⟨⟨(R u84 Z901 84),Z4094,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1860,Z2655,Z3385⟩,⟨Z1123,(R u57 Z2070 57),Z2790,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R u121 Z2096 121),Z2795⟩,⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1407 28),Z2329,(R u57 Z2922 57)⟩,⟨⟨Z701,Z4005,Z701,Z701⟩,(R u28 Z1612 28),Z2483,(R Z3207 u122 122)⟩,⟨⟨(R u84 Z906 84),Z4099,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1869,Z2674,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z2815⟩,⟨⟨Z450,(R Z3909 u96 96),Z450,Z450⟩,Z1499,Z2349,(R u57 Z3001 57)⟩,⟨⟨Z770,Z4023,Z770,Z770⟩,Z1726,(R u121 Z2532 121),Z3257⟩,⟨⟨(R u84 Z1003 84),Z4119,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u101 Z1901 101),Z2690,Z3524⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3786,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1215 84),Z2239,Z2857⟩,⟨⟨(R (R Z490 u73 73) u76 76),(R Z3949 u76 76),(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1516,Z2374,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z823 1),Z4058,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1760,(R Z2591 u122 122),(R Z3313 u96 96)⟩,⟨⟨Z1051,Z4138,Z1051,Z1051⟩,(R u101 Z1941 101),(R u101 Z2742 101),Z3594⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3831,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1288,(R u37 Z2278 37),Z2889⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z3968,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,(R Z1550 u96 96),Z2435,Z3158⟩,⟨⟨Z882,(R Z4075 u96 96),Z882,Z882⟩,Z1839,(R Z2641 u123 123),Z3337⟩,⟨⟨Z1089,Z4161,Z1089,Z1089⟩,Z2034,Z2769,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3707,Z35,Z35⟩,(R u7 Z1139 7),Z2126,Z2799⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2335,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z713 7),Z4010,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1630 u64 64),Z2487,Z3226⟩,⟨⟨Z910,Z4103,Z910,Z910⟩,(R u37 Z1879 37),Z2678,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u107 (R u75 Z2203 75) 107),Z2829⟩,⟨⟨Z455,Z3931,Z455,Z455⟩,Z1503,Z2359,(R u28 Z3072 28)⟩,⟨⟨Z774,Z4028,Z774,Z774⟩,Z1734,Z2560,(R Z3262 u123 123)⟩,⟨⟨(R u84 Z1019 84),Z4125,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u37 Z1907 37),Z2694,Z3542⟩⟩,⟨⟨⟨Z261,Z3801,Z261,Z261⟩,(R u84 Z1227 84),Z2243,Z2865⟩,⟨⟨(R u28 Z565 28),(R Z3954 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,Z1520,Z2380,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z843 65),Z4062,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1787 u43 43),Z2600,Z3317⟩,⟨⟨Z1067,Z4149,Z1067,Z1067⟩,(R u37 (R u7 Z1974 7) 37),Z2753,Z3614⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1305,(R u37 Z2290 37),Z2896⟩,⟨⟨Z653,Z3973,Z653,Z653⟩,Z1557,Z2450,(R Z3183 u58 58)⟩,⟨⟨(R Z887 u20 20),Z4079,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1845,(R Z2646 u123 123),Z3352⟩,⟨⟨Z1095,Z4165,Z1095,Z1095⟩,Z2053,Z2773,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1148 7),(R Z2142 u58 58),Z2803⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1470,Z2341,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z725 7),Z4014,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),(R Z3234 u64 64)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z4108,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,(R u101 Z1889 101),(R u84 Z2682 84),Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,(R u107 (R u75 Z2211 75) 107),Z2837⟩,⟨⟨Z460,(R Z3939 u76 76),Z460,Z460⟩,Z1508,Z2366,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,Z1751,(R Z2566 u58 58),Z3293⟩,⟨⟨Z1023,Z4129,Z1023,Z1023⟩,Z1931,(R u37 Z2716 37),Z3566⟩⟩,⟨⟨⟨Z284,Z3821,Z284,Z284⟩,(R u57 Z1253 57),(R u107 Z2254 107),(R Z2880 u64 64)⟩,⟨⟨Z602,(R Z3958 u76 76),Z602,Z602⟩,Z1534,Z2392,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z853 65),(R Z4066 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1818,Z2616,Z3322⟩,⟨⟨(R Z1075 u69 69),Z4153,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 (R u71 Z2000 71) 101),Z2758,Z3618⟩⟩,⟨⟨⟨Z334,Z3860,Z334,Z334⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2304 101),Z2907⟩,⟨⟨Z677,Z3977,Z677,Z677⟩,Z1569,(R Z2460 u64 64),Z3192⟩,⟨⟨Z895,Z4086,Z895,Z895⟩,Z1853,Z2650,Z3375⟩,⟨Z1104,Z2057,Z2784,Z3665⟩⟩⟩,⟨⟨⟨⟨Z61,Z3746,Z61,Z61⟩,(R u71 Z1163 71),Z2158,Z2807⟩,⟨⟨Z440,Z3886,Z440,Z440⟩,Z1477,Z2345,(R u121 Z2943 121)⟩,⟨⟨Z764,(R Z4019 u96 96),Z764,Z764⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3246⟩,⟨⟨(R u91 Z958 91),Z4112,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u101 Z1895 101),(R u84 Z2686 84),Z3495⟩⟩,⟨⟨⟨Z159,Z3780,Z159,Z159⟩,(R Z1203 u20 20),Z2235,Z2850⟩,⟨⟨Z485,(R (R Z3945 u76 76) u96 96),Z485,Z485⟩,Z1512,Z2370,Z3105⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4052,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,Z1755,Z2579,Z3301⟩,⟨⟨Z1034,Z4134,Z1034,Z1034⟩,(R u101 Z1936 101),(R u101 Z2734 101),Z3582⟩⟩,⟨⟨⟨Z290,Z3827,Z290,Z290⟩,(R u121 Z1270 121),Z2261,(R Z2885 u64 64)⟩,⟨⟨(R Z620 u5 5),Z3964,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1544,Z2411,(R u121 Z3144 121)⟩,⟨⟨Z864,(R Z4070 u96 96),Z864,Z864⟩,Z1830,Z2623,Z3328⟩,⟨⟨Z1081,Z4157,Z1081,Z1081⟩,Z2028,Z2765,Z3633⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3864,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2313 101),Z2911⟩,⟨⟨Z690,Z4001,Z690,Z690⟩,(R u91 Z1597 91),Z2464,Z3200⟩,⟨⟨(R u84 Z902 84),Z4095,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1865,Z2658,Z3386⟩,⟨Z1124,(R u57 Z2074 57),Z2791,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1132 7),(R u121 (R u107 Z2102 107) 121),Z2796⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1410 28),Z2330,(R u57 Z2923 57)⟩,⟨⟨Z702,Z4006,Z702,Z702⟩,(R u28 Z1617 28),Z2484,(R Z3209 u122 122)⟩,⟨⟨Z907,Z4100,Z907,Z907⟩,Z1870,Z2675,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z2817⟩,⟨⟨Z451,Z3915,Z451,Z451⟩,Z1500,Z2354,(R u57 Z3010 57)⟩,⟨⟨Z771,Z4024,Z771,Z771⟩,Z1728,Z2537,(R Z3258 u123 123)⟩,⟨⟨(R u84 Z1006 84),Z4120,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2691 84),Z3531⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3787,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1220 84),Z2240,Z2858⟩,⟨⟨(R u28 Z558 28),(R Z3950 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1517,Z2375,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z825 1),Z4059,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1761,(R Z2592 u122 122),(R Z3314 u96 96)⟩,⟨⟨Z1054,Z4139,Z1054,Z1054⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2745 101),Z3596⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3832,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1299 28),(R u37 Z2281 37),Z2890⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z3969,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1553,Z2437,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z883,(R Z4076 u96 96),Z883,Z883⟩,Z1840,(R Z2642 u123 123),Z3338⟩,⟨⟨Z1091,Z4162,Z1091,Z1091⟩,Z2048,Z2770,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1143 7),(R Z2138 u58 58),Z2800⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1447,Z2336,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z714 7),Z4011,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3231⟩,⟨⟨Z917,Z4104,Z917,Z917⟩,(R u37 Z1880 37),Z2679,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1184,(R u107 (R u75 Z2205 75) 107),Z2830⟩,⟨⟨Z456,Z3933,Z456,Z456⟩,Z1504,Z2361,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,Z1735,(R Z2562 u58 58),(R Z3263 u123 123)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z4126,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u37 Z1908 37),Z2700,Z3545⟩⟩,⟨⟨⟨Z264,Z3805,Z264,Z264⟩,(R Z1232 u96 96),(R u107 Z2250 107),Z2869⟩,⟨⟨(R Z568 u11 11),(R Z3955 u76 76),(R Z568 u11 11),(R Z568 u11 11)⟩,Z1531,Z2382,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z845 65),Z4063,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1791 u43 43),Z2606,Z3318⟩,⟨⟨(R Z1070 u69 69),Z4150,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 (R u71 Z1988 71) 101),Z2754,Z3615⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z2900⟩,⟨⟨Z673,Z3974,Z673,Z673⟩,Z1562,(R Z2456 u64 64),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u84 Z891 84),Z4080,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1846,Z2647,Z3353⟩,⟨⟨Z1097,Z4166,Z1097,Z1097⟩,Z2054,Z2780,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1149 7),(R Z2143 u58 58),Z2804⟩,⟨⟨(R u1 Z395 1),Z3883,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1471,Z2342,(R u121 Z2940 121)⟩,⟨⟨Z758,Z4015,Z758,Z758⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),(R Z3235 u64 64)⟩,⟨⟨(R u84 Z947 84),Z4109,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 Z1890 101),(R u84 Z2683 84),Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1197,(R (R u107 Z2217 107) u123 123),Z2839⟩,⟨⟨Z464,(R Z3941 u76 76),Z464,Z464⟩,Z1509,Z2367,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z799,Z4033,Z799,Z799⟩,Z1752,(R Z2567 u58 58),Z3295⟩,⟨⟨Z1025,Z4130,Z1025,Z1025⟩,(R u101 Z1932 101),Z2722,Z3568⟩⟩,⟨⟨⟨Z286,Z3823,Z286,Z286⟩,(R u57 Z1254 57),(R u107 Z2255 107),(R Z2881 u64 64)⟩,⟨⟨Z605,(R Z3959 u76 76),Z605,Z605⟩,Z1535,(R Z2404 u43 43),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z854 65),(R Z4067 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1819,Z2618,Z3324⟩,⟨⟨Z1076,Z4154,Z1076,Z1076⟩,Z2011,Z2760,Z3619⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2307 101),Z2908⟩,⟨⟨Z678,Z3978,Z678,Z678⟩,(R Z1579 u27 27),(R Z2461 u64 64),Z3193⟩,⟨⟨Z897,Z4090,Z897,Z897⟩,Z1854,Z2652,Z3382⟩,⟨Z1109,Z2059,Z2786,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1165 71),(R Z2164 u122 122),Z2808⟩,⟨⟨Z441,(R Z3895 u76 76),Z441,Z441⟩,Z1495,Z2346,(R u121 Z2944 121)⟩,⟨⟨Z765,Z4020,Z765,Z765⟩,Z1712,(R u121 Z2523 121),Z3247⟩,⟨⟨(R u91 Z961 91),Z4113,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u101 Z1896 101),Z2687,Z3500⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3782,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1205 u20 20),Z2236,Z2853⟩,⟨⟨Z486,(R Z3946 u76 76),Z486,Z486⟩,Z1513,Z2371,(R u57 Z3106 57)⟩,⟨⟨Z811,Z4053,Z811,Z811⟩,Z1756,Z2586,Z3302⟩,⟨⟨Z1038,Z4135,Z1038,Z1038⟩,(R u101 Z1937 101),(R u101 Z2736 101),Z3583⟩⟩,⟨⟨⟨Z293,Z3828,Z293,Z293⟩,(R u121 (R u91 Z1274 91) 121),Z2263,Z2886⟩,⟨⟨(R Z621 u5 5),(R Z3965 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1545,(R u107 Z2414 107),(R u121 Z3149 121)⟩,⟨⟨Z869,(R Z4072 u96 96),Z869,Z869⟩,Z1831,Z2627,Z3331⟩,⟨⟨Z1083,Z4158,Z1083,Z1083⟩,Z2029,Z2766,Z3635⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 (R u75 Z1384 75) 91),(R u101 Z2316 101),(R u57 Z2919 57)⟩,⟨⟨Z694,(R Z4002 u96 96),Z694,Z694⟩,(R (R Z1603 u79 79) u96 96),Z2470,Z3204⟩,⟨⟨(R u84 Z903 84),Z4096,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1866,Z2659,Z3388⟩,⟨Z1125,(R u57 Z2083 57),Z2792,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
