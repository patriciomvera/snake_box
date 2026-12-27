import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13893107776) (lf 286725) (lf 286725)) (lf 132504104607889) (lf 48933972287513) (lf 16577650871)) (node (lf 14295441557) (lf 35738356244527) (lf 105785658223678075989245982) (lf 3244301)) (node (lf 4228128799) (lf 126457663258823) (lf 131407143297191) (lf 3473751)) (node (lf 15503581351) (lf 123709085556881) (lf 132507192090855) (lf 105563317338136))) (node (node (node (lf 10268844169) (lf 13422420040) (lf 10268844169) (lf 10268844169)) (lf 93696104703966975552176150) (lf 1008925627905638600) (lf 16846266557)) (node (lf 100615985504407) (lf 140200551866551) (lf 106389051217826615441096736) (lf 3522845)) (node (lf 35736342749213) (lf 119311039013061) (lf 7047258185) (lf 3539301)) (node (lf 58827831877675) (lf 1761491) (lf 132507192107217) (lf 10469531676))) (node (node (node (lf 1433745) (lf 15302516836) (lf 1433745) (lf 1433745)) (lf 67624193450011) (lf 14967070875) (lf 1148553160883421374)) (node (lf 88520954912905) (lf 106115691421873) (lf 6913040483) (lf 3359035)) (node (lf 88521223381137) (lf 1794255) (lf 7449960491) (lf 3506547)) (node (lf 90673421238059478307602444) (lf 990910679573217428) (lf 974931) (lf 13892943916))) (node (node (node (lf 14027071633) (lf 131955757547606) (lf 14027071633) (lf 14027071633)) (lf 35738221912093) (lf 123709890928845) (lf 3285391)) (node (lf 15944730714125) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3195211)) (node (lf 2886000675) (lf 663631) (lf 16175177963) (lf 10469212167)) (node (lf 16040452267) (lf 9076798002144061472918) (lf 958549) (lf 131953610063926)))) (node (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 1540260) (lf 6510288921) (lf 8523833403)) (node (lf 14295441557) (lf 34638576148511) (lf 140202833862871) (lf 3260687)) (node (lf 6375596055) (lf 40136939708425) (lf 9076843046387410583718) (lf 3211615)) (node (lf 11208532105) (lf 132505178546321) (lf 132507192058031) (lf 13892780056))) (node (node (node (lf 109961364504713) (lf 123158724870216) (lf 109961364504713) (lf 109961364504713)) (lf 104465886920854) (lf 1008925627771322520) (lf 16779149500)) (node (lf 14429708439) (lf 140200551833759) (lf 123710025179297) (lf 3506467)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 132506789404873) (lf 3506535)) (node (lf 128655344124075) (lf 46734814781461) (lf 132507057660081) (lf 116558702215196))) (node (node (node (lf 113261375897744) (lf 16107823216) (lf 113261375897744) (lf 113261375897744)) (lf 94905178124558541550600218) (lf 1810525) (lf 1040449)) (node (lf 972861642219094152) (lf 106115489988768) (lf 6913024035) (lf 3375425)) (node (lf 123705863938193) (lf 1679437) (lf 15906726059) (lf 3408249)) (node (lf 8707709976289488486540) (lf 52232641372183) (lf 811091) (lf 125355869110316))) (node (node (node (lf 1269909) (lf 131956428636256) (lf 1269909) (lf 1269909)) (lf 12685107357) (lf 15101304989) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 125907840344261) (lf 1062977070778040516) (lf 3440973)) (node (lf 55528357404677) (lf 1712335) (lf 132507057823949) (lf 13422362631)) (node (lf 1450033) (lf 48934106603593) (lf 974951) (lf 12482895930)))) (node (node (node (node (lf 319495) (lf 13422362691) (lf 319495) (lf 319495)) (lf 1499191) (lf 119311441764505) (lf 2056427)) (node (lf 47830836387863) (lf 106115691405487) (lf 140202699612319) (lf 3277079)) (node (lf 12819112095) (lf 99135754527527676485861384) (lf 62129454243941) (lf 3440993)) (node (lf 15637717129) (lf 1728595) (lf 140203773452463) (lf 125354526933016))) (node (node (node (lf 9887797121270329483268) (lf 139651399532616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1107989974220062870) (lf 6376087579) (lf 2089087)) (node (lf 1253401) (lf 1581121) (lf 123709890896033) (lf 3309863)) (node (lf 35736342700049) (lf 647245) (lf 16175145189) (lf 3211631)) (node (lf 26941055082509) (lf 102762974708232082422267924) (lf 1085498367919390896) (lf 126454307012636))) (node (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 105016045559963) (lf 53332555767837) (lf 794689)) (node (lf 32437673631771) (lf 811075) (lf 15772475619) (lf 3547567)) (node (lf 123708011454609) (lf 14832771277) (lf 9224444023324234498218) (lf 3506553)) (node (lf 3154468903) (lf 103367511432038939215052822) (lf 2056439) (lf 109963377180726))) (node (node (node (lf 115459056910484) (lf 139653278580836) (lf 115459056910484) (lf 115459056910484)) (lf 12953559197) (lf 14832738461) (lf 3522821)) (node (lf 103914654638235) (lf 125358017413317) (lf 1892455) (lf 3391829)) (node (lf 1876133) (lf 1712209) (lf 15906676909) (lf 15301640199)) (node (lf 12953460911) (lf 53332287348761) (lf 7986798679) (lf 123157785346106)))) (node (node (node (node (lf 40133852209157) (lf 15301640259) (lf 40133852209157) (lf 40133852209157)) (lf 30239992635415) (lf 123709622493385) (lf 17114816731)) (node (lf 10256777044239291965446) (lf 106115691372703) (lf 9371950412022486253726) (lf 3490073)) (node (lf 14966841503) (lf 128107132035271) (lf 62129454243913) (lf 3391845)) (node (lf 127555161342088) (lf 14430150867) (lf 1974385) (lf 94568469331996))) (node (node (node (lf 647199) (lf 14362992726) (lf 647199) (lf 647199)) (lf 4362543129) (lf 16846135515) (lf 1148555360443678942)) (node (lf 84628054252196339615170568) (lf 4362575929) (lf 1013431976714698912) (lf 3359031)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 1925227) (lf 3342703)) (node (lf 90671650296583557193433100) (lf 121510599237781) (lf 958563) (lf 102266124582956))) (node (node (node (lf 10805715081) (lf 139652204838996) (lf 10805715081) (lf 10805715081)) (lf 1548349) (lf 15101305051) (lf 3187075)) (node (lf 120409073885339) (lf 55531042054213) (lf 107598678076773038304280644) (lf 3408201)) (node (lf 8265006124671624773776) (lf 13758931085) (lf 59930565189677) (lf 3416479)) (node (lf 11879702699) (lf 9076798002144061571270) (lf 2056403) (lf 117659958689846))) (node (node (lf 46730922074117) (lf 1548461) (lf 53332690034719) (lf 3211529)) (node (lf 121506840682645) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3539285)) (node (lf 56628540203047) (lf 123709085556937) (lf 62129856929895) (lf 85772107743256)) (node (lf 16174686381) (lf 53332287332425) (lf 17114783959) (lf 139650460008506))))) (node (node (node (node (node (lf 286727) (lf 116561118134336) (lf 286727) (lf 286727)) (lf 3959873587) (lf 5973385241) (lf 1144050110474928310)) (node (lf 1286293) (lf 35738356211759) (lf 123710025195735) (lf 3162383)) (node (lf 2080595991) (lf 126458200178887) (lf 9076870068535266394310) (lf 3490135)) (node (lf 15503646887) (lf 132505178579089) (lf 140203907735787) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 93696104730989123407757334) (lf 1008925627905638552) (lf 16846135485)) (node (lf 118208171548823) (lf 140200551866543) (lf 123710025212121) (lf 3359011)) (node (lf 53328528793629) (lf 128107668906181) (lf 7584161865) (lf 3359079)) (node (lf 10994736874783114616866) (lf 1794259) (lf 132507192107185) (lf 109961632350236))) (node (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 94902964506261946789871642) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 720660063086346376) (lf 106115691421857) (lf 7181475939) (lf 3440955)) (node (lf 106113677893785) (lf 1925327) (lf 109412288176133265261609002) (lf 3539315)) (node (lf 103915728511147) (lf 972894631594852500) (lf 974899) (lf 116559775957036))) (node (node (node (lf 14027202705) (lf 139652339056726) (lf 14027202705) (lf 14027202705)) (lf 12953559227) (lf 15101305045) (lf 3293443)) (node (lf 33537051025429) (lf 97926090784102505085681668) (lf 130307497681093) (lf 3244363)) (node (lf 87650737709102135901454371) (lf 647239) (lf 15906726117) (lf 11543085063)) (node (lf 12819226791) (lf 9076798001593970114710) (lf 7852564565) (lf 139650191573046)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126456722931776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1540244) (lf 5973286937) (lf 8255266875)) (node (lf 14295474325) (lf 69823216705591) (lf 123710025162911) (lf 3293455)) (node (lf 6375858207) (lf 99135754527527676485877828) (lf 9076870068535266164902) (lf 3277151)) (node (lf 15637733541) (lf 132506252353681) (lf 140203907735727) (lf 116558433779736))) (node (node (node (lf 24740957921293) (lf 125357748158536) (lf 24740957921293) (lf 24740957921293)) (lf 135252682399910) (lf 1794139) (lf 16779018428)) (node (lf 14429905047) (lf 7084410014100092207262) (lf 123710025113761) (lf 3309861)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 16175145191) (lf 3539303)) (node (lf 1417261) (lf 102762974726248130400632900) (lf 1085498367919587536) (lf 117658213859356))) (node (node (node (lf 1187857) (lf 17046683727) (lf 1187857) (lf 1187857)) (lf 94905178115550791936065562) (lf 53332555817045) (lf 8523620417)) (node (lf 972865490711134344) (lf 565315) (lf 7181459491) (lf 3408193)) (node (lf 106113677861009) (lf 6241755205) (lf 16040943843) (lf 3424633)) (node (lf 1433647) (lf 103367511432038939215151174) (lf 811059) (lf 131952938975276))) (node (node (node (lf 1728661) (lf 139653010145376) (lf 1728661) (lf 1728661)) (lf 1548475) (lf 14832804045) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 125908377215173) (lf 1062977070778040484) (lf 3178833)) (node (lf 1315075282931302404) (lf 1695943) (lf 16175177933) (lf 14227767303)) (node (lf 35737416622125) (lf 5973401685) (lf 974935) (lf 13893058618)))) (node (node (node (node (lf 581639) (lf 14227767363) (lf 581639) (lf 581639)) (lf 34638441930791) (lf 123709622509769) (lf 2056411)) (node (lf 47832447000599) (lf 106115691405471) (lf 140202699579551) (lf 3375385)) (node (lf 14966595743) (lf 114912455614661) (lf 7047274597) (lf 3490145)) (node (lf 96768164659336) (lf 5839167571) (lf 8855513644349823500462) (lf 126454038577176))) (node (node (node (lf 94568470151309) (lf 14227767375) (lf 94568470151309) (lf 94568470151309)) (lf 35737953558553) (lf 104576584825608357357961242) (lf 69826438225983)) (node (lf 13745439023113) (lf 4362592317) (lf 123709622460577) (lf 3326247)) (node (lf 53330676293657) (lf 876621) (lf 15638241481) (lf 3244399)) (node (lf 59926672416805) (lf 102762974726248130400518164) (lf 1085498367650955440) (lf 131951865233436))) (node (node (node (lf 5436219409) (lf 125358553464916) (lf 5436219409) (lf 5436219409)) (lf 1126004373065261226) (lf 53332555702301) (lf 7584096321)) (node (lf 50031738724379) (lf 1613893) (lf 128658297356515) (lf 3178821)) (node (lf 7084274890716363292816) (lf 15906513101) (lf 1941613) (lf 3539321)) (node (lf 4228243495) (lf 122610110881991) (lf 2023651) (lf 12214460470))) (node (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 1581245) (lf 8265136760400524181660) (lf 3547567)) (node (lf 103914386186381) (lf 125358554284229) (lf 57731273252903) (lf 3424597)) (node (lf 1368103) (lf 53331750395977) (lf 15906480301) (lf 15435874311)) (node (lf 16174686383) (lf 5973401673) (lf 7986798647) (lf 125356808634426)))) (node (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 93694038668630720082395158) (lf 123709622493337) (lf 17114816699)) (node (lf 10671562903) (lf 140200686117047) (lf 1843297) (lf 3522841)) (node (lf 8191210140627843104918) (lf 114912455614601) (lf 7047274569) (lf 3424613)) (node (lf 127555161325704) (lf 14698586323) (lf 62129856946257) (lf 100066027552796))) (node (node (node (lf 647215) (lf 15033172047) (lf 647215) (lf 647215)) (lf 1531963) (lf 14832853147) (lf 1148555360443678910)) (node (lf 84628054252200188107210760) (lf 4362543153) (lf 1013431976446263456) (lf 3408183)) (node (lf 106113677910169) (lf 1695949) (lf 7449976939) (lf 3482023)) (node (lf 90673421238059478307651620) (lf 119311307415701) (lf 958547) (lf 105564659515436))) (node (node (node (lf 11879456905) (lf 123159664394326) (lf 11879456905) (lf 11879456905)) (lf 35738222026797) (lf 14832853205) (lf 3195139)) (node (lf 14698373275) (lf 46734143692805) (lf 107598678076773038304280612) (lf 3457353)) (node (lf 8265006124671624741008) (lf 15906611405) (lf 62129722662957) (lf 3383707)) (node (lf 12819243183) (lf 8191327264458147414166) (lf 1859795) (lf 123157516910646))) (node (node (lf 46731190509573) (lf 1548445) (lf 69825498701855) (lf 3227913)) (node (lf 121508719763613) (lf 98530627489893313900199942) (lf 108203214782563847118569510) (lf 3359063)) (node (lf 10846928735012479320070) (lf 132505178579145) (lf 69826572574823) (lf 94568200896536)) (node (lf 12953460881) (lf 6510288981) (lf 17114783927) (lf 12885450816))))) (node (node (node (node (node (lf 1161964990027055108) (lf 117660629778496) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 3959840803) (lf 6510288969) (lf 13872483031964266987576)) (node (lf 1745045) (lf 35738356211743) (lf 140202833862875) (lf 3211535)) (node (lf 6375596059) (lf 1646665) (lf 9076870068535266394278) (lf 3539287)) (node (lf 126456052433063) (lf 132506252353737) (lf 132507192090799) (lf 109961363914776))) (node (node (node (lf 13490069641) (lf 116561655005256) (lf 13490069641) (lf 13490069641)) (lf 93696104730988573316399126) (lf 977398781112287384) (lf 15906611389)) (node (lf 118209782161559) (lf 140200551866527) (lf 123710025212113) (lf 3391779)) (node (lf 35736342749209) (lf 119310502109321) (lf 132506789404901) (lf 3408231)) (node (lf 102266259734699) (lf 1744981) (lf 132507192074417) (lf 10469629980))) (node (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 94905178124558541550665770) (lf 16846119067) (lf 1040497)) (node (lf 7969714099905612644488) (lf 106115624304816) (lf 6778806307) (lf 3522875)) (node (lf 123705863938201) (lf 1925339) (lf 16040960235) (lf 3252619)) (node (lf 103915728511117) (lf 990909030104334484) (lf 1007699) (lf 117659287601196))) (node (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953559227) (lf 123709890928797) (lf 3326211)) (node (lf 51129237020685) (lf 97926681079912863791333380) (lf 125909316706469) (lf 3260747)) (node (lf 1351717) (lf 778319) (lf 15906726061) (lf 12482723847)) (node (lf 16040452263) (lf 1777753) (lf 2023543) (lf 105565599039546)))) (node (node (node (node (lf 73735) (lf 131954281152576) (lf 73735) (lf 73735)) (lf 1343636) (lf 123709622509781) (lf 8255135803)) (node (lf 1237015) (lf 69823216705583) (lf 140202833862815) (lf 3440913)) (node (lf 10805829787) (lf 99135754527523827993837576) (lf 9076870067985174806694) (lf 3318163)) (node (lf 11879620745) (lf 8265082710607389065360) (lf 140203773485287) (lf 117657945423896))) (node (node (node (lf 24740957888517) (lf 126457259802696) (lf 24740957888517) (lf 24740957888517)) (lf 135252682399894) (lf 6376104027) (lf 137454792966332)) (node (lf 118209782210711) (lf 9371810785588751483038) (lf 123709890961617) (lf 3211559)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 15638257865) (lf 3441003)) (node (lf 59926672416811) (lf 102762089264516544363790356) (lf 1085498367919587504) (lf 123155772080156))) (node (node (node (lf 1140957193) (lf 17047347326) (lf 1140957193) (lf 1140957193)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 925793)) (node (lf 972865490711117960) (lf 581699) (lf 15504023779) (lf 3440961)) (node (lf 123705863905425) (lf 100344827939109294114897932) (lf 16846282987) (lf 3449251)) (node (lf 3288719403) (lf 103367511432038939215151126) (lf 679987) (lf 139649520484396))) (node (node (node (lf 1269911) (lf 126459138850916) (lf 1269911) (lf 1269911)) (lf 12685107373) (lf 121510330736797) (lf 3490053)) (node (lf 85837127663780156267462668) (lf 125908377247941) (lf 1062975421309026468) (lf 3342673)) (node (lf 1417381) (lf 1827023) (lf 16175177901) (lf 14362001415)) (node (lf 35737416605713) (lf 48934106603545) (lf 974903) (lf 116560715481146)))) (node (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 34638441930775) (lf 123709622509721) (lf 2056379)) (node (lf 47832447049751) (lf 140200686117051) (lf 8265145767599913156766) (lf 3408153)) (node (lf 12819095707) (lf 119310502125765) (lf 57731273498697) (lf 3514795)) (node (lf 127555161342116) (lf 6107603027) (lf 9372026984762365821102) (lf 131951596797976))) (node (node (node (lf 112161730035853) (lf 14228774996) (lf 112161730035853) (lf 112161730035853)) (lf 4362543159) (lf 14967087323) (lf 140204310388927)) (node (lf 31337759301641) (lf 4362592313) (lf 1013431976714764496) (lf 3309867)) (node (lf 88521357631641) (lf 745551) (lf 16175145161) (lf 3285391)) (node (lf 59927477723173) (lf 121510599237843) (lf 1085497268139327664) (lf 139648446742556))) (node (node (node (lf 82209907429036952849055752) (lf 126458065109076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1126004373065261210) (lf 51132995575837) (lf 1729451533659799616)) (node (lf 10671595675) (lf 46734412161093) (lf 1876069) (lf 3342663)) (node (lf 8264866511433774596240) (lf 14832738501) (lf 62129722712165) (lf 3187075)) (node (lf 7449468967) (lf 122610110881943) (lf 2023635) (lf 13893025846))) (node (node (node (lf 15944596496389) (lf 139653412798566) (lf 15944596496389) (lf 15944596496389)) (lf 12953559213) (lf 1826911) (lf 3383707)) (node (lf 121508719730843) (lf 125358554316997) (lf 108203214782563847118798918) (lf 3473749)) (node (lf 56628003266595) (lf 53331750363153) (lf 8855504637150434525356) (lf 16107044871)) (node (lf 132504104607919) (lf 48934106505241) (lf 7986667575) (lf 126456320278586)))) (node (node (node (node (lf 9739988966106397196292) (lf 16107044931) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 93696104730989123407855654) (lf 119311307448473) (lf 16846250171)) (node (lf 12282175639) (lf 140200686117039) (lf 6510338129) (lf 3391773)) (node (lf 1318945) (lf 128107668906183) (lf 7584161893) (lf 3457381)) (node (lf 32438747504683) (lf 1745107) (lf 7584211025) (lf 102265050841116))) (node (node (node (lf 9961593105864873607174) (lf 15034081376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638576115739) (lf 14967070931) (lf 1148555360443547838)) (node (lf 84628054252200188107194376) (lf 4362543137) (lf 1013430876934635680) (lf 3506487)) (node (lf 123705863954585) (lf 1794253) (lf 7315742763) (lf 3359091)) (node (lf 90673421238059478307651596) (lf 121510330671253) (lf 958515) (lf 11543273516))) (node (node (node (lf 14026940553) (lf 125358687682646) (lf 14026940553) (lf 14026940553)) (lf 35738222026781) (lf 121510733455517) (lf 3227907)) (node (lf 981886983952629915) (lf 55530236715013) (lf 107598382910851810972958756) (lf 3490121)) (node (lf 8265006124671490523280) (lf 14832738445) (lf 59930162339885) (lf 3277185)) (node (lf 16040468655) (lf 9076798002144061571222) (lf 137455464104146) (lf 125356540198966))) (node (node (lf 10537345173) (lf 1564735) (lf 69825364451415) (lf 3293449)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 131407143526599) (lf 3408215)) (node (lf 10847144907794593103878) (lf 114912724066449) (lf 62129856897071) (lf 100065759117336)) (node (lf 16174817457) (lf 53332287332377) (lf 16577781975) (lf 109964048269376))))) (node (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (lf 12684927125) (lf 53332287234073) (lf 2056315)) (node (lf 10537345173) (lf 34638576148527) (lf 123710025195679) (lf 3244303)) (node (lf 4228112407) (lf 44535120453701) (lf 8781695141208057757862) (lf 3359067)) (node (lf 11879637157) (lf 123709085524113) (lf 140203907735783) (lf 10201194520))) (node (node (node (lf 13490135177) (lf 117661166649416) (lf 13490135177) (lf 13490135177)) (lf 105015642742935) (lf 1008925627905540248) (lf 16779149532)) (node (lf 12282224791) (lf 140200551833775) (lf 123710025212065) (lf 3457315)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 15638257893) (lf 3457383)) (node (lf 128654538801323) (lf 51132995625029) (lf 132507057856721) (lf 13892812828))) (node (node (node (lf 1695919) (lf 16107044943) (lf 1695919) (lf 1695919)) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 1040481)) (node (lf 972865490711134356) (lf 106115624304800) (lf 7181492323) (lf 3350935)) (node (lf 106113677893777) (lf 128657491869900) (lf 15906726115) (lf 3375481)) (node (lf 8707709976289488486564) (lf 1761367) (lf 1007667) (lf 123156845821996))) (node (node (node (lf 1237141) (lf 126458870415456) (lf 1237141) (lf 1237141)) (lf 12685107373) (lf 15101305037) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 117111747322053) (lf 128108474179749) (lf 3342667)) (node (lf 55528357404707) (lf 909391) (lf 16175177957) (lf 12885426183)) (node (lf 16040583343) (lf 53332287348821) (lf 1040503) (lf 109963645616186)))) (node (node (node (node (lf 188423) (lf 139650862661696) (lf 188423) (lf 188423)) (lf 12617810068) (lf 119311441764553) (lf 2089211)) (node (lf 30238650343447) (lf 106115691405495) (lf 140202699612375) (lf 3211543)) (node (lf 10805829783) (lf 99135754527527676485877768) (lf 1908841) (lf 3408225)) (node (lf 15637815461) (lf 8855378520966094717072) (lf 140203773485231) (lf 123155503644696))) (node (node (node (lf 42334217805837) (lf 131954818023496) (lf 42334217805837) (lf 42334217805837)) (lf 135252212498582) (lf 8255168603) (lf 15839494332)) (node (lf 963870386419859607) (lf 9371806279240076607646) (lf 123709890961569) (lf 3227943)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 132506789388489) (lf 3162479)) (node (lf 59926403964965) (lf 102762974726248130400632852) (lf 8892402629997261095088) (lf 125354795368476))) (node (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 105016045559979) (lf 51133398294557) (lf 925761)) (node (lf 1269787) (lf 680003) (lf 15772459235) (lf 3522881)) (node (lf 123708011454617) (lf 14027432133) (lf 16040943787) (lf 3473785)) (node (lf 3288719399) (lf 103367511405016791359471638) (lf 111830139851395718072385586) (lf 105565330604086))) (node (node (node (lf 1728663) (lf 131956697071716) (lf 1728663) (lf 1728663)) (lf 12685107357) (lf 14832803997) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 116561924391109) (lf 1062977070777794724) (lf 3375445)) (node (lf 15369347237) (lf 1958095) (lf 15906676941) (lf 15033171975)) (node (lf 62125695672337) (lf 6510288983) (lf 8523800631) (lf 117660227125306)))) (node (node (node (node (lf 40133315338245) (lf 15033172035) (lf 40133315338245) (lf 40133315338245)) (lf 31339772698647) (lf 119311441666201) (lf 17114816747)) (node (lf 10256777031044749778950) (lf 106115691372719) (lf 9371954918371161129118) (lf 3424537)) (node (lf 12819095703) (lf 119311039013063) (lf 7584161895) (lf 3375461)) (node (lf 127554490237064) (lf 6107619411) (lf 9372022478413690945710) (lf 139648178307096))) (node (node (node (lf 647185) (lf 14362001487) (lf 647185) (lf 647185)) (lf 3825655833) (lf 14832853203) (lf 140203773386943)) (node (lf 84628054252200188107210772) (lf 4362592289) (lf 1013431976714764448) (lf 3522861)) (node (lf 106113677910173) (lf 876623) (lf 1080992019110461640) (lf 3309935)) (node (lf 59926403915789) (lf 121510330785989) (lf 1007733) (lf 100067101294636))) (node (node (node (lf 11879456909) (lf 131955623329876) (lf 11879456909) (lf 11879456909)) (lf 1126003273486385306) (lf 123709890978005) (lf 3162371)) (node (lf 102815008792731) (lf 55530505183301) (lf 59930162274341) (lf 3375433)) (node (lf 8265006124671624773784) (lf 15906480325) (lf 62129722712109) (lf 3219847)) (node (lf 7449600047) (lf 119311441649815) (lf 2056419) (lf 116560447045686))) (node (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (lf 12953559197) (lf 69825498701915) (lf 3178761)) (node (lf 103914654638229) (lf 1630279) (lf 108203214782563847118798886) (lf 3490133)) (node (lf 56628540137507) (lf 101553901350691461298487312) (lf 1957999) (lf 17046683655)) (node (lf 12953460909) (lf 5973401625) (lf 17114783975) (lf 131953878499386)))) (node (node (node (node (lf 9740205138888510980100) (lf 17046683715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 93696104730989123407855638) (lf 123709622395033) (lf 16846119099)) (node (lf 14429659287) (lf 140200686117023) (lf 6510338081) (lf 3440925)) (node (lf 18144022470681) (lf 119310502125705) (lf 62129454227529) (lf 3506533)) (node (lf 32438613270563) (lf 14698602707) (lf 132507192107241) (lf 105563585773596))) (node (node (node (lf 1302673) (lf 15301640271) (lf 1302673) (lf 1302673)) (lf 34638576050203) (lf 16846151899) (lf 1148555359906676926)) (node (lf 119307280507017) (lf 96716463925156082222497824) (lf 1859683) (lf 3522871)) (node (lf 123708011454623) (lf 1925325) (lf 7449960547) (lf 3391859)) (node (lf 90673421238057828838834188) (lf 990910679573217476) (lf 974947) (lf 109962706092076))) (node (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (lf 33539064438813) (lf 14832853149) (lf 3252619)) (node (lf 1286173) (lf 55531042086981) (lf 107598678058756990325784612) (lf 3162443)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 132507057873125) (lf 10200743943)) (node (lf 12819226795) (lf 9076770979996205891734) (lf 958565) (lf 126456051843126))) (node (node (lf 1253525) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3326217)) (node (lf 1302559) (lf 117661570236615) (lf 131407143526567) (lf 3424599)) (node (lf 12282355879) (lf 132506252353741) (lf 110621361578709332567638062) (lf 102264782405656)) (node (lf 16174686353) (lf 5973385289) (lf 16577781943) (lf 12885549120))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x263a4d4c7a907fe1e8a36fc05f03ba012232cc6590dbe0ce21d3c5cf074e13624d3c5df0982136a4b9c21d02f205dc45d453f860614b417f415d8c5e18ac2b0856b12e5055e0ab803f02b914ee29d853f09b126961c983cc93470c34028830a93431824122499f8b1607cc2d946f38e9a1bca4cec5ef0516087a4aac23512a9266e1c883dc933301a410549978c0208b24cac2fd07c5264e2b983468dc31b8419c499184f625f24c7c60f0c790a9615182a50091263640485671019262e24485f90c792626145880e930f11bc1cc83c085270a4414949858c921ed24c1c26f0c552606150822c92ff183c315497d8106082a4bdc27b10f125e64ae82f492ef0de425e49758c2225ce309834692e30a7414f804892df05fc024496d83e606624b5c4cd09d11a763ac869c92d3159c27549678aa62596224862692c707e42b685b492c312d425e811302a5257e2fd82a9045925761ab83550c4d256e307862692b3161c31d495784f221e24aac27f057d254e17e85fd07bd2546328864f10d1253e03f80c2919b233427c469f8de61d3434f494d8ba209524a5c2c902220b124a4c4c10a26137a4a3c29b0bf618ea149c29300911c7638e873b0de925060bf8940928b076c4a1c1110091250614b82288d4319cc350489391261c6249fc1f1009124f63ac871892770fec49483b2927309cc10449378ada18a249ac39b078124ce314862f0c2222ca498c3eb125f0e4c1d8492d8bf20f721d9c45107f60eca495c085122d24a648f8604924f249c0fb81f91019249e3dd81fd0f9524960fb816d0325248e2b8862892430ec448fc8af0e91247613c8208923705b43e44919870a0cb248bc39d00e11c6e3a6871a922b09cc489c1710411244613988e8921f01fc064490d84e618ba485c089083a0322484c53302e2065a483c5f90c7124160fe85b2920707f42b385ac91c3183c24286270ac62382480c21f016e1ae635c875b0d2523fe01e83390d0a1d5c37048fd88de18aa47dc60f0c5123e623183c08e271c5438948f782e223d6042820c91e7096410448f180d20952477c09d045923b6139820a91d70224231841b11ad1afe33986be91d3021410548e78e9a1d2a472c39d0bb90ede45984cf09da0edc2ee48e391961d1a37fc74d0dfd23862b7834691bf0e6c2ee48dd87ee209a46dc39907b123663ac86948103020446bc39d078123560b888c980fe0832458c14d009122b639e85ce914700f400f86830eaa19da448c3a107c5223609f86f782a20122337c66f0ded222e0d481c88fcf05c41064769871612e2391c8c70e8d168e4458587105a160c2c588b1119217542f285f90bf618d43e885770ed2154c2b3882b0b4615b43df859f0e451da641186290c4e09cc44d88a30ff91c8e41188b50ffa1c8c0248769068e15ac44885b48ed308d42ef84c1104e0cf446a826b0fce09fc10188d7088e1da40868825115a223246bc823113618941c685b491ab208c315889b114522d613982c48e47177c2608235116a1d1c3a486750cd21c8c38c84f709b605cc0b281949193222c2c388230b06232431385670ad60d1c26988d387461772468c44700da0f8a464c8230b0623242b3856b068e10dc2c38583119f134c2ee48cd8e2e232e3ad87229193208c2c1889b105218a413986510ff91b2636488c78eb61ae2461c17111852316033822e918714c40ff819b00ba16d2460c09d045d22fe3a588bd8e9a1b3245dc005007a196c3ab86849173001432f865c916f1cec38e48b5904618141f286511052226c1c584b48d9f19cc36748b388b611ac1a348b18a1e222c2c3882d0a2620ac2b3862711660d5445848b39046222c2c185670c4e0d1c22d82ef116305c427748af8eb21bc2455c2ef09d1226e22c8467068d222e41186390ba617dc416888b0a1e144c415856709d2189c2d685ab069e07fc17784630719222e44d87fd1116228e3288828911f00fc02082aa902301cc10747698856208440887690c56111c12c826b019e22ac3f3488b8c7217ec3e8889b0ffa08d444787bf0bee20b42fc88270c7e09f42f285d51046208440887691146222c2a985670ac215ac4158347098210ac22c862b088e096406782510fce080c4558825115a18141f282f1077d22b63a387490cea19a435c8719043e136404982d30f0a02241e248ab840613041f586050e8e1d2433a86690d721b0438c821d048e136c26c81770c1605a416f86669117223c31f88230c52189c22c8467068e222c454c1df049e0692451c5df0bc220ac4128567113f118c313489b8c7217ec3e885f9104e18fc13e85e510460a7c14e829500921f9c100889b0406227c45185df1056229e2b388a584e618a2451c6050e8e19d435c821f01261e140a588a184e60b2244fc2370f0a2276139887891370f94440838b02a212ea44cc17109d5225e1c581ff0b65199e19c86e70ccb00143338664911f15b4447489587160122449c7590e912246411862706a20e3422c8346911f09e4314488d904e18141f2888107d612dc23188249117160c2a885d30c71222630b8619068d221e0a4813900912216295818303310eb61d685bb0765220e22f8471068d15f60bc857d09ed220644083ef080a209a440c85b07e620a243fc3ef08121e32175c2eb077d21f643d886d0a2e21ba43dc51d0a2621ca43cc07f0415) (q (ReplayFast.packedGroup 6 0x1f8c43181830ceb02ac11743a78bc61d1c3a486750cd21cf437887190cba0ec41d6816902ce17042e485cd072a27541d349dd8c1e26443da83ff05b20c141d2884d12ea0d2440f8777109617642e889dd101e09cc44e820b04121e5c0b282370cba019c3f18669045e250439281730306061c43a83010bd2130427c82f910c60b241ef888d0851277630789db847208d43cb87e3119221e44c886150c2617642e88207013a08b4038811501b927660b2820c8cbf17b43f1465d8e321bc42f189c909be01ec2e484c3098a00141d5865d089e197c371c6e30671275e327887693ab156433349c98bc61bc438c89c891b3236437849cf898213624e5c0a507bd147e16c851f09c10fe622883f89393137c2e483b087f30fe44dd49c585b224ba4ddc2d9075926b616983ac935717a443a49778bae17442f485ed10ea26ac3f149638bae14cc27548e18a4e13aa45ec5e907fe22c628d8604912f213444d8379112e1b94407813d0c9e21dc2b585351375229e0fe85b4912f226c0a786e5883e25da330c3390cc21b9234cc7150d3122262eb84cf1136189a37dc22f0456023413e80b7057e22f434b4569827a22c21dec0a5045d0ede31786290c22226a0aec15d0c520d544ba42c388b615a2160c75b0df5083e089805f009105be0b785df0f5e05c40b785e10f52177c3d787a705860bb44ba820f076e159c16087b2841f05bc2f087a90586118c1de87ad041e09cc48143b78f4e05bc2f087a90bbe1ebc17689750c4d0b0e0b785e10f52177c3d787a7058613b42e985d70bb60edc37bc08507890b0e0b785e10f52177c3d787a70ace0b0a160c64f058115a61cd83c4862b09cc47d42c38ac615bc3d983471166193c30982c1936a1e7a0b7c7a70582143c45387ad02de1e8c29187b30a361ec429087af099a0b0c1bf83150f6a19243cf81fd0ace16b42c0889b068e184c31343158b0e17dc44485030c72122417f42c3858205bc3d1851b0f6214843d784cd0a461ecc45387ad0a1e1e9c161879f0c921ed42c385f70b56140c2b482ff11120ba6244863885870b040b787a30a421ebc29187b30a1e273a0b7c2c1114e1eb40b784130a1e1e9c16189c9062e0c5418184d1138a271c3d9851d0f5e158c27442c38582229c3d6816f0a1e1e9c44d82c30f6a191432487b30f3e1bdc3d785670c4e175c30984e905d20d1a37bc3850f4e226c28785130f62258c0fe85b30b6a16242b583470dee223425c46f78f4e121c2548049004a26b2161c2c1114e1eb428787a70c1e0b0c3d7851d0a261ecc3d88385133e161c2fb88970c7618e408c80488587183c16088a70f5a1e9c313862b11c2159c3d985170c9e1ec43cf89cb0c7218f42c8829f058601241c384b882df0b0445387ad0a1e1e9c37b87b30a3a145c3d787b11396193c322879f0f6a183c0b7889b0c56238425b82c30c7905be30784cd0b1a158c282863b0aa213ac0c0829502de069237bc2c1114e1eb428787a7070a1bdc0fe879f0c921ed44e9889b096a12f424684850dbe0d1c2b585aa93a7160c4e346f78a1e16cc2da85450dee1ec428989d18ace1eba4e7c1fd0ace16d237bc7a70b12161c3da86490f3e226c25a84bd02261bda4e6c2c30c55272616088a70f5a143c4e483850f66147428b87af0f6213344e28503139717dc4e149c98582143c4e487b10a2e144c3d987af0abe16d42d581fd0b0626143cf49c98582143c26889c50a0617dc3da86450f66271e2b085aa938b16042c687b3138719143da49c187420f624dfc39b077d26ee0a685b5136f07cc02448a78c9a229c3d949ab85fa060c28448a7914e240e328879e914f229c3078902914f0b0445389038c8e1ed2453c9030b0e1ec428988a70f5d240e28789ab0c7617dc3d8851312061eba4d5c50f0f4e0a7414f8049135e16b42d9856707121ebc29087a285830b042f285e70bd217b43da87b10f3626ac3d686510c9a1e7c3d9829b12b3183c4ac49ab858217ac3d585e90f62179c3da85e5135612243d989b38b0e2256307863885831e9c30283e505821ed432486470c8a1e7c3d687b3136626ec3d189bf0ef2100c1fb87a90f56118c1cc8483077e225417389b6937f26ec3d1838513660f943d3814f097a118c44d87a90ac20fac3d5848b135e26f629a85b4937726cc1f287a707fe0fcc20587a90f561de423183990906053c1df8895097a0d3c4dbc611068d26ce1f289b30f52118c25b84b5029e0e143bc840b0f4526ce1f2840307fe1de44de87a2858318141f287a705821eac1f783f707e60fac3d687790f461ea44db89b308c626ea4dec385029e12ea4ddc4b7096a053c1c2879f1373193c3d949b78bb2222423082e7077d26ce30282c10f560fbc3d683eb0f5226cc3d9864f0f3e118c4dac2730c5526ce24287a7112926be10081f5009126b601a8064912b118c313856113510b061f287a70bf222543d683fb0c9a194420284090f521ecc3cf87a30ef20e6430789ad0926123c4d785610b0623ec31d82c1053a16c44d8c389009126be459834712ba0efa4d6c3990bf2027c1ee49a98ad60d1a44ac5f907ca1e9c24488950f66193c3cf860f0c7218f40f3829f0092054425d84b7070e118c4d4489587ca1e9c30786390c7a162c2c1889b096e12d40888894935719143da85e50bd617b43d5879b0912193c3cf898f8536) (ReplayFast.packedGroup 6 0x178445e49318bc224c24cec2031339242601389089293177c4a4417b802205ea0bec01102f915fe1b3857e85cb0b2c172448186ca120223fc36508fd0b8e16582e2803f003400f401d801a007217dc01305f50dde1b083768133003c04c4097801e025a36fc36f0dbd083e1b6820e871f0da41c7438d86d20e322c9c36f0b25125e1b684968b2b0dbc2ca449986da126224ac36d0929165e1b7859693bf07844ef4a19898213da50bc5fd05fa140a50ac39301260f32344c6890079046e033811a8cb7196c0024a138e9e22dc27046c58da21b12360c75b0d81251602f8944942302ac1164a0f891228361c28413096922b63ad88ac94170fac201878c815b1804056822c887310e421a863c83930d6c1ae81c89413009c0664a0786a20d6c2d84a058c3a15241294a038a421812500c2950c7d27fe1ff83fb10511cd6020803f055d0f862c6863a87b70f6c2ea83e08d131cd4344465f8bce197a4fec3fb08061e3a4fdc439087609524fcc5eb0bda1f624fbc5290b0e16ca1d4c5c90752137a4fac393075d27ce03980c693e305cc0ca496f845a08ac050896e93df027406149ed8b6616d41ad8545068d27ae04680c29357179c4d549e985320a5c02449e78bb218e249fc1fb127d15362fd863f0c7a0dbc2a6822b0306164a4f2c2a705520122320c2c10e8d18fe32085d10c7d278e1b783690b6527861c983ce939f13344e749df8a9e069a4eec1ff004a066232bc7550cae00124edc0270331275e04683ce8cf71d1433d49cf8bee161c28149c986160f2c16086d692ef17442b586268dcf07dc16240c180b2030401443398dce0ce24b1c8d9075d25861cc840f0781250e22d844692670dd4187491f845e08b40f18942916708a40c4820c913705940c9489787260fa416c83b10e3a13623a6c4c70992199a364c23304fe080c15f86c90d2d1cf62e283ae8e33023c45d46f782e608ba372c2d9139d1a5e04985f5043d19a617c84f88c471d3434b43498c1e213430881a910b222cc4ba85d90bae0d2437288708693183c42686110352216445985d906920ede04283c08693183c0d488590dee21ac42689750e7a21dc2b583b70bbe188c3cb8273101e08e41bf8611116617641f28419081a20c443182ff069217ac30287490cd21c6404283c505a608342ef85d70ba205944a488750a5614240c385b48e7b183c0d488590e7a23a234dc753017a19ce339869a8e7b183c139873c8d0b1a1401e46f78c1e213430881a910b222cc2ec86f70c1e06a442c884d12ea0d5c49982730e951bee307884d0c2206a442c88b312ea17642eb86e58ade0bb449983c5040e13b2335c4c109e9188e307884d0c2206a442c88b312ea176404483c506ae24cc139880f0c1e06a442c85d9109a184445980890782106c0e345af84f60df6045820a8693183c0d48859109a25d4290834905da21c21a4c60f109a25d42eb850f0a46148443b88710ad613a20d4c60f109a25d41a4883106fa21c430a86130c2206a41fd840307d621ac3cb8863113621e413d86e5027a037446488790bb2081c04f807086fb15bc0b88962835306a4307837d13b6203a0d4c60f06fa203c1a48831109a25d430a87f90c2217442d7850f0a26147443a88770ad60dec0d487cd04b6188c48f886b11360edc2da827b03d207fc3da89c9057e1b343358697112e1e5c4b08077082602dc43180930fc6060c37d491f8c1e0df43a5c651101d188e2e8874a8b5f183c1be880f109a25d448f88770ad6188c2d7474b84fa09fc4eb46238bc2183c1a488310a6a25dc302874b0cd61b341be880f0c2a1fe40d487cd04b621344ba837b0ad618442e8827b0c461ed42d585b503ba07a42cb865110d6272415f895504fa275e3f189d5830608aa4bbc5eb12ee218a4e4c11d02521b943cb45af876e071e328886a8353183c1a488310a6a21344ba837b0ad61854308827902da07e40e385af03c206a248fc60f06fa1cf6327880e86fb183c1a4883104e621e44898797041221c40b2816d0bc61f341be87e3080608dc2f6873d0a1e14d4296860510ee275443a473d8c1e1854139820906fa244c438816502da1f3443c879708061f8c11b85ed123e178c42686110bae17444e481fd03e221dc2ca851d0ab61414302873d10e92726307861504e608241be891310e226440b2820b00e60d2441888790f2e100c3f18237123e21344ba86f10bae17440cc82c9116a0054012811d02220abc05e815503ce1a541db85050b6619a42a9887510fa272248fc18704e60b2445a811103c60aba1bec2730c1e082c1048067069220c442689750c2217444a0822f045a060c0c581870532165c024837d123d27563a4855b0cd2272638c89a6923f0b242d9815110ee1934435473d9126269a378c35306a218ba32ec5eb0726181448f83ae8c0f019c10543498c1e21344ba834910e215bc3038273101e175c0b884eb0a62275a303c60f109a25d41a488710ade175c317835502e213b21a4c52106910e9e2f189c90cd21d2430285bf0b82137c38e83b086930ffc16c85e30c1e21344ba8349103e1ddc425861113ba0e9c0b286070e9219a438c865d09c21ed42a9888304f618ba303c3ff0ba21bc21d3c9dd07fe0b642f1860f109a25d41a4881f0eee212c30385d11322083448e87b500e61f341d386f18c0a22f42f685eb10ea))) (q (ReplayFast.packedGroup 6 0x2c4e26988de9623178c3724b0f8c7618e408c8494961b0b642f184c10dca1c5c51288cb0b3a13d253dca7b07852c2e0bf82a704552c2603989d8960f29fc1e74b058a961772581c0a712bd2c06181832a95ff020c3d74afd8c2a09ac12a496982e225a257dc4490c552be61958af786ae0bd257ac2e111452bce0ef81a695e30e242da4aef853a162c31d45118982144426d4aed86de0db431c4aeb8a8a165a574c4c10a2213da573c02703352b96012819a91f3103447c4ae3890a186431e405b832a016c0cb431f863e0bfa3d3c7a7068d142e2fe852d05fa142a570c045008e0aba526c6190bf229324f3c36b06da0dbc2fc89e707c52b5e12f824694bb0ec42e484d88b97170c2e58ad70c09130e2618a5c95bf02744854add8aa62b5a56dc583128d25663078acb0bee25644d7829d13612b6632b86d305c52b5e44984da95ab033408780c895a717dc4ac496b8a4a25aa568c4710ad618b209bc147026d2b3e0fe8194959b1604268850491071fac4414137826e01224d8c9f7159626c2559c29b0bf60b1c1628ab30dbd2a5e21a8439152e18e24e7c525139d2b2e2c385f70c72046431d4ac98a6a16ca563c9a7158b224c3024ac3804a0caa560c74711792afe384847e957b09c44be4abb8b9a0f3a55cc0790cb5289626c8a2506152ade45783aa93930b644e44ab58d4e1bd2559c10f04592ac60c18302912302ac4484aaf85a6136248ec06707bd05b60b6891c955b060c1174aab8196019c06646078c0e08ba554c39307952a9e18584f511961b5a552c399077d2a8e00a830e9543172427a4a9f89a2177254ec45b07812a6e46584f483bb16d42d581dd0b2d2a66309845b0c551ad635a87b8952f0a742c94a95828e2a4e0fd82c895230e4c1d783cb151f22bc37e4a8d8cde1af2545c4d915131c741d54a8782261262542c8d9016d286e1e68a1b016d2a0e09580b682bb159c314815d0bae13a2540c35509dd29fe36d872894fb15143134a7b87820d54178495d92ba0bc253cc6510fe129de1a48a4094eb14c44b44a678d2e299c37049b783fe26da4e0c489138129ce16c85e3098210042f882f9112e24bc37786f511961a9427a859b0615099e0b6826704111ba637483550e8929c61cb86669177024445d4a6f81260fdc11186bd118e1b6c3a383cd0b761812536c2710f39163e2c7863a94d709c41054a6989b217241d54a678db61af2532c97d0f3124be1f6892e93eb0fb44fa428985120a1c3364a6390d620c44318385082612f2530c4c309b1291e101808f148d297e2c186170c71297637184c51171296e3b087a111fd293e2448a4e94b31dd440e88fe94af102c4124a5581061eb2529c2cf05960eaa006c00d146223fa528c83f10321dc447f4a4f882612da526c39f0bb9292e2fd863c932b17f44ca4a498af213d2517c2c9145e0b1a523c289043d29162fd829b0459290e41a83469483159c31349a9947626a251fc87f0ad6203251ec56d0ae628e251dc5670ade28e64248346935321bc42089a88ae315b42b84a378bd6269251ac7cb0ace1f224e8c9d10f65250e4a187ba92eb023411647038f1225d232cc27304f61e7a2b8c57110dd0b9619c86590cca1b4c102870305c90d2e1d7834b076128ce32d86ac94630b3c16583b0885b0e5421683ae945f0a644d74a2d8a1e16d22aac5550986136a225c39508960eba515c27b0c5502e643380b910bd28a622783ae81730e4c1fe400d801e003405c4a27861a137c512c93d0db1288e39084de944315142c94a1f826604a43d64a1d8faa0d1a50dc2c10d250ff61fe807708a20eba50ac06f0bb91656281850903ca1652345c4c109f111ee2b6862e88ef11dc23d88fe8993067c264868a93271f044d487ca928718ac309862f0ae6159443fc801068d1ad63f5887e8a3f156c28f41a3800a1ad40d148dd82ca082243fc62b0c5e184430989928eb7067445d47598d7a1b6c1e747578eae1e6412d879c8eaf097413087b88bdf17bc10e47558bee163428147458bb20f023a1c81710761dbc45d47418b1a13442a8473f90fe216c1fb878e8e771cec46e87848e770fcc205878c8e5f1cbc3c7840b10511cbe20484050f091cb61ed83dd0bfa0c02393c4cf0bb91c561ad835707891c3630f80db04a91c1e26188ac8e07131445646e98bb20f0a283c5070ba6142a32ec5e10cb91b862fa8a148d8f184c4a1453f86d614fa181c36b06050bfe1b582fe86030dac18042fb86c60b3417d46b38d8e1aca33fc6c70cfd00f6386803c800b1c34002467d8e1a19f2357c7450d5d1b763ab86e08cb71d5c32d46718eaa19c2368c7550e5d002e368800a8d6f1b4435b468d8eb21a32341c7590d05198e38a86628db71c5438146a98e2a1b72343c73b0d0d1a9e39d87268d4b1cec36d44338eb610ca345c75b0d15173e3a085ce8d471d0c2e7468d8e7e173a2a1c72d0a8510ce3838432869b1ba41a641638d52058a345c6a302c51a1e35381628d071a940b140558d1a015201ec68b007919c6341803c8cdb1a1c01e400b8ce2002a331c66d00150016331800492e717c44b949ed93c627b238cc00f0e3124ee2f0893a8e9b0b443a648978bc6225a32ec3eb0cb9228e00688a2942b0fb450a43a98b760ea228fc5e30a3d0ece2f083b28afb17cc2be49dd8a6a27724a1c39b1285269e28989a6917b) (q (ReplayFast.packedGroup 6 0x1e342f887928047008c0244a0193ba012229fc40314ad1436286853f0a0927a629585870a0d279e307893e89db158c27649e58bd217ac42f49e38c2e1c9a4eac46b068d27364e6886f0a4220ba4e6c5230a3a20aa4ddc55309b1190e30b85830c8526de0bf8048928f185c4a349b1882612ea4d7c467135d0bb61768346935f15bc4ad49478b1a251a4b8c58705d125be1c2895d8b0e14a42d54959901a158451f49458b16012249fcab3128d23f61a488fc923f214423487a8919b10d431c48b590ce17cc3ed488d8b0e1412444c46b10fd0116022893e8d7f011435f4887808a2c42426c045164121160228a94908301144d84137808a04da41ec04512b10576022815c907301144db4835808a28ba1a3c045068d200602289e88fd701144a247d5808a2792152c04505491e2602289708bcb01144b7457b808a247a2b4c045135d140e022888888df01142b4436f808a2232149c04505250126022804886db0114443436984de2cea19dc95d077d0b9617b830c82d711bc22d846b0f4d01162f2804502d6145c28e88451082140c2fb88b482d705ac41a85e1067601141b4878908061814322864f046e213440082e50fa90da6022864f06d105ae0b580450c9a20f21b4c89d100105ae022836906da118c25c86450c9e21341a48801139a05aa19dc0450676193c400436b8bfe27521a0c2d306550cee3a388c706da0dbc19d827d06d621343078a0105362bb43f587d50bf2080c41c8341068708dc34b4341913a1e2219dc34104e6174431480450b320d0c19d891302da15d21b5c64500890d06022836b068222d21b5c57b0faa1d1c463804506d60db41b78203119a22743c482370d2e087c41c808d07c6176432188b58c8a21322bdc045116a21344ea88450af61d1c465822b02e62ba448a88408a070dac1b784cd0a4e140a355c39d14f505ae1b6836f0c7d001600286ab02d5186e17c83ca86830d0c1a0833b14920db41b7861b052a190a466c36d06de09f414588cc916b0db41b7860f0bf6190a424c17114e9069e04e80c8808b212402289bb1169011e30a89c0808b0ac432481a7008e01141b6836f109a0d2431f82ab138309ac31449bb8bf62d024ccc26b0415233631f884c89cf0f141e084e706460bc2424c1a710920da41b7880103fa16c22f7c2030bdd208e0458a6a8bcb0dac1b6836f0bca179c2f485ed0bd6213442287d5107218fc57089e70bae089c286462187fe0b6450986048c0f02341f145c38bf22702172c36d06de0b921d8c4c105f2233455a42e5853618fa0c2c4f10309069e172884906d20dbc0d3880103fa16cc0c58938834f212417281a706820d0c4d48607056205cc1b5836d0a1e14ac29a818b108a208c2e189bb0bd21f541068073010a224441a83b11071181e4f18607168222d2303c1870562011c022836d06de08241358b3f13310b9642481a706820d0c4d485c305ca181c4dd87d48c0f18841728801167e181a5a0c60f15d92cfe2fd88b48c430b94400862113761f5445a8ae18bf62bb24ddc801008e01141b6836f04222666155863f116b192442646c982521b22172c2e5108a154c1b4836f120a07f4287853504e626642e8860f116a082c4628ae09333208c260862b0892177c104820b02ca01cc26d871f10f223a43378789106a102c4dd45c384d618544cc8256834f0d0402383431476069a172c52b05c9088e32288748437088c2e1821a967b224c4a44b3b8c2a23f259cc62906b618aa2f7c28b0bdd2cde22d846b14392cd623481a90c552cce1c883ae966316cc1a985ac8abf157c2c185b0965f0b641ff8a5c965b15843174b2b8b0618fa39bc03d0e6d2c4616482c7040225c2586c1fd05910a462af84ea84ab0a4412a46918ac218a204cc6890d22026235cc6b9043d13a62ed84e896170d2422d862695e70084061494d8ba2253254bc619152d29be11b8a6e91f30e6447c461b8c36185c30c8a4885cb0dac1b7850685970b2c1724ad98a322c32550c5f115e529762f18a5c952f0d1454b4a6f8bea29ba45dc00f117511de1b284768b9717c455045bd8b7a172a539c2cb15b129c61678a7094b714645394a59908e296230fc7a514b5132610284c881b7187c06d4ab58a2a2c4251ec5fb16150ba62fc82e8939718044e54a3787d628da4c9ca3b132519d6300867491231804448496b8ace25aa51dc565147928d62b18a3a8ae315c451a47418c2e1d023aac4d10ea91f063e0834694931fac1a346d58ba2174c0ef81e70aa10bee1ca86650daa0ce417d8a488d7f09cc0ae46a38d2e1afc35146e585b21744314862b0aa6112454486e4876313042f1839305f20fa416c84f9156a0ec2579c3e905f20e4c2f184c10a2a0b6426f87170e3e0b04354866f079e0c341d8808d002a01cc0644a838ab215fa1f8c09307e22a0a386c84d068d036e06d83450e1a2bcc12b494d929a0a4612b8291034d2ca628c82f915430b044658aa1079d2c9e2e984ea964b0a3c1154aaf8aa62aba18ec3e3063a0f7254acb21152a27a2591c5630c511b9e13a86e696430b1416381f1026d2c7e03b83f88d1714543454b1d873a0f1258cc05b16312c6e2a58669874217721bac515098219a2188c37506212c660148196962f08bc08b822a8af3080c26085f302ee067c0b384f90d061c922a1c5790342150a58ac6db0e3d) (ReplayFast.packedGroup 6 0x6a413e8b2b0fee09ac1298b390c5215245bd4b2b812609fc3248b2107da0e4c13e8bab12c61c1452484751655258e135896b12fe01dc5c3844912c52e8e1e385f7060617541d280b10f361f8403b8bab174611645ca8485088e189c31f85a10b3e162c25c84b5021a1094024802515f12e8e3f08ba30c7e28742b0895b0892129432e850f13a52eae23389768a9f192459081a904fa18f431d8ae308ea153c382864f17451c161f6827f01261b843ce87050ce62e1a5d1c7e10b062eac50e454f95fa11042a7492384f2248a2a7c26b04a62ce42a78346964309ec59a49758bf609f44ba410b821609fc13e8ba30fb22c843278860964319242fd81a9056218ec2c18b2115c60d1c5d5c56b08ce256a568c27b15a12e8e5d1810a97530e541d74ba384fa09fc4458ba2974f262c2fc8b39087211ca5bdca35147615d2568cad112fe18ec21c8b7a974719240d4898b13f719443ed410b8c9e09f4085895104fa2e8c30787ef04d625fc59c862913f62d9a5d1c27d0216183c53c827d17452e961358b38974717e4135863d0c762ce42478b7b8b060d1a085c60f131621843f7826b167218a45bd897e8203042c0804a8f970a2a3c5b544cb91fe132c45d41018202041c50d4b9f906e2e7a5d0c3930126286a4a2c63d0c7612344a24b9f902a1db447f4b9d8f6a1eb43d987b112e21eaa5c6c205033e268257ac04f03662bd24b5c6150c5218ac59c896b17192e6e2b38628973318443098346972f15843d34b618c3a2d82023c567008d2e56309845914812e4e3088346972311644f6482b905618ba5c7c08d15592e362b08b7683672ad40d98b4e95372a6c3a34719843a087c0bc81770e312e2e1ce83b696eb0efc17383468bb7176c1db46eb87321baa462c8c513b10ee61358999077218aa5b0c54904ad11ee13c847a8dd710341db46718ce21bac1bb4b558b760f3a55dc093118e0b0455d86968d5702143554291899e0a42415c56b0e051ce628d85131055004e009801109f11ace35987389233009c20f8918801f040c0074aad8bfe2ab235cc67b003d08ce11986b9170d2d1e209830085f70e4c17d46e58a2a1b92544c18b168d002e03a800a8c43145454445578a4218821d8c5f10761150e2ab85428bcb17ec2f242fb8b820bea4b9cb5512e51b962f186e48d4717d43514b4783062dd2005c2dd00152a262f18a888c43177c31044c38be22d1a168c2d109850ec628a83b0965317c459445438c16150a1b4c5df16c109be1b4826e8d93097436441318bc204c25b5c5f116d52d160128b4486eb17c41ba4af382962bca508c60114212d9624d8b6495d317e457449818bf626021f0c5f707c10d661ac82f09713020c4cc4b87825201dc05b4a858cea1f121dec601077909b62b6826c938b10040948077150a27125a9c54709a5275e5a9820c8def154c55a41258726271437782f90582275c37b4099824a02625c2c3e913892e0e2b787c096f309643ab8b7f170218ac5bc86289703184430987a696ff119c2b9862e96fb09ac314862b16722dee2b08459068d2de62b28b7788b21e9a4b5c46912d52dd60bf8187144716cc2da85610b2d002e01681690032002c51140d58a6a20e4572817f0329029e05380d500e12b9629a883915ca01225adc17116b52dce233862696e3059446446f791961bdc3454b6f88aa0b7c1d54b6d8ba6154248cc53512312dae1c983e90c352d6e2b3850314e91a161a084d882630e4c1f583ae813304c4342400f801e0262508c3a101560f72445c601142107860b687c6839307241ae8a0703c2222a39ec30111211ad631586150d6916de2db873c930715ac31746ed8c2a09ac57e86290c562ce421d8a05068d074e0e984f68cff19fc376447188e2117c43f496b8c2a260a137c61504de2d6a1aaca4106aa25aa5b4c62b16722da234ec69d0056039a599c5dd08922cca5b4c9fb08e52d9e2b0834696cb10244fe878a96c7158438644ed899e13b254ec39b15392d86290853a96bf027c485472d8a561cb24b4c2f115491cb626689688cd7144c33545cf8cde173a172c1970a12005417244e180fe0e8404f80c9004e1cb226ec4dd0b7213825aec94910152d6e3158b390c52117c5acc5611485275622d89d496af01fc4cc4b55801e004410d4b5382ca137a5a8c7c905b21efa59ec8bd05b22cf25a7c2d912912d360d38b4b804e2d2604486ab841a05c435549c58bc627120d3c07f034d2d1e4d283d105f220925a2c53507120cb2444c45b11112ace1358208818f180405280c9018e01642bd49b7936e071c40749b78c8e192440346ad8cb61ab40bd4141804205040614135826a2aca114c9b704512a2626082d91512137a136c61504d92d0e007801307a10d561aa8b42876b116c23583b516760d1a5a1c2ef12d52d0630a8628817f060c2ff822f162e02fc54a4b3f830617fc4604b3b8c222a7a4c3c08b130d007618689a300392c46588863c96432014328885a93ef060c114495f871227da050c0a112bd0f8630b83e09623124c0244aed829604ec024405780ae03f2574c619091e18e2051c0c7019a028c570c02100912ace0a0804884db09b43144a9590722212535c5ab14af018c2d649cf939e159c4b582ff06262572176c61905d928fe02487d5015917963ea85e48e4f1c9c1764a2f84fa15dc23a863e9427)))) (q (q (ReplayFast.packedGroup 6 0x100c2fd812901ae0e9405889e5060613a41c585c3068e11645ca848512b612d43b486390b3e109402c8490863317d42fd848914be0c641a344e98bf61f544a241cd875e17342db812901ae1d1c0e68752892325e4195431988b20c620e6c6c1001e0734122431d87c60c74180431992e21224507873c83bf07ac15f41c78c9e001403b80d70c92100c18c89f90352071c3f08861012608cc5c382030d2a1fdc457826b15f604c20e3c64913f206a415885f509d2071c3ec84910fbe2b4c2fb8587159618e4155848503be086c50e44918fa619240d485f50bc2100c00280770252035c2488a1d08b22e544ad87dd0ada144c3db84f38c0a1d4c3a486cf0ce622bc49e82bf170e02f449781eb01222bd2248c5e10ac2170c313838508921f4428d865c838f27e432481a90bea0ac40e38ad30bee161c56588950556077c248821b8ac21d020e3c5e10806001406b81c704061fd43f78093170e1a4c34c88c701321d4410d84f30c09071e32481a90bea1784201800500ee04a406b8233011e024c41b881510be071c41383850b860d1c22c8b9512b621742a9856d0a261f1430287470ea61d2446386cf0ce622bc49e821d057e02f452e81cf15e9170e2c1856113a616c428781e90c0a22fc15f44e98c9206a45be4491890a0d1a1eec53513a50c660028649056217e424481a9131622540f382410fc21a1c3fb80790556080c08b83190b1a0f74233845914710f76248895a86330ac432481a904821f842f68847103a262c24485f9112a079c2f0840300ee04a406b88730b260f740e38545105e189c20984490b8612ec49683af06320c4c45784e90e9221f43024687931612242fc88950dee1a1c5d283468def15144e04241931612242fc889503ce297c4b885f50dee01e41558241022e0c041f1839f068d1bde2fa85f90912297c4c583470d0f11641cf844704a218aa2fac56b16e5071e2f68403117a1d1c3a988c70ce6071a1eec3910bea2d1c1ee41c7838e02f22fac0d7072217341f1808d046515062098a10800b08e400244918bf2262c244849102222254281c1e7055512462fc898b0912293c44788950972168424844cb873e123c468449186a60e3a002c005132219443d6447f868e158443442e98ac60d1a0c6ca351352158443740998bea2aea03cc111055500163248b21000a26e43248b2102de1d2449e81a9074a01e403980990f4617ec174838516b614d410687af13a605944bc847f12de16d4181818d065511fe2a9856b134e1e9c3d881b3890a26ca04cc5fb0c922c840b78749127a100c0d48099072617ac0b78749115e17845ad820d0f5e059416c855712ce0eaa04cc599093606a43d58b9d0912297c26587af156a154c0d9862680f316642fd893d115e17842018649164206a403c834101321e8a174c489141e297c0d9c46716ed02661c285fb0a6a274c04c87ab026224c422482d312b615ac3d38ae305521f5441c895f004a2c0204cc535070a267c51f8a0f03fe2e4203cc9d10f5e189c2818b32800b192459089b90c922c843cd85ed02de1d2449e88af0ea61b3c3a388cb08061e943b087a1093606a406b859908fe1eac5ce85f909120ba452f857709961ebc2608513092213d427b807905ee05e40bb85c31572104c04c87a3057e2d3c0d98004899726bc5ca87a689231e6c2f683410982144c3d184f508260bdc2e1447f8c922c840b78747118e178420180d70726024c1a1896304061e721a0c52105b22cbc4b383ac85671d3427b85410d0d0a06248863c84830e1424489b0847b1c2c23f41c78036006438c40e98dee217206cc2a10455035e15980d901ae192411c81a904fa071c09480770eca09ac13c87f90f9a09fc32787e310ee03a4224845110d629dc31388710aa604062f585e107da0f1c1b588750606144c2608605112e1d4c3a488310ce622bc1c28535017a24bc00a834081d30a0411c80d907260fb42f58077020204a42f0864901ae207c425877713ea1bbc37c86730d422e1c05e80e901de0904069823d000e013401784cb11591d9632480d7035218a43158b390ca2193c43588770e0b11645b141c781ae19243da864901ae09ec59a81c681d304a403b80e8801f01dc339800f0179036606b864904fa036444588628d3b154c2f0856710e2283441885211252094a2b9c3850969094e2f085210c0a224c597400f80ee04a433986a1170e03a4077804d001d036632480d70fc609fc3fc81a904fa0e9434e8afd04d6094c06c8b390ae618a234ec64901ae1f8c13f87f9035209f4135862b167218a422c8573940a1c322a7c4670ae6256a15ac56b0f4d035e15a80d6856f1fc413f87da82172e9c31540d78566042c06b854f056d0a0e31d862b08720a0a15bc27d0c9217ec2f581a907da0e4c31e847512ea269415b82c114361d1c03b816e85072ce414186288a9f035c13e86490bf606a413d8b3515a22542141c545068d035e32481a9078e09f414189fb04fe153c32780d68a9f19240d483a514f2094e1358b6881af09ec515862908be28ec06b87f70ac2220a06bca2b08be09ec57e825301ae12544ef863e8507193c2a785d50c922c8424d85e103520fb413e8ba304fe0a0c1428093165610ac22c8485088e18ac067826b04f21c143ce87e90eca1ee423f812900ee2e1c38586950d3a1a22595c27f0c92) (q (ReplayFast.packedGroup 6 0x278c1a340f581160df407a846d08ba11942fd80a7068e245c30b80ab0bba06242a5863886472d74404415b8c2e2a7a09ac08b104617ec1058a3d01e203ec09a836d073a0f041e28917014e02ac0ad842700be016419182e70332089c0c181890a9a153c32183468a9f18642234189892a10fc1a288ce81fb17ec07e806d045a08bc3ea8187031201920cdc1710a62066a2a0c14d15da26da27ec5eb05f2146c27c41b187e617a42ef81b106e913ce1b5818306ba1f5433a89dd05fd13a61b387370afd0b3616682cf079d124e101827f06850f8e1cd834686bb060c4f44351841a0d060c586748467059c45c40d78c1e2902002c0050466035c3ab86490352096449b89510eae09645bf8b790c5618a412e84590aca2922119c23301ae19240d4800504b20d0449b89508683001432887ad04c21f1a119c0d70c9206a400282590c5618a422c864f04b20404130896b0f65086e5b38628820718143918342820328ec4c985610f95035e002825912f9001611c8649000a06a42f0840301ae0ac405886510c9e21ac43b8b5b164221c43da812900ee040c1198305070a14d41a0810103d20afc366862311ce2e1c0468aad10ea26ac10d410184d621ac5ad8871164216d42d985530c4a040451185ff06d6060c58b82ac82031ed403b886b0162010402181e702a6040453143418bea18a4382862a846706a4418852105b207ac1d389ab02ca060c2958b1882070014324865110d62c843da80770252193c43b8b5b10e206a42fa85e108061f8c32f81eb10620e1429a81030b5618a431385b504d611640f487f90e1a25542c086cd10ea239c10dc5130c09040e324865f0fc619444358b210f6a01dc3278877035217d420185610e1a1164315826b0ff2040c43184830d3907ae2f085210c0a1d24457893d0681077e21f8498839b10f424c41b191c61812081c0d70406024c119400584720012073c3891379003e106822f03160caa002c64f000a003c201895102061b343118b87011a06c455680e68363003c201800502061b343118b870ca2239c4a88649035217841f187db0b0e2b2c2f680930c0a216c2878ae9107216b4598847e82070014007840312a219240d480770252037c06b83a5057e07a432888171076040c2fd80e715a6161c15387d50c722104025847509d220a41aa895b10ca15b42b5847f05b214843e38ae9074e07ac42d816902ce0e4c2f588bb1435040e06b80050252194415f81e9001e100c4a88649035201dc06f83a503be1f6c56985f70b0e17b431c847509d2256c2b5847f15d22e8442d40e7800a178403b864901ce1b2c3668651115e239c43385e90c0a143c289886502e20d72073c0050bc201dc09480d7057e194441d88670bd207342a9856d0ace1f1c43281eb0a2618143a987490ce61a84457893d170e02f44d38a5d03622bd408180e6839b17a441d81e90bf6084432480050352178415880df0162055c03b81290c4e112410d82a10faa1fc41a88749115e04c40e643518bd2178445e86051052143c578421b889217841d2821b0872216c239865d06a228b21f1c005001e178420180770c92077c36586cd115e239c32888b510ce1814287851310ca05c4434835d94ee159c27784491359077e3248005001e06a420180770252035c15f81e90ca2254445a88670fb6124c314862707c611241ae83a501be13a445a86490352100c03b82b1016217e431c858b09e6077c08b826b055513ce22485e1074a0e441cf83af08e622bc1a887490b6a143c30244e98c6e10d45038472892720ec2f080770252154c2b685670f8e21940f585130c0a1d4c3a48673115e24f45c380bd14ba023c57a43e38c9206a42f082b101be02c40ab807702520e94313844904360d7642d8093026223645c3421b8bf218ec31e84390b16124c239804906a20d742da80650a1e005434d860483bf24b41f1831d08520c5c2da41c7907216c2007c64f038e17ec00280770c92100c2f081a90436003c43085eb03be13a4279844908b2197451c850f0b1a1d5431c82f708ea2a42279c21b038e17ec0ef84e9001e21841c98649035200142018077025218ac4ad84f30c72151413c8a390bf615d426688d289e717ac23a8b8f143513a60e3821b03be003c43085eb072619240d484030bf6001403b8129135e119c437895b06a6060c556808d1436271423a882f0c7a12e429687d506331fac02c819883bf003c43086490352001403b831903be189c22484590cba28e4287887d099e22620efc649035217ec0ef863d0c720a9c51041df8bd60e4c32481a90bc2100c2fd80770252035c23a8485143628e451d818d012214e42a287cb10f618ec32e86050faa113c22a87530096296436781de863321cc2f588470bc2100c00280770252035c4d7854f10de21f427987ca801f19240d485fb000a01dc2448639001e163418c8a39112213f452643198c9206a44c587d50912100c4d78467070221bc25a84b908261fac02c882f139a0b641d381831135003e32481a913160a9c2fd84890c720f1c2018211000a21cc2c985450c52189c224800f117a1504417400f908e04a406b87530d9e003c15f81eb04f21f2a10dc6490352071c2fd85f506322b4c2c382a7054218e424283470ac2086c3148627094a16c4248c1c303490c6600281c70c9206a418c85f50bc2) (ReplayFast.packedGroup 6 0x1c5241ec3f31161187612f861c905b178420186049047192447e40fd84d603f240dc53507122b0a2dbc52b0bfe060c28441b38b160a7431f40b9836602e2278c4f10b6d088e27882228c87190c05c415b82b602e2279c4f301710c9619280b8864713c41914189831202e240ac4f114410c76278831c86bb0d7405c480b89e2288a3facb3f01711fbe2788b528fd32ab405c435586aa02e2172c2e501711cb639680b8817f02fc05c43b5876a02e23efcb3b01711ec627889e486d70dac05c47a589e2284a3d0ca9501711e4e4fb80b88ee7251c05c476992ba02e23b2c96f01711d864e780b88a1b143405c475b932a02e2285c50b0171077627881dc8e9b13c454b4741942e02e22cac59501711cde56680b88e3b2b4c05c46eb959602e2374c83d01711b2e4a980b88303060405c45018a0202e217ec2fd017116262c480b88b23164405c458d8b1a02e22c0c5810171060e0c180b88bef17dc05c45fd8bfa02e2295c52b0171149e29380b88a5b14b405c45ff8bfe02e2294c5290171164e27885928a0f141c05c45058a0a02e2284c50901711a8e278887c8b0f161c05c44ff89fe02e2269c4f109a5134626880b8899b133405c430389e20c0a2cbc4f10b2d14de2788536860313c4180469d910a02e2292c5250171180e27886028d2b080c3514693880608dc2738ac0836717dc0d945f58bf2132a149c26502960b1c0fd82928b6f079c2cb45738bf6263a28fc45b020109062fc87891621088e1c480410a6a16cc57580e6823f0e6420883c0817302e4405822310aa00143c98b57023d088e08f826b01fa047c30a826b08b611ac1a386290172202c2b086ca823f02e4405811f0ca2219a0fac4cf1091047e05c880b0d96047c2a980b9101607d40028855113e19241a441f5823e154c0fa886d0d2a088c53b8b9510ea1bec13c84670d3a0d1a0fac7930ae6215405c880b03ea192443a81a90482217c1f5851e8ae7227c20d80890dd22e6228fc1f50fbe02e440582350bda192443a81a912b609042fa86eb0726217a08fc0b9101607d43ef87f5046a17b413f82031086206c3b9851f10ce16dc42a80050bc21e4c08f886d0c9221d40d48b210f621a4c43982410bea0c0c42f83eb07261bac4ad8561068e10ac242871d0c0a1d1c3a488c7115e24f410e8573105a07ac2ab82d900f6057c1d58a6108aa199a2b9c41f0ae51c76290891910591bae2f0844908b20d1c37586050a1e14844e9838510591bae3a488af07560b64416838507b91a4e05c864f1015047e28f88670172202c34a88750df626bc3498459023e0d1c13c86250d961a7626785830aa222a40d2863f03b212942af469381721a4c405469581721a522dbc0b91016118c2db886d0d2719243278a7710e516de05c880b03ea1f7c231827f04061a4c04487930b6e1d1c46383430dd6217a2dbc5df03ea1f7c05c880b046a17b42db46938bbe02e440581f50fbe08d42f6827f040623e442f88eb0f261a5c46387470b6f0b9c2db882c8a3f02e4349446f8082010c0aa411f88ce11645cc8b23068d023e047811f016d02e613980b88447159c314862f08ce2e6205cc0b90d3903ce079851e8173088c05c846f136902e611180b908df191c1a440b9844618a405c85610e3902e659c846f0446177c26a834708be116c0fa87df0f6208dc42a80b909a62934323887486df26640348b6104a9088e43382230c2a266407e837d167201a422c8b61068d088e43387370e820dbc14e874d136a18bc3098611068e15ac11147418e6e0b240ed87410eab0a7c022474190ce07d415781190e821d362338459068e184431485610447088c4394741936a12e4309873d8c221bc41a34737858e0b14022813f10ce07f438ec64d10e502e624d885f017223641ac470b8bbe0b9a34ec91310d911be43c879283eb11bc13989e710ea191c322886710e607d441a829706dd0a6616482c7053201120fac2c5058e07d41b7469b92f20ca2237c80b0d3a215400287930d361a4c4338a3d0bca11bc010870580fe27ba37bc09d13011a7647b869b0bf61a4c433880b08c6183c31386f70d3a151c472469d8d3a0d1a37bc56b0d97193c439469d8c1e17ec589469b90ea1a56324880a8d2719444054687813a05042f244e7846e17a428d82f909cd056e2fb815a8c87133447046238742027c1ef414b85920b140a582928c3b182412389a101a21d6a083c14b0591025e110821d020e025a2e1c617160a18ea2c7c6170b1d16de20c8463171515360208ae48a5f2a741a343d387a60bfa0aec52f02b911c63cf856108e1139e04982c10132172c51783d089cb23641f8426984d21e7a236c3890b65117630e85dc87c30f9446b41cd8226073206cc5fb01b10df61328b4086db17ec11589dd0fa90d6603b83f0864b1d0445483e085db102430242e78816280a0c4c5f7111904d619e83450ae903f630a862a81eb0fcc30240f38e3a2e12045c7db046a201a02bc08b01ea2c742fd808b041a03d402b84e5073a0bb202bc08b041a082c2fd80f501fa0b9c51e8135073a029c1e084e70092103c19284190642015c0c181870312019407989170a9e089c1a386430a99015e117819900da015a07ec08b041a03d41ac82f1069e04d407e42ed878a278c17685dc81eb0e74236845d0bf60db41a3815b01e90db6236845d0bf6))) (q (ReplayFast.packedGroup 6 0x123c2428427067521ce326884686ab2194425860f017220841b18361167218a43158553089221ac41983ff0bc20d5441f852105b20c2c51286d90b922ada1aac0b910ca212c3078b390c5218ac43583550ac6211c326885490d7118c22d864d068e15844234865817220841b1836110ca179c2ef85210c92191432387ff108e09cc43587d30c0a1d44354830b05b220cc2318b2d0c5618bc309883a8fa72c340a7813f02a21e1c2b48237058a20043e9486b87ca102c1ff87871066053c231843e90d30e6423183b690cb0cdc19a8331007600e401b8a510e5a187e32288468173187c05c87fe90b708d43fa87d2902f118c04047198ca2106230fc273102e1c64419861f0c8a211c2948385105221543b9c613068e119c4c1461f8bc209cc19b8335066200ec01c803706ca0d8c42581a911f626d42fb8855089211a42a287730c3e18e43e984890bda20dc1f58a9100ee21e43c348558c562ce441ec459068d1cf62448638887f09cc4da84bd096e10fc39e47198a821ab6231862a8be701242b485890b65139e2f98718824b17c409243f587ea139a320c5f10c81004600886ac880f1064441401b880e006a30dc5f10c35201e2f8883c836314540d847438a6a1d0a2a0c419100d12ee02085408937118c48f442189361082214c49b0851108e24d842282ab126c0aa415989360562239c49b08e5109e24d8426871b126c1c641578936055a24bc49b092d125624d8494811712ec04544b98972022a25bc4b7011512d625a808a897b12f4045414d829a022a0a8c151011504e609c808a827b04f4045413f827e022a241c4830115116622c808a88af115c04544af895e022a0a7c14f011512a6254808a881b10340454415882a022a209c4130115107e20f808a896312c404544ad895a022a259c4b301150e061c0808a87170e2c04544ab8956022a1c3c38701150e161c2808a894f129c04544a5894a022a245c48b01151236246808a890f121c0454485890a022a244c48901150dfe1bf808a88c31184045446788ce022a1bcc37901151196232808a828b051404541498292022a234c4690115128e251808a8837106c045446388c6022a20cc41901151d961ad8a808173205c04586490c9e212c4238765017221462b0883b8ad60d1a414c581138d205e32887ff0c8e193442586e9108d201e2ec86110c26220a397c72f0f0d1fc61c989c88dcf09f437347db86ce0d8c1b084c10a2a0b6455347c78982145437247ad8582232c1e5878f8b921b923b7c6e514fe0f2a397c00510651906397864110791d0e0fe89da8e7f102c458472f87e6186a372c36306ce13d230cc5f70c790a0630c82808aab17f417e891c8a5f14d457344f38bfe2c9223fc173159d11be4ec89a6868310445a44321813a01fc4a08af315da200445980c2856f075c2bf41898a4a13340c441e18bee161c31d41ad899a17720adc27b11f904ee08c82c68243215406dc13b0ad103262f089210c09027e2c386388117036c403864f01b6056c19087db136e201c43c826b056e022c0f0817110ca081c0b282790f8e1fc412c89910f5a21a40d6812107ca0d0406480cd15aa027c0ac888106062d121a0c3e51696009c4ff8850835b21a430788730a561c742c386eb0ad6223c155883903c6267c0cc850706360e32090c2030bda177c28986050e8e1d24463893d043a087c4a4817902ee02340d6811d024204b40618743004e0b7441441ad840617b42ef85130c0a1d1c463821d02ee05e43a4893d1292130426d87530d9e1b0415f846f03da06b4428824305c203443a1432183c205c40ad8879040e036c403809d0fd226dc30785fb0bca08bc01081870316030c030864f10d2274c2da84d30ad617741d1834683c323240adc0db100e193c06d88070f1e001442888e904d602141ce81e10fb60adc10680db100e1e3c0028851010a09ec50f82790f8e09ac3f8825910d208e40b2817110ca19244358349068211bc439852b0b0e1bac0ad856b08fe20e429782c315d216cc190842688df177c10185ed0a2618143a387530e92231c36086cf127a087c15f89a7011a06b449580cf04850d0606d88070f1e001442883e50e5e1cfc1db85350bf22754312887483c3036c403878f000a21440428869041a0d0427981e08683036c403878f000a21444348171073a078430785fb0bba134c3f783450b06217c1a08b0e83c3192443540db84e623a442888ed14aa037c43c89fd0f1e078443481fd11420b14237811100920164030819b10ca019c0b6820902ca036c4f387a104462a244148675045e216c1c986e481b7012443481fd058a1f6c11b85550a5616d4482856b08fe161c06d82ae8aab061459e89dd1051078613981e1122621920f0c5550ab607822aac273110a1f6c2f6878f046e177c28e888b0e9224f445788e910a227f44768a5500e6082452e82e105be1dbc40b883b02ca155426d85c9098a28a4333488b8f1e20b44748850910b09cc4f3864510d50a063c482810091220e4ea8b7490fb184426885810aa121ee29581fd0ac216042d6417d8bde28cc0be48758b06217a439c60f0bee21b62c3852b10bd219e28785130bee217e31d86390b5a29ac08c82a503b61f541554855906a0b1414b8aec829709940a548438112047a420c2f90be2278458a8ab48037006c4994715810a) (q (ReplayFast.packedGroup 6 0xb14163813f008921ae41f885690cb193442b485b868a11ca156c5890b0e0ab242ac48907b1212e13c88fa866b0f9419a47738bbe136c4d384bf0ee50cd65b28334908f04fc0a88048907f193c40148378692248a419c3e507ee14fc204884f070a120c25a4821888629023ffc56b16b11fc642b86290c562ce42b08786865b0e1419647db86fe0e2c0248a430b0a15842d647d38716022a3e3c27308862e6a137c26f0f510d8629a83608f5b17e4244863c8c6f123431b88390b651e3e24d862a8f0f116452144978882125a2f9c151027e17ca175c39b08ae0baa3b9c5ff0bb9027e2fb809e8edf183c4da466d917219b230ec0410b2e16c201bc0370c390ace01b82b28ccf00dc3334671806e19c2273c03709cd0b4601b82d085f700dc17d472f806e29c2144c03705111cb601b88fe859700dc165400d806e0032330c0370cc11b7601b86dc867300dc19c4689806e1a2201ec03700791b8e01b86e28cdb00dc33646fb806e25ca372c03711450e0601f8381097212f420a84988d7f0ffc30246a7891612e230fc37f0979110e0b8844288c308dc32e444582a22002221c20904e6175c37d864914ea19144064121824220d221fc38706510f6e22184450bb90f2e3bd80050f750d9e0fe82c486cb05c448d435584e60c5416282c703fa07c410788150c7d0cde1c3815101150cd624484b48663083c25a413b85fa104c19340b982e20a4205ac37f08c212d2031c4b700c212d201bc13b0ffe02d40318355108e00dc1b28649109600ee2fc848914bd00de09d87ff016a018c01b84890e5900e620385410ac2189a01bc0b506aa211c1b3813b00c602e425b84b500c20e1418083db021e00dc1cc8987078202240a94037816a0d544238367096a0e1441080b90bd204ec3ff8337066a0cc401d8039006e20cc1ff87db14a2192453b436782761ffc05a8063082a10343974365816a0d8e233883c86ab04ec43a4241881a0eda09dc13b0c3e02d413982410c221dca187c4670c5d090605a82730d22215209dc0b504e6018c4258349062a122442a8545120d02d603180b90ca21ffc13986470c9a212c1a488470bf20c5405a8b3915de07f444385610482061416283470632167c57440b58ffe09cc49f406380c602d432887fe816b02d4419806304e6191c4258349062a25fc59c886a816b018c09d87ff016a21ca09dc65100c502d61b18365017220dc2f8806307de2aa438086a7066e0cd4198803b007200dc13980b50dca191c26083491736294205ac0b9066e0cd4198803b007200dc1b34063817220dc2f88337066a0cc401d8039006e0d941b180b502761ffc13980630f0e0fdc1aa883315521c0416086a70e8e0c3c42387d3105a0d9e28785130d7e2942187c0b9066e0cd4198803b007200dc28b86450dca212c260830f14a10d561398463136a18bc308861306920d1c322856b108d018e09d87ff017209cc2f88337066a0cc401d8039006e0d9403183e5083e106c41088330fb617841c98a510c820c3c3e9861f1095018e05c813b0ffe09cc0a782c70592076c2f8836506c610fc045844908c6018c41980490bc20fac08b89f3152104ee05c85f106ca0d8c09d88330bc200141c983eb0f0e0f2c38082c10d4e1d1c32788470f1e20841c28355083e12d40458459027a0d9a1aac3550e5b1924425413b82761cb227dc46309f612d2396c463096a1924327884b0692211c4ad84fb870a159c2d0833b0baa18e209dc46301720cdc19a8331007600e401b83e50832106c41087870a3608e43d687470c92193c403884b108e177c4ad856714a102d605a884b027619243ff413b816a09cc27d862b03be044c09d44fb88b2129c09d8498816b121424680b9106e17c41b28363016a20841b3872d0f5a1d1c27d85b90b761dba3d6c5f106ca0d8c3d6472d87ca0fac1fb8833102e1e1a27dc60f017217c41b2836306aa1c94394893d0db62aa41e588330722172420c846305d6189c1df8aaf107d0d9e05c850f0a2e144c423818d10720d861c285b486ab02e419b8335066200ec01c803706ce0d8c30286e509f613040b98a51061e1ffc11c89090f0d0c3e307830e816b123430780b9106e17c419b8335066200ec01c8037016a1c0435387c70f1e2944423864f0ffe0c3e13983150ac6215205ac3610172146c41b83f306c60d5436b830b05a60c3c3a385f106ca186c1e8872d0b761e1c05a88068f1f02e428d85f1066e0cd4198803b007200dc37287c7097e2124528472d817220dc2f8836506c6186c55483911066022416143558be20d9416088cb0f1e186a05cc337066a0cc401d8039006e02e441088651096183c2fb8881108e161c31c8355080a0fcc2448b9e86ab21944258881108e183c2fb85870c720d5413987ff0e5a1d8632884888e5b02e4410886510962204423860f0bee161c31c86eb0e5a1e1c1b18361106e1d842f5883f0bbe14843f888330112216c1c885c905860b4c51285530c4e2c2c24a846285870b0c1e184950835216e05c88210e5a1e1c41b88651096220442385eb0ec220fc29085df06aa09cc3ff836506c60f2c160874710b618123f8c36506c60d843f8488186aa09cc43ac64f0ffd1cb61aa82730ffe1cb432788468e5b02e41aa82730ffe001441980b110ca212c2fb860f0b0e1cb443686390c4a15ac2b083470736) (ReplayFast.packedGroup 6 0x178c26c8b2f09ba29842e484c500120eac332844f08aa0ce204dc09b014f2274407409b852223544388521010221642f183ff0c0a193c328823505720af443b87e3132205b443c87b50f9a09ac3fc809b0fea03ec2ac80a681f706a443880fb0892189c2b585610e1a134c46940fb85b20c142f18301156a1c7c33780fa814f06a41ff82d9060a178c40f87770aa6189c224846708b21c3405f80a7060203ee1d583910726272c43140a78df21bd435088b7014e2d3a05fc52b03061cda053c55d02d206dc0b3887501d5026e327887707fe0b642f1809b014e03ec1d585590dde1bd416088cb0d4a02fa148c5e90bd6197c0c183bd10c502fe43b83ff0a420b642f187770c0a194411a84150fc6218c05f84c105f22dac1ba89a309ea278408481d509d10a062f188af127a0eac1d6839500f60ea40a0c1670ccd03ee1ff852105b2178c07d8749115e24f453440fb87fe148416c85e3014e0eac37a86a5116e2ad426c84dd0a5612fc2df816505ca18140c182350fc5029e1c988630ca2105204dc1a910ee0ffc29082d90bc61ddc224844f08a2115420a88630c4e17ac2a9809b0e4a1bf436c87490c0a08d43f180bf09820be41d8884116d628944d184f502120754338409b8a420b642f188af127a24c426c807b05a1020646a8089073a2274407808114f6194420d4081913a21e404480271216107404d8081019a03ec25d815908c501f604e807d0282029c024426f88c6189a12dc51b100e0be454d4035806a20020a4c1490091053e22f8a2a8133133c2c18551115218ea01ac099100600d441081710a620a443b286510f0d02663e3803581321e2c01a88590c922274401403584b600d4400826f04e6053a12dc0351002166412d82810fe1096e40083490c22184c32487ff1486200c139830e8133200412d8099100200d4140c28110b209cc43542818a56183c38e809f0dd6121431b88390fb5096e058825b029d09be307897f013e18a421a87fe84b7200401a852b03fa09cc21488a1058a010401f805900c221943d085b30b0e0aba04cc5990131036622c8467148500d606c878b07be096c4018035046e1f5c099c29b06a900d612d88030266036401a8825100209bc1c48429070909be12d880302660f7c4008035104a14d406c878b10a6144c2f485df0b6a16cc12385530aee09bc176860507ca0fdc42784890bf20cd419b828113d909be28984c10bd21d1c3a488cb127a13dc4d3816508fd096e32883df0c6203643c58239069204cc4008035104a14d44298513098217a42ef8599070a0d843f885b30ffe18941358577090a12d441987ed082618144278747118e232c24984f70fae05cc1b6413387be18c406c878b006a209442985130bd2177c400859902da1f0c0f4883903fa200c11c834904b604cc3288385091a1fc413587ed04de18143a986cf057e255413e8a4b0fad09be1f283f70116213c3f587ac826704740998129070a123424d84b884b7096c130826f0fd90f7e400885907be07f443543df90b2191c1ef442984e622844be82c5022205521efc801006a209442c8535070a19241b085b310061514278827310e5088e0ff822281b3036444e814f8ca2200a06cc035104a20041c280d91006192442c814f027a053402482478a6a267a0a7c0d91006192442c8801006a20941c2841f011612f421a846707ba290a090c1db03b22db42c740d9900200d4412841f070a053c25e808b086a019629a81fd13d900d601a8803113a00d440188010b32019413980998fe2184430987ff061e290a032c0650fae1e2c11b85e910a6177c1738747118e00d4401880103fa144c260816d0f86204c13988a112fa0b143d4827d10ca044400587ed02aa080c02584e6806b01943eb8035109e0c141808853100216640b687c3048e1e2c04c812101b219443f84247806a213c32488590bf20c141808651036310543114121846a17a42ef82e70ea61b3c3a388c70a261304409825904f609ac3d487ed0252002c101827f12aa07b427340d98692184432583628133192442c83490bf2256c26587fe80cb01944018035109e0c14180809910b21d84448409990d6019601a884f0c020c14180880104e6082c09084450852019c03583de806b0c1442984c107e602642e588590bf600d44018a4505360234115817309fa1ca436d84c308ea15ca01ac0990b96216442988010b3205b43e180d904721e2c2f281ff004219440a6838b00ca0d244bd80350ad60416233862681b321642fd82f907e60c1428984c10bd2177c3b581b1100e05cc3a380d9045e08ac36082c111961fb4046827d0faa13d412d84c3079e012c0ea85cd0b8a091c1228105034213a22e5c86b0132191c222c80104e604b641a844510e5026642987d7025a2164324880311060be41f983050a2617a42ef823701260b9c3a382c10132172c31984c2825b214c3eb85130982177c0b687c3110a201c3a387530e92231c1fa86cf127a1e2c44e880310f209ac3f6812d0df705a416e84de825b17a4409825b040609fc10f809512f61bec3d4812d03da2552442c7d7046a08dc4018883913a1e2a435c649100521960b6861506de0df241fc0670fd12006400885704e620fa400c86510d621cc4008881853e1e2402281510591200642b864510b10a664008151053121d6069866690e7))))) (q (q (q (ReplayFast.packedGroup 6 0xd9405285c106da170c204846307c1170e28986050e9224f44a482d30e320f0a1b6c18306d917062f485eb03062a121b6c6490c9e1f341b687ca8b5f106446b459b883a2d32011c7bb0796166c32487cd014216bc2e08651083e008a2e0c3cb0f76192430387cc8b5f1eec32487cd0bf623bc1e5459b87960e943dd807d078e19243e68a3d0bca008443c88c9040e069c04e84210a06030a1dbc5ff076e11ac22d87df0f811176268845c892f11644da44418ac62e0a216c6290c4e0c9422c84670f810cee22d861307360cea1a7c45b137d0cb6231833a864b18941924321805a00ac01bc203006d089e180889080af0e7402b85fb0c1e26642ee84d3068a037449582270b85061e29a818685d300844a742498ade0ba2121c48508b212e2052c5df04f21f22011c22703c6012401180a483170d2c21686dd157d061e013841f0659032e06980d10e59031e12185c7049102960a680ca80fb061c30080a50fd208bc4cb807f02fe031c20b8301018e105405283a100fa01c444881150882125c4c080dc830f166c2fd88c1119216bc46a859b0bca008430c834f06ae0c84402818b030e16d42e081a710c2194c20f461985e22b7c17a45cb8bca00842e546078bf623022d7c5af0b3617ec460818b119116be2d785c18b8223542cd85e5007e181c4308839004217ec04e86f7034e01fc34380c3029a018421085b5122e1fbc1ed80dc8c0f008432685cb829a1c122e0c59b0bf616fa2d7c5af10c20c8432788048b7f060c46045af8b3617941b68ab11035166e19088050c92218a16bc2d70aba28922c7c647083500de5c680368ae7009c20f80ca8a9b10d424a453b881a0e642fc88548a07053409e804889fb19240d444f38ae218a2262c5f9082a1eb431c8063098a12da07bc0f702a5132e31c863d098b1f5415281e700f1130e2338459147111fe0a683870115117e324887706920ac42fb84570a0618e222bc6490692186443b4445897212dc1c284248853126425c4407883612da1fec419070a12f21efc33d06fe12e408c849884d309a43bc8093046e05bc3a388c7133a1e743a488af0c8e09ac30a862b0892126c0988073133109a644e826887b3106c40b43b9883e2822134c6490f3d098e1dc826304d10ee653687e483e307c4576433784d609cc3f2433390f21de45c4877e819b009c20e80cc85f7279c3da813b8c8e04ea14ccabd0f3502060c184f2802b02043cb8015000a216414c88f710e10a661a484d5002a02043cb800510b21944327846310ee189c2b585610e1a066e1cd815b810a0edc1e2841905e10056407801502b609c4422415b8f6a203c00a80810f2e244448a893904e621644388165041606a403580670fd2056c0cd88630c0217743f784d30c5a0cfc42d419b8bc606a4407827307260ff437a88b70c52154c4d3415b84e604ee14c88728137060c33a401581362164488801481f70e14032c45700c90056407809b10b203ec00a865108c503ee04d839d10b1005640780150692026c42c862b0c4e16bc04083c1040e193c43b8a410ac20cec3288407070a12d425e84870a9a054a00ac09b10b2005407d87f8802b02043cb87e301362164328840d10c6024c20c883107ca08dc32f84930d7a231c34c874702b61ed409486c90176193c0f4801510ee066c385887081f718541dc409b81021e5c201809b10e202043cb8005101e03ec43b864d088609cc31489b51672158c22c870c81f702043cb80050f8e203a04dc5e301021e5c002880f0352026c3a480fa813702043cb8005101e2af43da8077035226d422482730c52154c04d82d910620b8416f85e30fc6207c3bb88af127a2ea41d782d10b9a170411b80fb0e8e231c465813b0a1e14d429684db10ee0bec0b3815f0f9a1b9c10e413b81021e5c002880f0bc606a404d82d9106226d42248abd0f6a01dc45789f510c603ec3a986730fc608dc1d78391127a09cc314855316720b4c1d2813b052323744d3413b8bfa0bf41488413027612941ec429188e604ac21a8607016d026e0408797000a203c0d4809b0e92178c07dc273167226d43148abd0fc602043cb82370cbe181428e851310ee21ec0fe856d0e1a22841628459014f04441b7873502a9026e45780810f2e029c04d87b4814f00144078077075a11240d489b4813702043cb8005157a203a040c81f0eee2354438808110b2178c14880a710620b6429083ff113a25ec0b6880f0f6a1f3404d87e3046a18143a488af127a00242ae80fb0ab20a0204dc3370136029c418889d101e020442c83ff11aa21c429082d905221ddc3fa86010982218c17c864f07be1c9437e86d906ea13d45b589e113460c2c0ea81090ce20ccc27443df8102216404d860110c60e4c05388310fea0ffc46a887105b2178c457893d075603ec55a43bd85f2130416c85e30e8e1d243a882c1119624f43548b6b13c20dd427a8ab513460c2c08481d50a76166c274433996e2136a04dc09b1062029e19c80a7066e009c46a808110b20ef40d48978814f21dc32780a6877b14d41c2832e8673107c19bc89d0e950bb60c0896c85cb060c58b87a0857b15742ac814081f7154c0408859089206a4313409b8102216446a8871103e1ddc16c852107fe026c3a488af127a06a443c827904f61f343da80090aa615742ac8965050100261ff852105b2) (q (ReplayFast.packedGroup 6 0x14c440640578c8e1e5a018c6111645008e01182910061008e01187b7046e05ea018c79900ae00c412c80650f8603ec3bd8077048e0a5c3e4864d088613ca053c6390c760a7c24a40578062096410580a70f8a00c412c80570f76008c3db807301f623a43bd87c3048e08dc32387cd0ede0a44224879909ca04c2053c29103be104c1f081df081e1f0c20b877b0f3201dc01187b7046e104c018825900ae1eec2f687bd0c1e0c543b7810b03462ce413e8789052a1354053847300961ee4416893b026a080c3a382e10dd2231c27341df806209641428629006209641a4864703bd0a162a980650f86178407d877b03460a14260851300461edc2f68237105a1d2449e84db02ca23cc01842858062096410583a10aa9068e01882590f92068c0ae864d0f9507c62eb84d10c522ce42ba40b983e20a4a053c057050a1eea026c07f077100c6032817b048e0134018864d0ae10136032817b048e015c05c87ba806301943e180230f6e05ec11b824705221e6403b8297060a02c402b87bb04e617b4018851d0a261f2c08086e903fa184c45080a7058900c6228812b00ee100c416893b0ea60b7c17086730d4202f4077804d00621ae4340429789aa008c3db85ed0f7e2d44290893a8523015c3dd80df04e62992123c7c30806008c3db823700ae1eec13985e10bda068c3e481df0aa6091c3df855705ce05943a488af1022094a123c7c300ae1eec13981a30f92077c2a9824700461edc296887304fa0a4414b851d0f96249c1c285f311410a5e20182370bda20b43a388c7043e23742de429180461edc04680930f8a104c1d086ca848f008c3db82370bda144c4168749127a0a420efc30f0c5e18a422c86110f81068e0d184430c5105ee02b87bb04e621e43bd40fb80ae22743dd40b9862a0f82032c29700ca1efc231817a80cb02e43e58297070a015c3dd82eb01f601943e5838500ae1eec1fe84b5027e211c12381df1369091e3e58385048d03ee05c87cb052e0e14175839901f60d9625a8483007103ee05c87cb052e015c07d87ba852f02e432387cd00ae0a5c3dd42eb8172015c3dd84190c8e1f3414bc27306c902e61e180570f7609cc30780b8850b144c28e86e90f9509761cc840d0781073e20c82ea8347110422c8296819b0a1410f40b98c9a1ab202bc0570f7209ac12e40578c9e015c3e586510c920d243e6809f090a0404216405780461edc02b86cd11ce08d42f686510c9e19241a487cb0f9a033405c85130c0a0f940d1810108b2121427d83cb0f85068e1f2826f0f860fac1ff87c50f7e12243d6838506c2057e3f5808a81731f2c3e48a770a62116423380b90f8103362ef85e10ae209bc3e140a18112033202bc65100ae07a4050844908b2119c23184690f8219243e6815f0c9e1f2c0808583070a16c20afc7c304761d5c29c879900461edc13f823502be05c417784ec82bf1efc1ff85e100461edc10185ed0f7a1d8c3e48b510a4218143a38749118e1b04457893d043a0eac1d681cf0b8a01ec1d4824502be068a050c0a10c9e183c3e580d70f92256c080848507961f0c0bd84fb08321efa1e5c09f0a26177c31880230f6e08d415885ed0ec60f2c26287c506060fac30283bd030e1efa02bc0230f6e09fc11a86510c9e19241a487cb0f9a015c3e1825d04b20afc08e84070b82040431345c18f9a035c3e482b1079617841a480230f6e08d42f68763090a090c25b809f098a0e141f285130f8a0edc3df44078f86178401187b7046a116423386250f8210b401d85830f8a0e4c2038a5f0c7e174c4548550880f119c22c87c108ea129432089c70a6a1efa12ec6490f9a193c1a4865112fe1164080862880af008c3db827f046a170412e8651057e118c327811d0252015c203877a8b83183c1d287990ca209ec3c7459b8a262b144a4417b82f61ee413586b482f7008c3db817b0ef608dc2f6859b0f92177c1738747118e170c3e285c10481170e01187b7046e024c249899d0b861f32120c3990481171e1fa87468b37208448a87cb0c9e1eea0bdc59b0f9a05ec2e1c76f0f7505ee0bd864f0f95166e182859a82f720843e48089060a13540bd85c18c8e1f343b786510f7505ee2cc841b0e8a0cec0bd459b8c8e106c5a443b7877a201a14bc4430c55008e14b802304e60edc01186470f9a291428fc06711d90f8632387cc876f008c1db87cb0c8a279c3e643c38c8a1f321dbc2c7058a04fc2b4429780460a6c3e682970c8e191442387cb04e620d20d9c1b3108e12e21dac61715b5015e307805704dd0db60b98a19030506b62068aa482f7040413740d589ea13e40ea817a814b059406a4057890a0402011c7bb0046183c050402380461f0c1ce87bb00461f0c0528057014319243e640578f7e0f842fd85dd097e0db402b83b7035a02141da87c9078a177c29082d30fea1dec213823905ce1d24137893d1375015e2fd83c30ef602243f380a100ae23021e1c36d0162104421385fb010a0f0c54e872714f510462fd85dd08c609bc04287ef09c60f121b6c7bf06da02143f38b0300ae19d21b6c5fb0bba12fc1f083b7035a021420883b50f921dec1e285df0a4208e41b682e687c317a42f587c507320edc328840c86db0b4c3a4893d13ad02963dd80230f86166c05243658c1e25fc28f8628814b1dec11c88e9010a08341ce87e702ca) (ReplayFast.packedGroup 6 0x11ca1dbc60f0f2e0ed632380d685af0dcc16b43a98c9a1e521aec485068d0cd61ce85dd0a8e23dc38a857481af035c3ca835d04e60cd21aec0d70f2a0a6c3cb8325066b193c3c04325910221ca14dc0d70c8a1e52121c483096d057e29186be81af02643cb86490f02035c0af41a3870a14a42f9415f936a09cc41540d781321e5c324878108ce0d8c3818561114902663af86310c1e057c04c846708c60d8c3c585610b0600ec4e981a30b5a29ac3c687a5070a129409080490f0a297c31f829f05520fa42e987810efa22ac28d85e1046a0edc3c840998c1e18ac4ad856b0ac20d1c242829b03661e0425a82430c1e027c520815f0b32035c3be85fb013218f43c287d50832104c02c830315f10a6e2b58561068e121430785990716168431c863f0bf61e243be80d70f01057e0af829b0ac2256a14dc15f0b320a6c2fd897712b625fc3be83470b4e035c24281b30f010a6e307815f053618e42cf895a8537057c24281e9868e15ac4ad415f8a6a1e140af80990ef9057e28784630f160d8c2b0803b0f1a14d43c283150f0217ac1f4860f0c621d7c11a815f109618a419283bd0a621e420afc78b0bc21e5c30781e90f0a0e140af850f0c0a282c19a803b06c507a645e817a82bf1e5c1c287690bc2183c4e985b502be282c30285130f220d8c53b415f89121eb4209815e81af1e5406b86510535035e32885670f22177c2b0856b068e18942a986490f2e183c11a85ed05621d7c3c18485013e144c06b874904f609ac457893d0ef21dfc004827f0f0a07a41c2811d048507a62b387910bbe15842b583470c4a154c12c87810c921e5c30782350bda1d7c3c18651090a0a6c04f851301ae1d1c3a9874904f609ac46386cf115e24f43bc877f057e00244d3820303d21e140b2821d0a6a27c214dc5610ad60d1c3c5839b0ace18940ad40d78c0a22f41f282850f09016e0c1852d00b502661ae85fb0c1e0a6c3c0865101321e4406b82d90f1609bc2b0856b07c6104206bc5fb05361e0432880990f220c141ae830101ae15b42b0856b00460d1c000848511221e3206bc84b12b6008c22c846700020d1c01d878c8133183c31880d70ace20dc22c84670c5202641a3429b8bf60a6c1da83a9068e10e43b743a98ad60c521aec30507520bfc1ae43a98b0e2ba4428860f02f50e5e307866886ef11ec011436984f2008a1b2c5ed0d2e024c17c83f50d7a1d1c36d8b55100d0d562f4866a85070e1414142fb89121312167c46b12b50b361c980930d2e0fb43ac42bb8b0e141a15cc78d000a213a14cc46708d21e9a147c4c70a850a161c284b48507140c045427584060a2c4d0424d870a0d920fbc463154a17e424488db03770c4c25a41b98faa18f20bac1db0c7505861f383aa81f309cc0b085f701f2082a0b0c27301c6183c49f83550f120a740c2831881f309cc071876f01f2183c49f831506b60a0c0428789053a01ac0a88319030a177423984ff1199042606a8298808b154c2ad862904ea008a01ec2b10cb200f43cd80d502de1d1c46382030bda166432287b50c1e1dbc18a8b3911d2038c02282c504fa1e2410e815100b205cc2398925026901160fb8045026a11cc09f40e3858e1d5416440d5846e22743bc403d8562196417d401d93ce0052009c28f0dd900464d080e30499001e1608397115a10bc30d400185f20fcc26085e90bbe1484008800102d2075c15d8a270b361c5c3908007046a232c35b80d506ea13d432786af03aa192415c87330372070429e857e80230be41f984c10bd2177c29080110576137c2cd87170e421c7c11a823911961adc3548285003a0dd427a864f02c219dc0ba8649057206ec3688a8280230be41f984c10bd2177c29081670026004438082c10d4a1d1c403823504720a12009c2f907e6194426085df0a421c9439488cb127a1aa43a384d90616268c403864f0aba08e41bb867f003900460b382f907e613042f485df0a420dd427a81d50022268c36c86a9127a1d441b488070c9e192411a857f0d660352008c37505f214842f484c109ea07540b383f30ca2177c00882350c0a1d241d4893d0ab61362008c2f90bd213d40ea801307e6035400886b1059e0b3401e81090c350ea617c83f3098217a42ef85210e8e1d243a882c1119624f4354801309ea136418583690aba1cbc338861b02120f3a048c2f90c360f441cb80910e590aee1f985e90bbe0aec2cd43a1973209ba175c4c10e8e232c009864907790a5e13586ac8527103446d42918ab2157436e41d78bbe148437d40118bd20be427a81d50021074e0eb81d2850b035400e867d0d61091e26080130d1613d40ea84770afe13a439884790db908462ae8559115e177c29082d914a60a020efc5fb0bf21f620d1c6eb0bee161c2d6856910bd05ee37585f70b0e14ac43680450b59052612f860915ae2e3443a4139872a113c1d540ed85b20ffc1d686f90dea1a8445b8b4f156a05a40b3855d036e21d4076410b82720522032c06509aa158c2b7898d10fe042c32681ce8217189404285630ade21fc1cd84d5131a110c1e284e3021617742fb8645101d042e49a83e507360f1416987fd0a4617b4108864d081a106c402878101260be411b85dd0c060fd436b874706161cfc2ce85b90b762c1c27a406582e2019207dca570719019622186271112133c13784eb0c9a))) (q (ReplayFast.packedGroup 6 0x9cc3ce801302de1d1c46380d50f3617b413f82030c9e08743d9817303c21bac155801303c2076c0c487af0a5605ec17681950aa6009c0b285570f4503560148659000a1de400987f4808b182c383402981aa1e7c0968109002603543cf80f90f661e7402287b5025a1e6c0b78747118e17bc0b9889d0a5607f40cc88a1058a0164014811102aa068a096c013107e082a07cc79d01aa1e7c4e180458026183c02287b3002600f429380f881ab004c27e86490f6a26e4022c09f12fe18a459c8435172d004e009879f0ca2011205cc00501710116009879f008a26e205cc26b0665011605c855300261e7c022823502de1d2449e86490f6a00143bc85990ac215ac4e887a7156a116424287a3083e0a1205cc0130f3e19243da8045046a05bc27e80050ef217a4314862708b2119c3d3864f0f66011c01d85830f5e1eac181886707d60bac0c387a2808b004c3cf86490f6a01143cd80130f3e00142e58778808b240c009c013056219644894013808a185413280130f660df41298254808b011400987b30562196409686470039011600987b30562011432c89b50c5e15ac5c040458f3603540b78749127a1ebc00987b303fa01142a98625134e2ad40b287a30a6a2b3c16281e30309011618a80130f6622740fe82b10cb2228416286290e6a0444309861102aa0a62009c7af007a1e7405c80130c2a1de43cd823702de1d2449e8263008a269a131c79d02ca2aca099c1e70a05033613188e8804704dc1b486290c22184c1bb83470266008a05ac3bf05e20cf41bf80b5150e12f204ac09501990a5e3188b0b059e0d1a143c185033109e60738af7103509b6545807f05a60b643fe841f004e09b41dc427788920f1c18183eb0726177c3b3865d0c0a01cc3a483bd115e1ff41d5841f004e0ee4169826d89620ca2133c56f04bf119c4ad41038bda08dc08140318c562ce4018825788b221fa0f8c7cf0fae00143be41a986d2250c1b18611035218a20d5c35706b60efa09ac1ab026907260d581f080470724011425584da008a129c1ab06dd07e60d5825483a306ac4a641cf84ce008a0e2c1c50045070e0e180228353159401141a5835615d2019c1ab006505b60d581a4826f15b4011413383f2008a071c5f90e7901360998795009a185407180050ca20a5c42b40e3809a1854406826501c504ce5ab804c822b0e3c04540e3933205b4034825704aa15241be404d809a2444071410184060a1c10e81d104ea091432a85c50c161d741a5866081c7013448a8115039e1e5411b8857009a17b44378253105e04042968115039e1e5411b80e30f66215c03b840303521fdc10185ed009a04cc13981370516097c13b89b50bae1744308859505ee0bf4166886084ef178422484c309a215143a0886113ea2a341a1425f8c5218bc30884c284a7038c3d980770806178417382d90e9222bc12983ad0aa6112448641a9809a040408a885707f6191c09bc8770bda038c3d981a9113a03e43ca85270a5a01dc11b886f03d620ba080c13710ee191c08a85ed10ae178402681cf02021e5411b84430c2209cc43786a309860824260882d0c5e059456e41018fee045409b88770516182410185ed10ae178402680e30f6620743ba81cf0f2a100c03b8237136a09cc2248459098618a429c8031031a040435184c104be20b43a387490d8222b44578b8d072a0eb416f82e10ccd073e43c8273009904ee0f38592826f215c02680e3026e18c40d4891504e60c540b68135078504de026813384e60c92094c07708c1045608a804d0fc204cc026887704e604ea08ac04d0fc2147c3f4404d901a1944406804d07c6183c3568857000a21e43ca404d901a045442b80050c921e5443b85cb022a215c40680050f2a192443b84fd02520fac2f587e1046a013441789570046178407187b30eea2354464886f139a059430285570e92154c4b28210809b045442b880d0c9221dc002879509fa04a4013841f009a04f448787f70fc209fc101823507d617ac00287950bc2023410f88d50d7a231c36d8747146e181423a86a308bd04a6430807d082a17e424487ad05f618e4447846703ce132c024808b022e15cc1c7411587b21e5413c880d0fee118c09b87e10c9221dc307811510de04a4430840d073207dc19641298bbe17b407187b3025208e41fb849301261af446386990e8e02dc17380730b5e20ba08ac46312b61fdc3f0827f040608e451a8485039e1b1c1cd882f00da102c13b886106ca115c08a845e84ef10344964137826e118c43b860f0bf60cd44ad40e381c621dc55e81378c922032071c13712f61e5413b8857000a203413880e284ef0e9413d88e910ad04de1f3880d026e09dc14e884c87db171c40343e792f61e54002885704f6208a1f1c64910ed052e0d081be817302e40a543e1832606540138536879701f43e743c58c1e256413743b78ef2024c3d543b5811209721d4c27f13110e5e1c2841f08c602241fe84b5153a04f424c4047899e0d242c18551008e20dc0d288a903b218fc252855e849b00141d780770cb1029e23183990499015e0538397086a0edc06b8057076a1e5c04f83a8872f0edc4da40a7876e09cc59c83470c52151c2a280d7076a1e5c1cb80a680af0edc1398629136a10d402b8795076a1e5c31c859f01f1015e06b85990e9a015a1e1c9b51672) (q (ReplayFast.packedGroup 6 0x422c895a800300642b58567000200ec30785e9013e03141a3848508b20cec2d184b5096e018c04a80fd006a0dc40238098818b00ec062409f8ad6000401d809f018b0d7441e8284813f15ac01d835d000200ec30784fb0a7e035c2d183f307fe036417d884e8097144c02540998132132a025c5e90bbe2b1a00cc56b0076183c1ae809e800300ec000848510760004251895a80030f94307809f00020dc41bf838b070a12b40238019083610542d187b1012a0a9401a8099009618e204cc27d0c1e290404f803b0baa18d44ad897f01c6154c09b825905f202643ee877110321fcc40482030bc2146c17c83470856153c0678235100e1d1c3a888c70d821aa410e80c7061605dc0d082db05aa199a04cc4c10a2a178c16c8a24812b18fc025c5a112b5011e2fd81b88033183c04f8001070a0c04256837f00760d1c2fa800106fe00ec1a3860f095a2904259819b0889000601d812107ca183c00087ad0c7a18fc00c858b0baa12bc2818a4112ee0264002815b006900662c585770bf61754307809f06061ec401d8047017e202440287cf0bbe12e44bb895b0982144c281887f0aa6167c04c854f046e0434302825b00921d243fe8059127a1a12000c60f013e00ec2cc8001008203c405f84b9023a05343f5810b0032200c1e280c50129006600980990c1e027c02388090a2613042ef85e90ff6012c13e83e5074a01dc09282a103e208dc30287470ea6231c4658673016e02f404980e3100a15dc20984f70ffa086400c84e6824b0e94307809f008e223c0928413044d04961818279084903c6000803b01e2001406b814d02430d8c25c40f1807603c414b803481e30004307809f007615ac1a38095006a031635682510d8d0256307888f006a0e6c20840018076183c00080350d5a118c137841b097215ac088815301e21b1c1a3400180760d8c307809f018a001406b84150f62107c2d187d5054a09f41f2803b0c62290425c811d09961fac03c81450c6a25dc2d881cb0026038c2d9813704c20e4c28780010fba1dc43f985e1046a080c30286410e8e1d4c46386cf012a0afc0f683470d1210ac11e40c58faa0a9413e860f013e0f9401d87fb0ece1f943e785e10406011c40484c10a2602fc25c84cb0fd617542fc863512ee16c44bf880510fe154c09b81030856153c06b80f1083e004c3fe88410762085c09240bf88b2119c43f40478076183c520826704ad00ee2c1856102aa256c01d84ad024100ee2c181550c7e00ec05f8788807715842c1860f02aa18e431f86290ba6154412786d50bf609bc03c808b070a00d42d1803b0f9e160c30781550c7217ec071856112b618a404f86310046011c3ee800185b2000201dc60f02aa027c2c1856104de18fc31486390ba61544127803501c61b542fd807901160e140b585a305f20fa41b882ab022e256c224803b0f62178428d816f046a181432e875100e61aa455180c482df055430785830c7e158431486390ba6154412786d50bf601e4045838502d6168c13780350556045c4ad84690026112404f85390c62008c02389f301d105ae2c1860f0ac209bc0aa8639006a038c2fd809f013207c400286930ff905562b0858302d5048630785610b62048431c863f0c52174c2a8824f092103a612c87fb0ece0cdc076880881c7183c0718155104e0ffc0b7863f01d220143c481510716080425c85b10ac20d8a0aac3a5070a0f741c2860f01c60d8c0aa81b3050a201420f82b882ab0e1430780e3091a12141a3856b02aa16c420f856902eb0ae4402416f890a05bc1b181e882df15840b5c95b0ac2123425281c681d3183c071809f0c72077c11a88bd0e9224f4074846906c605ac00940e98c1e2904074895a82d7183c011893d013e038c3b686310ac218a44ad8047089221741088ab482ab15ac23385b10c3e25dc0ba820e825b12e41a981a4824b17841f585eb0c0a1d2449e88af05b200240eb82bd09bd047e4bc83268213084400440f980e6021c0988451002503561f580150bf60492066c81b009102e625f84c10b6d01a60a28012807b1164121402988ca004a011c2550045004e00987a901721ecc0348029056200f406640bf82a21f4a05cc0290562196400987a9017218a4315856102d502e600987a90c222e040b58982810314d42364069805201a43e387b280d300a400986450c9a1ed424d876e80531e7c4c2879f0ca201a43d785df005213042f4879f00261ea432787b30936183c4ad80b901021eac24284fb083610643bc87a304720fb412d879b0aee17ec31c40b98a7610340fb83008103256c2b082b480d31e7c00986510c9e19243d9849b14ed00a600987a911d209ac3cf80130f5200a43d9852b0f3a01a43cd85ff06d6060c3f480bf05ca045c156816b0a0a141c2ed83d7063d01a600987a90a5602e411a827f040617b40b78747118e08740b9873702d601a4044839d023e0f0420e858f05fe0aec3da40698bda08d413f820302de1d1c463821f00261ea41db8651048100a6327879e8027004c034879b00520354040879e81ab00a40028b570ef102e62fb85fd0f6a09a43d54069805208ec05c802900261e7c13286151332073c478806b00d20a540fc87b508ba09a42fe87aa8053004c0148659000a19243bc87b50bee035411a85bf0f35035601486590c921ed4002877909fa) (ReplayFast.packedGroup 6 0x1dc19b880500ce11d4222811d002e02540f840178022184c22c80470162019c23a805f088a01b44108001002a00d43248805029e004c03b80370c4e154c00b87e90a26130444b803880cf017c00884591042000400a80350c922014309862b066e011c0a7801300ee00dc058801701461f3c033844500da1fa4547803980721ff2036c06d0746111a01cc3850a6a1fa440582230071019e000801108b2208400a80370c92121c07e801700ce143c289852106d61ff415683850b65019e00080110c26116441080150c4e154c023805f006e00d43248805087a121c0a7801300ee100c00b85e7068a019c37e8aa9134a0bdc04680b90fd2225c3fe83850a6a088c2d984f10451019e457893d170a1dcc05287fc80bf004422c8821067a066a023c01108b2208400080d7008e0e6c20d83b5072e02d2023c0d7002211640008015104200dc324803500be2dc4023405f89061054270404780221164309862b066e09643138553029e004c01180170856201402f87fd030e0c0c023405f8ece1fec2908032808f14ac1c28187004e16cc280819880870fac1c98931075601ec072814b0ccd00ce1c985df05b20ffc26e87210e3e1adc337893116de0eac03d80e5037e00660cf81a10ccd005e00884590c26005c31385a90972121c41c401780221164309862b00be1fac0008015002211644108613029e189c00985a9002e0a6c0a9810d021e044c22384b50d8e0e442ea839f07ca00dc01a85df0c9201dc19b8805013e130400c822d0f9d006600a8609046e0ea434a401783e6140a008c01910a2011c23183a104de18bc1bf808b002e017c008804300ce029c13d805f0c5e054c086891707760d7c01981c4814f12d43a2811301ed010e428804704de118c20d80890e890046045801700221fac41c810f0f2500e60218152802f022c000801500322144023826f0c2a175c23183a112ee0dfc00b8039002212f425c841b081a11d41e9829b0b6e029c29585aa814f00542d2850902e6192440487fd0fca20143e78521075229ba045c851008e0e841bf8011014d019e087806704ba02ba023c011008e0d1c1bf808b014f14ac2da408b8002005400c8039006e011c1a38363006a192405380d70c5e09ec011837f03fe07cc019808b06be107c17940a78c5e09ec009801904d61f9412c837f002201dc06287fd0a5616d406388390d4e029a063c2d90032148400980770002005420180b10ece1fec01185df0022179c2cc805f02a6043c3f487cf046e0b9c1d380c90e8e1d240b48167072a231c36088af020205f2062c62f04f6004c03b801904d61f941bf80110a5216ac2da85890116104c053c019100a0004201837f0022027c25c83df08ea0dac3e780a38752080c11b8a66813f00542f3811d0fd60dac3e7809581260ea410182371201022e1bf83310c3d011e00886110c5214ac023405387fe22bc49e8108808f00442c0887d0b5a07640e1826b02d900e600888210ace1334292846708c60d8c02388aa8023004441081f506c500460008011070a014c23183fd083200e425a80a70399014e00883850002005400c85990c922564029853503b9014e0008015006a19243b387fb006e130428985df0046179c29c86110c4e18a422483370cb2027c2018053100a104c03b862904b2189c2248385000200541b08535107216ac07f85770916047c04582f7023a13d439587250d8a1a8445780ef049a2ea4017802b005a17340a4828d0e59014e03b86090ece1fec26085df0bce0e4c4fa86ef0dea22b445b8205012a02640698052812b0e4c30482df05c2028c04a409f81ae027c1818186813f107c1b081f31072122c14140998ece1fec26085130bbe0c8c26c803b82d20af200bc54104dd004600c800100220d1c2b58017006a09bc2ec837f03ba0d8c317827b007616c42cb804100860264421840d013d026600c8001016a106c0a984288077063c47a40178032000400a8011068e15ac1bf83630c5e0c041d28649006e1ff4011827b002e0f1c01d82f306be00cc25d83808077109404f40178ad6000400a83630c5e0cdc304865904f6008c3b387fb0bc225dc1bf85e7100a005c14d809f007612e424583d5107216c42cb84f103ca08c43e78203046e026201dc00106c6189c2ec862f04f60774254831d021e00ea04fc37f0ad600041b1861f096a044c01dc8390c3a054a00bc1b11009004600080150e720cfc29c85610c220e8401b85df006a19243fd87670ffa0b641ff80230c4e18a42248259066e1964074860900e601dc03d80d7018a20141e5803b0752080c04f81f30b0a1c5c390871f0e3616c436086b706e200440a48321002e06bc1a640c58c120b6426083930c422a2c1d581670aba0af437780a390ea014e23e84328077140c20a80a2806f192440440198032158430888a4802f080c14582750642031416c86090382005c01b814900a611541a6401785b201ec33180ed002e115401d40c585b218240d7855d029200ec03d80170cc5027e16c84c107fe2d3c0eb8ab502ce06bc2ae82750d861bcc09c86668133130445e8b3d0e8e1d240b488ad115e24f41ca82bd0011025616c82df05c20b2a023c3850a5220a201dc24515ae06740654019907609cc18783468003183c00089b5003215ac01d883c80330c54000c00104be006401d83468033)))) (q (q (ReplayFast.packedGroup 6 0x20b43a98673011e1d2445787471196177c3b38449017e2ea40d08539024a0b44093857d001900ce1a480e500ee004a004c3d90012107c01381a70012107c0008011009a14740d4855b069200d404385df0ff61d9c3e7806910f20964135833702be080c402839307d600cc2608303014a189c09a80c5030e12d425b8379027a140c43f80dd0a72151400a81450baa09f40ed81e307c20594103851100e21c5c390871f011a231c45686b70cde089430680cb02ee199c1708042818b13041f58393040614742ad85df0dfa1bfc457893d0d1a0a3c06584d9134e183417081408067002420f834901ea00cc00a8101024a140c05f84b6806700d41a4800910f209ac0af880507d60004008804d0a3a06a42ad80870bbe04dc0c381150dfa12fc49e833880130004008804d0352156c01a80870ffa002403e87f507fe0be456c40098ffa0004008804d0a3a06a42ad8349001200d43fd87670f9e21e412c815304d60cdc0638805018a03d40198115027a04dc00a8125017e04b4313411581ea285408a81010a060ba4024411581ea052428681e3055500ce1c983ff05b212fc06988c9089e059401940c780220d240788063082a04cc0b7814b08ce079c03c888f0229031606382170761002601a8087035200042ef87fb0ece06c4077807d07d60d24008819d009a156c28e80090c0a1ff43a382c1030e03140d7801514fa04ea0d8c035010e06a400085df0ff61d9c1a48011009a156c28e819d00121ff420f887904d6057c40283eb0c0a1d1c1608187035e12dc31384b50a060d4c0d28545002a051407a81db03c6012c0b283e0835f0044026851d0692021c05f827701ea049400a41878726009c20f847515520f3417b808d0ae612ac34d415f81e2018c0b7814b03ce01e415581170ae500262ef815f0e9222bc49e800882ff05fc0c340878bd617b41e5406980d2021c1dc41ab86f20692062c0ef002a052c06281010347042402440d581aa2c2455041a18ea61d2433988af016e0ebc046899a82670d24031816f096e04cc0a5419d8692004e009818d82a618aa039c17709910006000880900e609cc439815101b20044322886e80e701cc000880915fe23b2039c19d00be000440480a90b3201cc37c867304e60d2400e8629136a1f740c6845b086e23b43f788530bba01fc078879110ba08dc1ac407380022024139819d0b3202a402f83490c5226d40c6844908b610dc42988ed0fde01cc2ee813101e22172083c569020d0676326886e833708dc2f683f701261814391822082a30544549419983f603620cac13502ad062e00a8149021e19a42a641898bba052407d84d2830f042c11541818cce21d43068ad682f703dc0a4416b881a05aa002c005006905be03180f10029057603180f10525053610180ce81b3043c0868048819b029c3c082350ef902a605480f5069203dc0a48015021e04342b48049019a26d4452843516cd03362b583830b6102a613980a881830c4c18b834e8153053430988a5015203040fe82c9058a044429480d90b660c6c05c80cc81b316242808a00819b0e242d4894b009102a605480d9018205740c080cd01c60122066c1fd06ce044445040a9829a184c3158435086e18a419e80d90182057429480110a0e16242d0811f0e86108c3ad80a905ea03320a6c0c1029a0d1c1bd856b02dd0536308869081b32a6406c846b043603642358a991725036654c8b2d107618ba060c17b0c2607f41398023114a228447682c50182044406c869d017205320bec143059105ee43d834704e615ac378816f8a56229a0b6c4170605027e04f813a82d70e640d5896882c30e4c0b0415b88ea052a09dc0150276052a059c55b156a1c7c35482d90a32100417c8a5b02b602cc186415b8ab6031a0acc8391591037e06f815882af037c239415581be055a06ec0df01b9004e2348012828f051c00941438286004a0a9c27b0025053e13880128107020c0094087810e004a0a6c631055d005631c8014829718f400a41498c7600520a2c63f002904de2468014824b163400a412185460052087c29f0029043614e801482170a9c00a410985520052081c48f002904062c8801481ff162c00a40fb8b06005207bc587002903d62fb801481e317e400a40ef8bf60052048cb43012103b628a82468007000c15940e79462062a072c3ff03d5038e0ff827881b3099412940d38bc62a2a003c5f1000d033e1fb81028063110c018409588a20252065c5e316dd03261ce815a818f0fa4420408183fe0202062c41f08fd02e629582ec816b07fc07340a7847208dc3e740a58982112413640a38022013204fc48500290006158864f0ca20004437409580ee04ac077408b809e0c42036c64f0099019e012843e80c7122400a405f8c8e0042023c0fb0b5500f62c481e30a0d00e6204853f01621cec1f28868806f12d41bc8346802f148407a40118002004430984968017136c00582328003000400a801108b220843098345008e005c241839f088e00dc30083db0156134c3f4403788b2120c309839f088e02c40a780130bce0cf402f803d07ca10342098037006a07c43248077046e00e202fc0b10026179c086815b02a600dc01a81f100c619242018077046e104c01cc1eb0ff9005e02380b10022184c22c814f002618ac00080150bce017c01a86490806) (q (ReplayFast.packedGroup 6 0xe031804d0692000c01a804f01de0e7401c800d00e202d40d1404f80c6019c0348305004e1e04004804d0692000c01a805b066e09643e780cd009e2014042806a809f17a400085df0812144c3028747118e291c3a4893d0ea619cc4658203098204ac3fd8767012605341f8819b0176074c03a81770dca195c015804f00a21b4c036844d08a60b8c04c406d8ea21c4c3a4893d0ea61adc350812b08121d9c00080eb094210c411f8099037a1574539406b869214d4078839912c2177444486250a96052400a85ad023220e2001c04d00c600040338069060a009c3c0800908120d240958535074a114403b800301de0034035880508460c0c098811f168a1bcc1b880490e221284084815a80d7003407783490052012405a87ef0cd1000e3c0807708a217a4289812b0812177c3fd87670f9e0334094860512761d1c3a987490ea21d3c16f82e1119619cc4578713017a023c1d7844b0b9a01ac32d86dd02ce05dc001406b8cf21c2400f848100a21282013c04d004e01ac03c80b900fe0d245ab804300de0aaa035c063004e0134034800900da01ac077809d00f901ae034800900c60134036803508a2026c43c833704b2021c00085df0ff61d9c03387cf011a025c40280a10aba1564035816702d206dc26b887502c21a7c075406b809a0d24000800900ce01a403187670ff6021c43c8337013601b401a87cf011a025c40280a10aa6189c2ac855d0726080c26080270a6a177c03586ef0dea22b445b860d06461b8c1708073117101ae2ac855d0406114428984c10bbe04c40b0807b05a601ac1b8837b02ae10ac14886670e62067c0bb85790d061aec392870f09ee128415b83c9044902861c98451004e14d405780458982144c06982e105be080c2ef89a70e2e0114456860d0159025e1a480270a6a03c405080970222044c0a540979072037c0208286811b018c43c83370f9e080c01a809700d20024228809b0002144c04380270bbe1fec3b38067023a028440280a50aba156424f808d02ce05a426b828102c21bf43778a370d8208540c0408d8726080c22880010a2613042ef87fb0ece01fc061808d134a1bf436d868d050218341708667033e05dc0b140a5804e14d405280af82ca14bc0cb81f30309029608e89a70e2e1c7c24f82c10cde28dc07c89ea8143009c20b8aaa80db009c02680890142107454e8ad512b201b204bc00900c6026c43c83370692021c01387fb0ece01a40338001074a025c3e783cb01de02761e3830301c602742bd8704812f177c28986050e9211441d28747004e14d410180a5012e154c2ae85590c4e0a0416984d705c201ac1bd8157085602b60398666812f177c28986050ea21c4c3a4893d0e8e232c46384c1004e02c44d384d902ca059c0b482d3032e196c03581730d1e0dc427c8221012e0f2425040a58406177c28986050e9224f43a388c7004e14d409780a5134e05940b38169032e22e40b9828904390296097812308a20e943a487470aa615742ac862705020b4c26b82e100d60dec0ab842b0e5a199c0bc84c88137009c1fd83ef006a2d7c402407981ea0b941b5800d02122b82012c0cd001a0092038c349031101be08b8111018501b605a80de80d70cbc0b6832a80d30024031864d0065009607782e506d600940d1406780ce008c02640678c9a0022031c6510011016e3148a9912b1015659c8629032a18aa021c0f502f500e6406856112b2134c46f40338cb20d24406818d08e218a2004c00904e6054406c8349058e00cc0a284a70c5500de3148b390a8a0692019c2c7058a04fc36f401781ce1b82004c009002201b2007c5df002d002e07b852b0b650026004834904de118c1ce87150191002600580ef06920044004806302de052c0f3800f0c4e205404d400f801603bc1a4800902de2c6c05f4009800206a4004800b033a00d4008804d0a3a156c1a4878100ee03bc402800d0066189c01b87fd001e052c00a8109102a01242968183070e0c6425c400f801a03bc0008475026e0124012838700720c0c3f785dd00d601bc57b800e80731fa402d808d00de059451b8b150ee500de05980f303062312019c8050bd61e04008804d0a3a0d240778449017e04c437782c1119600cc00a85770a960db42ee806f045d00ce224800d072617ac28e855b080611d409b84a3146e2aa4024808d05ee1fa426080b301a61ff4169806680530424056400d81de05fa005c029001a00240d4800106920044231826f026a002c20c803300c605740dd81ac80671064008804d0a3a0d2413786ad08c61f3c3c085df100a03f419b8203019e09f401981450a8a00da019c137015e0374495400b80020044026851d0692003413785530d5a118c01487cf0bda002406687810352177c3fd87670ffa00e40b5870b100a1d1c3a488e7066e024c49e8203019e09f40058475028a052c2bb8b2901e9002e1608093079a0f442e4800b09b20a241848307005607bc09380548053003401483490319003601a8011009a067400080090f0201dc28e80cd0f9e17b44168749115e06a42ad8403127a297417082df0ea619cc0478747058200441a480330ffa177c006880501260e4c370865d016e11d40738449023a14e431381ab097100361a487cf01e2018c209816f0296079c00680fd00f212da006c06301e201dc20185ed0a3a) (ReplayFast.packedGroup 5 0x191402680110c8e0006033800101ea000c0048349136a09cc05481c9006e062a003c2030512139a000c349000609cc0008009000e003c0058018801f0d244528561004200942048349114a158428985df04e600742a989b503fa228416280d9021a01640c2819313ba05940258237166e1f440078034804b17a4139801d069226d422488a50aa62ce43c1875f00ae1df44ea834701e22d9401a843b04121e340e88165072601143bf402184e607f445082c5028e036200cc08311d9001e001827300420064003402180420b1406d82c68043043c08380d8803719340264019800600241a48273001723a402a40078286053c163819902f9000e004864d0012018c0018007009a03dc29580f50692010c00a81191072002c2d68b31071a01744ac804105ca10d407e82aa800f018c000806700d2000c3fe80070f02002429085df001e00d400c84270d550066026806300020024033806900061ff429080190aa6177c0038781001e00d41a4862708d6222407d804700b609ac0788149002a04640e38085071a0d44447401980c60004033806900061ff400380090a4210142f483490bbe1e04007803509820c043fd8021100a109c17c833b05ae256431388890a72006438b871f0582232c354837506aa006c0ea80ed012100861a4805b04d617a43c08019127a1d2438580cd005202140558891122e040c06e4019934e059447a400f89822c7c16c86f90dea1a8445b8b4f09b206dc0da8094800f0134004806300060d24003804301ea14ac07b8015023220e400585ad16620e344ac8021086a1a7407e888e800f0134004806300061ff400080670692009401a805b011209ac1ce8341100a001c2a9862708d6222407d8047041a0bc40c781910b620e3401f806105861c144478144800f022419b8259010e101429085df0ff61d9c2378717127a232c3a48375001e05cc00387cf01de2302003c8cb06ea0b0436084c105f20b5c1018007042e084c1e783d10b8a12741228a2505ba0062012c063010e000c3fe806900ce002400083a510f200943e783cb078e108406a4025866e09643fd80010ece114402986d90e4a0b6426084050a42177c10180250aba1564074807b004e00ec04c866700e61c5a013c395027218342e7402585b211442608ab501a61c5c390871f0e3617141ca86c10d6e19bc1fc807b004e00641258245004a038406881d302ce06f4045866c804f00bc1b9834c804b06fc070824a800700243268063009a009c3c08003004a013407b80f50a6a0d240218081002a09f408c8475107201240ac85ad021604840f1803d12b21f3c3f2850b0182080c4028a670069))) (q (ReplayFast.packedGroup 4 0x5d40478016803700bc028803d00aa00940144013801a004a00ac03b001a06a2009c03b008e00bc02880070b3200040258031006e03bc01e83468023004c006c64d000f00ec40680110076001c3c080a7008e002440680210036003400c804502aa007401c8043009e01240ab8109086a10ec08d4007814600ec001880d008e1e040118009006a00cc01c801d00a201dc09584030bd21d9c3fd8021003218a4013803f009e096419b82d302ae0ecc49d84350dde1be428d80150296231c33986a10ffa03fc05e8095016a0124016802b0212007c3e7867b000d00ce01d8032804700ec011880c80970144137404780be013201ec003068a027a00bc393002d009601283468037020c0224003808e012c00180f500a2234c02a401380a2004a001c01b000500be028802f0209006e023803d0035012e00c804a809b1914026403180a61f3a010c02100990006018800080ab0924000405380ca0002028c4430001013e3b280008097190c0004047899a0002022c7e70001010e4618000808313b4000403f964e000201ec849000100ee48a80008073208400040378ac60002017c56f000100a62758000804f13bc0004025899e0002010c531000100762b38000803305c4000400f8a660002005c8d50001002647b80008007191405140018002) (q (ReplayFast.packedGroup 2 0xf400d887f001e0bbc0204001800600ec00385170b3217a43c08047001a004400980350806178441680770e9222bc028802f000200f443f8025006e2ccc3134001800600ec00385e90a2e1e040098035105a239c00a8011080601dc3a4800d008e000419b828f115e1d4c33987470582178407780f10f9e) (ReplayFast.packedGroup 1 0x2c0048001000a194406b40018076011c3c080070b32000405380ef003200243268051005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h60 h64 h73 h84 h90 h92 h122 h126
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4069,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1228,Z2238,(R u121 Z3041 121)⟩,⟨(R u73 Z470 73),Z1555,Z2408,Z3375⟩,⟨(R u7 Z713 7),(R (R Z1814 u67 67) u97 97),Z2639,Z3721⟩,⟨(R u84 Z950 84),Z2052,Z2833,Z3945⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4103,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1365,(R Z2270 u124 124),(R u126 Z3193 126)⟩,⟨Z525,Z1592,Z2457,Z3458⟩,⟨Z761,Z1855,(R u60 Z2661 60),Z3783⟩,⟨Z1032,(R u121 (R u73 Z2106 73) 121),Z2888,Z3966⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4121,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1463,(R u101 Z2317 101),(R Z3262 u128 128)⟩,⟨Z583,Z1634,(R u57 Z2490 57),Z3589⟩,⟨Z795,(R u101 Z1895 101),(R u37 Z2716 37),Z3840⟩,⟨Z1102,(R Z2166 u122 122),(R u57 Z2921 57),Z4007⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4143,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1514,Z2366,Z3324⟩,⟨Z657,Z1732,Z2567,Z3663⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),(R u126 Z2781 126),Z3897⟩,⟨(R u71 Z1171 71),Z2221,(R u60 (R u57 Z2949 57) 60),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u60 Z2242 60),(R u57 Z3118 57)⟩,⟨(R u90 Z482 90),Z1565,Z2414,Z3386⟩,⟨(R u7 Z723 7),Z1822,Z2644,Z3752⟩,⟨(R u84 Z999 84),Z2056,Z2839,Z3950⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4107,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1388 u89 89) u92 92),(R Z2275 u124 124),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨(R u73 Z532 73),Z1598,Z2468,Z3485⟩,⟨Z770,Z1866,Z2679,Z3791⟩,⟨(R (R Z1075 u69 69) u81 81),Z2126,Z2901,Z3971⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4125,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1471,Z2329,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R Z596 u92 92),(R (R Z1658 u92 92) u128 128),(R u57 Z2503 57),Z3614⟩,⟨Z799,Z1905,(R u101 Z2736 101),Z3859⟩,⟨Z1126,Z2188,(R u57 Z2926 57),Z4011⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4149,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u90 Z1532 90),(R u126 Z2371 126),Z3331⟩,⟨Z675,Z1750,(R Z2588 u122 122),Z3674⟩,⟨Z883,(R u101 (R u71 Z1988 71) 101),Z2791,Z3915⟩,⟨Z1182,Z2225,(R u60 (R u57 Z3001 57) 60),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1341,Z2253,(R u126 (R u121 Z3136 121) 126)⟩,⟨Z500,Z1581,Z2424,Z3427⟩,⟨(R u71 Z739 71),Z1844,Z2648,Z3760⟩,⟨(R u84 Z1012 84),Z2064,Z2850,Z3954⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4113,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1393 u89 89),(R u37 Z2291 37),Z3211⟩,⟨Z546,Z1606,Z2476,Z3505⟩,⟨Z775,(R u37 Z1873 37),(R u84 Z2686 84),Z3820⟩,⟨Z1088,Z2141,(R Z2909 u128 128),Z3975⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4133,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1476,Z2342,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z602,(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3620⟩,⟨Z804,(R u101 Z1933 101),Z2748,Z3863⟩,⟨(R u7 Z1141 7),Z2195,(R u121 Z2935 121),Z4038⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z4157,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R u90 Z1538 90),(R u126 Z2375 126),Z3338⟩,⟨Z681,(R (R Z1761 u66 66) u97 97),Z2594,Z3708⟩,⟨(R u90 (R u84 Z905 84) 90),Z2011,(R u126 Z2797 126),Z3927⟩,⟨(R u84 Z1213 84),Z2230,(R u57 Z3013 57),Z4058⟩⟩⟩,⟨⟨⟨⟨Z156,Z4091,Z156,Z156⟩,Z1355,Z2260,(R u121 Z3143 121)⟩,⟨(R Z519 u9 9),Z1585,Z2434,Z3437⟩,⟨(R u71 Z751 71),Z1850,Z2653,Z3776⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2093 121),Z2859,Z3961⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4117,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u60 Z1413 60),(R u101 Z2310 101),(R Z3258 u128 128)⟩,⟨Z570,(R u64 Z1619 64),(R Z2485 u128 128),Z3572⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),Z2700,Z3825⟩,⟨Z1097,Z2156,(R u57 Z2916 57),Z4001⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4139,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1500,(R u126 Z2358 126),Z3318⟩,⟨Z635,Z1726,Z2562,Z3653⟩,⟨Z808,(R u101 Z1938 101),Z2760,Z3875⟩,⟨(R u71 Z1158 71),Z2217,(R u121 Z2940 121),Z4042⟩⟩,⟨⟨Z455,(R u126 (R u90 Z1544 90) 126),Z2386,Z3352⟩,⟨Z691,Z1773,Z2618,Z3715⟩,⟨Z935,Z2048,Z2807,Z3939⟩,⟨(R u84 Z1221 84),Z2234,(R u121 Z3037 121),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4070,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 Z1248 57),(R u60 Z2239 60),(R Z3050 u124 124)⟩,⟨(R u90 (R u73 Z472 73) 90),Z1558,Z2409,Z3382⟩,⟨(R u7 Z716 7),(R (R Z1817 u67 67) u97 97),Z2641,Z3722⟩,⟨(R u84 Z952 84),Z2053,Z2834,Z3946⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,Z1366,(R Z2272 u124 124),(R u126 Z3194 126)⟩,⟨Z526,Z1594,Z2462,Z3477⟩,⟨Z762,Z1858,(R u60 Z2664 60),Z3784⟩,⟨(R Z1046 u5 5),(R u121 (R u73 Z2109 73) 121),Z2889,Z3968⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1468,(R u101 Z2320 101),Z3263⟩,⟨(R Z593 u92 92),Z1635,(R u57 Z2493 57),Z3593⟩,⟨Z796,(R u101 Z1896 101),Z2722,Z3841⟩,⟨Z1104,(R Z2167 u122 122),(R u57 Z2922 57),Z4008⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4146,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1527 90),(R u126 Z2367 126),Z3325⟩,⟨Z658,Z1734,Z2573,Z3665⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),(R u126 Z2784 126),Z3901⟩,⟨(R u71 Z1172 71),Z2222,(R u57 Z2954 57),Z4049⟩⟩⟩,⟨⟨⟨⟨Z61,Z4074,Z61,Z61⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u60 Z2243 60),(R u57 Z3123 57)⟩,⟨(R u90 Z485 90),Z1566,Z2415,Z3388⟩,⟨(R u7 Z725 7),Z1839,Z2645,Z3754⟩,⟨(R u84 Z1000 84),Z2057,Z2841,Z3951⟩⟩,⟨⟨⟨Z261,Z4108,Z261,Z261⟩,(R (R Z1389 u89 89) u92 92),Z2276,(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨(R u73 Z535 73),Z1600,Z2470,Z3495⟩,⟨Z771,Z1867,(R u84 Z2680 84),Z3792⟩,⟨Z1076,Z2138,(R Z2906 u128 128),Z3972⟩⟩,⟨⟨⟨Z334,Z4130,Z334,Z334⟩,Z1472,Z2330,(R u64 Z3274 64)⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1666 1) 37),(R u57 Z2506 57),Z3615⟩,⟨Z801,(R u37 Z1910 37),(R u101 Z2738 101),Z3860⟩,⟨Z1129,Z2191,(R u57 Z2927 57),Z4013⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4152,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u126 (R u90 Z1533 90) 126),(R u126 Z2372 126),Z3333⟩,⟨Z676,Z1752,(R Z2589 u122 122),Z3689⟩,⟨(R (R Z885 u20 20) u26 26),(R u101 (R u71 Z1997 71) 101),(R u126 Z2793 126),Z3921⟩,⟨Z1184,(R u60 Z2226 60),(R u60 (R u57 Z3002 57) 60),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1346,Z2254,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z503,Z1582,Z2427,Z3432⟩,⟨(R u71 Z740 71),Z1845,(R u60 Z2649 60),Z3762⟩,⟨(R (R u84 Z1017 84) u92 92),(R u57 Z2067 57),Z2855,Z3955⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4114,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1400,Z2299,Z3231⟩,⟨Z548,(R u64 Z1610 64),Z2479,Z3506⟩,⟨Z777,(R u37 Z1876 37),(R u84 Z2689 84),Z3821⟩,⟨Z1089,Z2143,(R Z2910 u128 128),Z3976⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4134,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1495 u89 89),Z2344,(R u64 Z3284 64)⟩,⟨Z609,Z1712,(R (R Z2537 u81 81) u97 97),Z3632⟩,⟨Z805,(R u101 Z1934 101),Z2753,Z3864⟩,⟨(R u7 Z1146 7),Z2201,(R u121 Z2936 121),Z4039⟩⟩,⟨⟨⟨Z440,Z4158,Z440,Z440⟩,(R u126 (R u90 Z1539 90) 126),Z2377,Z3339⟩,⟨Z686,(R (R Z1762 u66 66) u97 97),Z2604,Z3710⟩,⟨Z917,Z2022,(R u126 Z2799 126),Z3929⟩,⟨(R u84 Z1215 84),(R u60 Z2231 60),(R u57 Z3014 57),Z4059⟩⟩⟩,⟨⟨⟨⟨Z159,Z4093,Z159,Z159⟩,Z1362,Z2262,(R u121 Z3144 121)⟩,⟨(R u73 Z520 73),Z1586,Z2435,Z3439⟩,⟨Z754,Z1851,(R u60 Z2655 60),Z3778⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 Z2096 121),Z2862,Z3963⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4118,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1447,(R u101 Z2311 101),(R Z3259 u128 128)⟩,⟨Z571,(R u64 Z1624 64),(R Z2486 u128 128),Z3574⟩,⟨Z790,(R u101 Z1889 101),(R u37 Z2703 37),Z3830⟩,⟨Z1098,Z2158,(R u57 Z2917 57),Z4002⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4140,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1502,(R u126 Z2361 126),Z3319⟩,⟨(R u73 Z644 73),Z1727,Z2563,Z3656⟩,⟨Z809,(R u101 Z1939 101),Z2766,Z3881⟩,⟨(R u71 Z1163 71),Z2218,(R u121 Z2942 121),Z4043⟩⟩,⟨⟨Z458,(R u126 (R u90 Z1545 90) 126),Z2392,Z3353⟩,⟨Z694,Z1787,Z2619,Z3716⟩,⟨(R Z938 u20 20),Z2049,Z2811,Z3941⟩,⟨(R u84 Z1225 84),(R u60 Z2235 60),(R u121 Z3038 121),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4071,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u57 Z1253 57),(R u60 Z2240 60),(R u60 Z3076 60)⟩,⟨(R u90 (R u73 Z476 73) 90),Z1559,Z2411,Z3384⟩,⟨(R u7 Z720 7),Z1818,Z2642,Z3724⟩,⟨(R (R Z969 u67 67) u81 81),Z2054,Z2836,Z3948⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4105,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1367,(R Z2273 u124 124),(R u126 Z3204 126)⟩,⟨Z529,Z1595,Z2463,Z3479⟩,⟨Z764,Z1859,Z2674,Z3786⟩,⟨(R (R Z1070 u69 69) u81 81),Z2117,Z2892,Z3969⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1469,(R u101 Z2322 101),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z594,(R (R Z1654 u92 92) u128 128),(R u57 Z2497 57),Z3596⟩,⟨Z797,(R u101 Z1901 101),(R u101 Z2729 101),Z3854⟩,⟨Z1116,(R Z2168 u122 122),(R u57 Z2924 57),Z4009⟩⟩,⟨⟨⟨Z386,Z4147,Z386,Z386⟩,(R u126 Z1530 126),Z2368,Z3327⟩,⟨Z670,Z1735,Z2577,Z3666⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R u126 Z2788 126),Z3907⟩,⟨(R u71 Z1174 71),Z2223,Z2999,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2250,(R u57 Z3124 57)⟩,⟨Z493,Z1568,Z2418,Z3394⟩,⟨(R u71 Z733 71),Z1842,Z2646,Z3756⟩,⟨(R u84 Z1008 84),Z2059,Z2843,Z3952⟩⟩,⟨⟨⟨Z264,Z4109,Z264,Z264⟩,(R (R Z1390 u89 89) u92 92),(R u37 Z2278 37),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z538,Z1603,Z2472,Z3500⟩,⟨Z772,Z1869,(R u84 Z2683 84),Z3805⟩,⟨Z1080,Z2139,(R Z2907 u128 128),Z3973⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4131,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1473,Z2333,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3616⟩,⟨Z802,Z1931,(R u101 Z2740 101),Z3861⟩,⟨(R u7 Z1132 7),Z2193,(R u57 Z2928 57),Z4016⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4153,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u126 Z1535 126),Z2373,Z3336⟩,⟨Z677,Z1755,(R Z2592 u122 122),Z3696⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 (R u71 Z1999 71) 101),(R u126 Z2794 126),Z3923⟩,⟨Z1196,Z2227,(R u60 (R u57 Z3003 57) 60),Z4056⟩⟩⟩,⟨⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1347,Z2256,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z512,Z1583,Z2430,Z3433⟩,⟨(R u71 Z745 71),Z1846,Z2650,Z3763⟩,⟨(R (R u84 Z1018 84) u92 92),(R u57 Z2070 57),Z2856,Z3956⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4115,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u60 Z1401 60),(R u101 Z2304 101),Z3255⟩,⟨Z554,(R u64 Z1613 64),(R Z2482 u128 128),Z3524⟩,⟨Z785,(R u37 Z1879 37),(R u84 Z2692 84),Z3823⟩,⟨Z1094,Z2144,(R Z2911 u128 128),Z3979⟩⟩,⟨⟨⟨Z360,Z4135,Z360,Z360⟩,(R Z1496 u89 89),Z2347,(R u64 (R Z3288 u62 62) 64)⟩,⟨(R u73 Z626 73),Z1723,Z2541,Z3651⟩,⟨Z806,(R u101 Z1936 101),Z2754,Z3866⟩,⟨(R u7 Z1148 7),Z2203,(R u121 Z2937 121),Z4040⟩⟩,⟨⟨⟨Z451,Z4161,Z451,Z451⟩,(R u126 Z1541 126),Z2382,Z3341⟩,⟨Z688,(R (R Z1763 u66 66) u97 97),Z2615,Z3712⟩,⟨Z930,Z2029,Z2802,Z3931⟩,⟨Z1217,Z2232,(R u57 Z3015 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4095,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1363,Z2264,(R u121 Z3149 121)⟩,⟨(R u73 Z522 73),Z1588,(R u64 Z2443 64),Z3452⟩,⟨Z758,Z1852,(R u60 Z2658 60),Z3780⟩,⟨Z1025,(R u121 (R u73 Z2100 73) 121),(R u64 Z2867 64),Z3964⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4119,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1459,(R u101 Z2313 101),(R Z3260 u128 128)⟩,⟨Z572,(R u64 Z1625 64),(R Z2487 u128 128),Z3578⟩,⟨Z791,(R u101 Z1891 101),(R u37 Z2710 37),Z3833⟩,⟨Z1100,Z2161,(R u57 Z2918 57),Z4003⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4141,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1503,Z2362,Z3321⟩,⟨(R Z649 u69 69),Z1728,Z2564,Z3658⟩,⟨Z810,(R u101 Z1940 101),Z2772,Z3890⟩,⟨(R u71 Z1165 71),Z2219,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4044⟩⟩,⟨⟨(R u73 Z467 73),Z1553,Z2394,Z3357⟩,⟨Z700,Z1799,Z2632,Z3718⟩,⟨(R Z940 u20 20),Z2050,Z2813,Z3943⟩,⟨(R u84 Z1226 84),Z2236,(R u121 Z3039 121),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1331 90),Z2241,Z3105⟩,⟨(R u90 Z478 90),Z1564,Z2412,Z3385⟩,⟨(R u7 Z722 7),Z1819,Z2643,Z3733⟩,⟨(R u84 Z997 84),Z2055,Z2837,Z3949⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4106,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1384,(R Z2274 u124 124),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨(R u73 Z531 73),Z1597,Z2465,Z3483⟩,⟨Z769,Z1865,(R u84 Z2677 84),Z3789⟩,⟨(R (R Z1072 u69 69) u81 81),Z2122,Z2897,Z3970⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4124,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1470,Z2325,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R Z595 u92 92),(R (R Z1655 u92 92) u128 128),(R u57 Z2499 57),Z3613⟩,⟨Z798,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2732 101),Z3858⟩,⟨Z1124,Z2170,(R u57 Z2925 57),Z4010⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4148,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u90 Z1531 90),(R u126 Z2369 126),Z3328⟩,⟨Z673,Z1749,Z2583,Z3670⟩,⟨Z871,(R u37 (R u7 Z1974 7) 37),(R u126 Z2790 126),Z3909⟩,⟨(R u71 Z1175 71),Z2224,(R u60 (R u57 Z3000 57) 60),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2251,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z499,Z1580,Z2420,Z3424⟩,⟨(R u71 Z736 71),Z1843,Z2647,Z3759⟩,⟨(R u84 Z1009 84),Z2060,Z2847,Z3953⟩⟩,⟨⟨⟨Z267,Z4110,Z267,Z267⟩,(R (R Z1391 u89 89) u92 92),(R u37 Z2290 37),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨(R Z544 u67 67),Z1605,Z2474,Z3501⟩,⟨Z773,Z1870,Z2685,Z3818⟩,⟨Z1083,Z2140,Z2908,Z3974⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1475,Z2336,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3619⟩,⟨Z803,(R u101 Z1932 101),(R u101 Z2742 101),Z3862⟩,⟨(R u7 Z1135 7),Z2194,(R u57 Z2929 57),Z4035⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z4154,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R u126 Z1536 126),(R u126 Z2374 126),Z3337⟩,⟨Z678,(R (R Z1760 u66 66) u97 97),(R Z2593 u122 122),Z3707⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z2000 71) 101),(R u126 Z2796 126),Z3925⟩,⟨Z1198,(R u60 Z2229 60),(R u57 Z3012 57),Z4057⟩⟩⟩,⟨⟨⟨⟨Z154,Z4089,Z154,Z154⟩,Z1349,Z2258,(R u121 Z3142 121)⟩,⟨(R Z515 u9 9),Z1584,Z2432,Z3434⟩,⟨(R u71 Z748 71),Z1849,(R u60 Z2652 60),Z3775⟩,⟨(R (R u84 Z1020 84) u92 92),(R u57 Z2076 57),Z2858,Z3959⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u60 Z1404 60),(R u101 Z2307 101),Z3257⟩,⟨Z569,(R u64 Z1616 64),(R Z2484 u128 128),Z3534⟩,⟨Z787,(R u37 Z1880 37),(R Z2694 u124 124),Z3824⟩,⟨Z1095,Z2148,(R u57 Z2915 57),Z4000⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4136,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1498 u89 89),Z2356,Z3317⟩,⟨Z628,Z1724,Z2560,Z3652⟩,⟨Z807,(R u101 Z1937 101),Z2757,Z3868⟩,⟨(R u7 Z1149 7),Z2205,(R u121 Z2939 121),Z4041⟩⟩,⟨⟨⟨Z453,Z4164,Z453,Z453⟩,(R u126 Z1542 126),Z2385,Z3351⟩,⟨Z690,Z1765,Z2616,Z3713⟩,⟨Z932,Z2035,Z2806,Z3937⟩,⟨(R u84 Z1219 84),(R u60 Z2233 60),(R u121 Z3036 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z4101,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1364,Z2267,(R u121 Z3150 121)⟩,⟨(R u73 Z523 73),Z1589,(R u64 Z2445 64),Z3454⟩,⟨Z759,Z1853,Z2659,Z3782⟩,⟨Z1028,(R u121 Z2102 121),Z2886,Z3965⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4120,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1461,(R u101 Z2316 101),(R Z3261 u128 128)⟩,⟨Z581,Z1627,Z2488,Z3579⟩,⟨Z794,(R u101 Z1892 101),(R u37 Z2712 37),Z3835⟩,⟨Z1101,(R Z2164 u122 122),(R u57 Z2920 57),Z4005⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4142,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1508,(R u126 Z2365 126),Z3322⟩,⟨Z652,Z1729,Z2565,Z3661⟩,⟨(R u1 Z814 1),Z1957,Z2780,Z3895⟩,⟨(R u71 Z1169 71),Z2220,(R u60 (R u57 Z2948 57) 60),Z4045⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1554,Z2406,Z3359⟩,⟨Z705,(R (R Z1813 u67 67) u97 97),Z2633,Z3719⟩,⟨(R u84 Z948 84),Z2051,Z2830,Z3944⟩,⟨(R u84 Z1227 84),(R u60 Z2237 60),(R u121 Z3040 121),Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
