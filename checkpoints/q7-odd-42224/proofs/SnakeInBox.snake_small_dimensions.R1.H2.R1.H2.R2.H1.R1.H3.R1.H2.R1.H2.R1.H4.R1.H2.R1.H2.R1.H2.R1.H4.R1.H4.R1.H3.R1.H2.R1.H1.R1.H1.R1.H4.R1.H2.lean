import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2475757 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902597) (lf 17047347326) (lf 29139809902597) (lf 29139809902597)) (lf 55531042021381) (lf 57731273252903)) (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 1712333) (lf 15906676909)) (node (node (lf 117108525703317) (lf 10469629980) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 122610110881991) (lf 1040503)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 14295867549) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 774711505958748292) (lf 126459138850916) (lf 774711505958748292) (lf 774711505958748292)) (lf 1630279) (lf 7047274569)) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (lf 59926672416805) (lf 1958095) (lf 17114718383)) (node (node (lf 47832447049751) (lf 11274936360) (lf 47832447049751) (lf 47832447049751)) (lf 33538661720085) (lf 53332287348809) (lf 206716105719896)) (node (node (lf 10805829783) (lf 1597504) (lf 10805829783) (lf 10805829783)) (lf 103916399599773) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 99135164195684672269221896) (lf 15638012073)) (node (node (lf 11879587985) (lf 15033491552) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 6107603027) (lf 129757943038128)) (node (node (lf 1253401) (lf 13892943916) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 119311441764553) (lf 16846119099)) (node (node (lf 53328528744465) (lf 14228676692) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 6778806307) (lf 3244315))) (node (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 9224444023324234498218)) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 12544182333624451366932) (lf 2056439)) (node (node (lf 7969714099905612644488) (lf 14362001460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550600218) (lf 14967070931) (lf 1148555360443678910)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 13134568226422340206660) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 112713432342661) (lf 108203214782563847118569510)) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (lf 58827831894059) (lf 15906480325) (lf 139104127590605)) (node (node (lf 954848893111279762) (lf 123155772080156) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187603) (lf 122609976533143) (lf 7986798679)) (node (node (lf 10478020867438799962132) (lf 13087752250) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723570860085) (lf 1135030266031145116) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 139653412798566) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 98531217821735768159698950) (lf 7047258153)) (node (node (lf 1140957193) (lf 1105987) (lf 1140957193) (lf 1140957193)) (lf 103915728511147) (lf 12396644407632502292496) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 123156577386536) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 5973401625) (lf 8389615675)) (node (node (lf 12819095707) (lf 14227767360) (lf 12819095707) (lf 12819095707)) (lf 103916332482716) (lf 9371954918371161129118) (lf 3293455))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 114912455614661) (lf 8255283307)) (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 14430150867) (lf 1007715)) (node (node (lf 48929945346057) (lf 125355869110316) (lf 48929945346057) (lf 48929945346057)) (lf 9076653869361651925158) (lf 119311441666201) (lf 1711436586065690684)) (node (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 15772459235) (lf 3359011))) (node (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335497) (lf 1925325) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 126454038577176) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 14295916693) (lf 2056419)) (node (node (lf 7969822190145161560200) (lf 16912449588) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 16980386011) (lf 9408965512754617893054)) (node (node (lf 15235113123) (lf 14227767375) (lf 15235113123) (lf 15235113123)) (lf 811075) (lf 13134568226422339960868) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 125358687682646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125908377247941) (lf 8781695141208057757862)) (node (node (lf 385055) (lf 10200743943) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 10537312397) (lf 116560715481146) (lf 10537312397) (lf 10537312397)) (lf 68723839311925) (lf 53332690034775) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 8486466157489704943750) (lf 128108608659657)) (node (node (lf 3288604689) (lf 647175) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 14027432081) (lf 16040927441)) (node (node (lf 118208171548823) (lf 139649252048936) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 5973385289) (lf 17114833147)) (node (node (lf 14966841503) (lf 15435874368) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 15101321425) (lf 3227927))) (node (node (node (lf 40134925950981) (lf 3408231) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707295297670) (lf 114912455598217) (lf 16040960235)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 14430134419) (lf 811059)) (node (node (lf 10330573015638421438472) (lf 12214255668) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9076653868811560468630) (lf 123709622395033) (lf 1139548161054703804)) (node (node (lf 123705863905425) (lf 16913031292) (lf 123705863905425) (lf 123705863905425)) (lf 1144019320927797406) (lf 15772442787) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3539315) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289445) (lf 1925315) (lf 15906726117)) (node (node (lf 29139004465157) (lf 94568469331996) (lf 29139004465157) (lf 29139004465157)) (lf 97318524526761) (lf 9002984002601856041108) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 13087719478) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029098) (lf 16980336797) (lf 1040449)) (node (node (lf 29139809902627) (lf 15033172047) (lf 29139809902627) (lf 29139809902627)) (lf 1859779) (lf 134705543946405) (lf 3473719)))) (node (node (node (node (lf 872488965) (lf 3539273) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 125359358771296) (lf 95119098552453) (lf 95119098552453)) (lf 7822338331541218279556) (lf 1908841)) (node (node (lf 1433745) (lf 11275395112) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 909391) (lf 17114718443)) (node (node (lf 30238650343447) (lf 102265856147496) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 53332287348821) (lf 16577650871)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 33538661785629) (lf 140202833862875) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 57729259986953) (lf 128108608430249)) (node (node (lf 14026940557) (lf 14228185172) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488486540) (lf 15101206673) (lf 130857723298000)) (node (node (lf 118209782210711) (lf 11543248940) (lf 118209782210711) (lf 118209782210711)) (lf 11437512780695877238806) (lf 53332287234073) (lf 17114816747)) (node (node (lf 35736342732825) (lf 13423370312) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148527) (lf 1013431976446263456) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128457) (lf 8560262138234951729288) (lf 16040943843)) (node (node (lf 7748434236364146507923) (lf 10201071640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 46734814781461) (lf 2056437)) (node (node (lf 88520954929289) (lf 13422362676) (lf 88520954929289) (lf 88520954929289)) (lf 12416516248) (lf 1827035) (lf 140204578824415)) (node (node (lf 2617548835) (lf 13893173320) (lf 2617548835) (lf 2617548835)) (lf 4362592305) (lf 59930162520133) (lf 3522857))) (node (node (node (lf 24740957888517) (lf 3424633) (lf 24740957888517) (lf 24740957888517)) (lf 8560081976655523119240) (lf 7315529805) (lf 130307900350637)) (node (node (lf 86321931657363) (lf 10469507100) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 103367511432038939215151174) (lf 16980549845)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 9224227823600260169882) (lf 16980385997) (lf 8389402689)) (node (node (lf 55528894275619) (lf 15436734566) (lf 55528894275619) (lf 55528894275619)) (lf 55531042054213) (lf 9003056068993060733092) (lf 3277119))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 117661971955796) (lf 55528894308389) (lf 55528894308389)) (lf 97926090784102505085681668) (lf 108203214782563847118798918)) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 15906513101) (lf 16980484301)) (node (node (lf 117108257235077) (lf 13892812828) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 122610110881943) (lf 974951)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 16980287645) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284316102818) (lf 138553766936676) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 56630687899719) (lf 7047274537)) (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (lf 90673421238059478307651620) (lf 1712209) (lf 140203773485287)) (node (node (lf 84022336846697872777953286) (lf 13892911144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136125476) (lf 6510288983) (lf 2056315)) (node (node (lf 12819112095) (lf 13422362688) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 99135754527523827993837576) (lf 1049465172316979368)) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 5704933395) (lf 974947)) (node (node (lf 18143619768341) (lf 116559775957036) (lf 18143619768341) (lf 18143619768341)) (lf 100617327796375) (lf 119311441764505) (lf 2072701)) (node (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866551) (lf 7181492323) (lf 3391773))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 1695949) (lf 1941613)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 1531270608053633044) (lf 2023651)) (node (node (lf 7969822190145161576596) (lf 15033172020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559987) (lf 16846151899) (lf 1148555360443547838)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (lf 565315) (lf 13134568226422340206628) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 138552693194836) (lf 55528357404677) (lf 55528357404677)) (lf 125908377215173) (lf 108203214782563297027211302)) (node (node (lf 918820095555379332) (lf 3441021) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082665643) (lf 13758931085) (lf 139104127590573)) (node (node (lf 954846693886673028) (lf 125354795368476) (lf 954846693886673028) (lf 954846693886673028)) (lf 3959873587) (lf 9076798002144061571270) (lf 7986798647)) (node (node (lf 10478020867438799912972) (lf 109963645616186) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 68723570860077) (lf 1135026967093543068) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 2214731785) (lf 1597575) (lf 2214731785) (lf 2214731785)) (lf 103915460059301) (lf 14027432137) (lf 9372022478413690945710)) (node (node (lf 100615582834835) (lf 125355600674856) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136010772) (lf 53332287332425) (lf 8523833403)) (node (node (lf 14966579355) (lf 14362001472) (lf 14966579355) (lf 14966579355)) (lf 138551150198940) (lf 9371950412022486253726) (lf 3326223))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 119311039013063) (lf 7449960547)) (node (node (lf 1543675923) (lf 17046683655) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 14698586323) (lf 1007699)) (node (node (lf 10330573015638421454868) (lf 126455380754476) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 9076653869361651925142) (lf 123709622493385) (lf 16980549869)) (node (node (lf 88521223381137) (lf 15302418532) (lf 88521223381137) (lf 88521223381137)) (lf 140200551833759) (lf 15369789603) (lf 3178789))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160359) (lf 1794255) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 26941055115281) (lf 117112149942421) (lf 2056403)) (node (node (lf 32437673631771) (lf 17046683700) (lf 32437673631771) (lf 32437673631771)) (lf 138001528610971) (lf 15101288605) (lf 1040509)) (node (node (lf 8338730055520019054755) (lf 14228774996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1614019) (lf 130307497681093) (lf 3522869)))) (node (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 126458199326806) (lf 95119098552483) (lf 95119098552483)) (lf 125907840311429) (lf 9076843046387410583718)) (node (node (lf 9961593105864873607174) (lf 10201653272) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 663631) (lf 1957999)) (node (node (lf 17044108140563) (lf 94569274638376) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 35738221912093) (lf 53332690001951) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 1646665) (lf 128108608659625)) (node (node (lf 5436088337) (lf 1105999) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 15101206729) (lf 16040927409)) (node (node (lf 118209782161559) (lf 11543150636) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 48933972287513) (lf 16980599019)) (node (node (lf 1318945) (lf 16912449600) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 15101321377) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 3457383) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 8560262142083443769540) (lf 15906726115)) (node (node (lf 10403094675) (lf 10200973336) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 88520954929301) (lf 12482723892) (lf 88520954929301) (lf 88520954929301)) (lf 101717107875993) (lf 1008925627905638600) (lf 2089087)) (node (node (lf 1008894837821505688) (lf 17046683715) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738356260913) (lf 8634112179769926238370) (lf 3375401))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447385737) (lf 1925339) (lf 16980484331)) (node (node (lf 46731190509573) (lf 10469408796) (lf 46731190509573) (lf 46731190509573)) (lf 11879702701) (lf 1761367) (lf 1728691)) (node (node (lf 87421711769747) (lf 109963377180726) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 15101239501) (lf 8523620417)) (node (node (lf 55528088969251) (lf 15034081376) (lf 55528088969251) (lf 55528088969251)) (lf 1613893) (lf 9003074085041039229124) (lf 3506487)))) (node (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 126458870415456) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 7047274597)) (node (node (lf 1302663) (lf 11543830572) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 1712335) (lf 16040943791)) (node (node (lf 47830836387863) (lf 11274813480) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 48934106603593) (lf 974953)) (node (node (lf 4228112407) (lf 138550948364346) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 123710025195679) (lf 3211529))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 48933166948361) (lf 15638241481)) (node (node (lf 10805715081) (lf 14362001415) (lf 10805715081) (lf 10805715081)) (lf 8707709974640019669132) (lf 8265082710607389065360) (lf 130857723297968)) (node (node (lf 6715326495144419672198) (lf 13087637548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503480342) (lf 6510288921) (lf 17114816731)) (node (node (lf 53328528777241) (lf 647235) (lf 53328528777241) (lf 53328528777241)) (lf 96114251527134608856825886) (lf 1859683) (lf 3424537))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10920940892388331929636) (lf 8560262142083443769480) (lf 16040943787)) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 48933972254741) (lf 2007267)) (node (node (lf 119307280507017) (lf 647220) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 1794259) (lf 140204578693311)) (node (node (lf 87650737709102135901454371) (lf 116561655005256) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592289) (lf 59930162520101) (lf 3440941))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (lf 8560118005452542083208) (lf 7315497029) (lf 139104127639725)) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 103367511432038939215151126) (lf 16443547861)) (node (node (lf 102815008776339) (lf 117659958689846) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 15101173917) (lf 794689)) (node (node (lf 29140078370853) (lf 16912449615) (lf 29140078370853) (lf 29140078370853)) (lf 46734143692805) (lf 9003074083391570215076) (lf 3350935))))) (node (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 123159530176596) (lf 55528088969221) (lf 55528088969221)) (lf 97926681115943859833552900) (lf 108203214782563847118798886)) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 14027432077) (lf 16980484269)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 122609976631495) (lf 974935)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 16980222109) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 1026913085091496068) (lf 139653278580836) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 98530627489893313900199942) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 524295) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307602444) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 84023517438318590189256710) (lf 116559507521576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136125460) (lf 5973401673) (lf 8389615723)) (node (node (lf 14966595743) (lf 647232) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 140202699579551) (lf 3244303))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 6107619411) (lf 974931)) (node (node (lf 13745439023113) (lf 117659287601196) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 123709622509769) (lf 8389615725)) (node (node (lf 88521357631641) (lf 14362894422) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 6913024035) (lf 3490077))) (node (node (node (lf 92919001325701) (lf 3309935) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222823) (lf 1679555) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 26941189365801) (lf 1531272257522401300) (lf 2023635)) (node (node (lf 7969822186296669536392) (lf 15301640244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559979) (lf 14967070875) (lf 1148555359906676926)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 581699) (lf 13134550210374361710628) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 139652204838996) (lf 55528894275589) (lf 55528894275589)) (lf 117111478853765) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 3473789) (lf 918828892453707908) (lf 918828892453707908)) (lf 102815948431523) (lf 1941709) (lf 130307497500845)) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 954848892909928580) (lf 954848892909928580)) (lf 3691405347) (lf 8191327264458147414166) (lf 7986667575)) (node (node (lf 10805813403) (lf 12482895930) (lf 10805813403) (lf 10805813403)) (lf 35738221977645) (lf 1135030265628426396) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (lf 30239321546787) (lf 7896134315035445444742) (lf 7047028777)) (node (node (lf 3288473609) (lf 13422362631) (lf 3288473609) (lf 3288473609)) (lf 103915728511141) (lf 15101206733) (lf 16040960233)) (node (node (lf 118207768879251) (lf 126455112319016) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 6510288981) (lf 8255266875)) (node (node (lf 12819095703) (lf 15033172032) (lf 12819095703) (lf 12819095703)) (lf 138551150084252) (lf 1843297) (lf 3490067))) (node (node (node (lf 22541666164741) (lf 3539301) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 128107668906183) (lf 8255299691)) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 14295916691) (lf 1007667)) (node (node (lf 10330573011789929414664) (lf 138550008840236) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9076626847213796245654) (lf 123709622493337) (lf 139104664527037)) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (lf 860289795624386718) (lf 15772475619) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222821) (lf 1925327) (lf 59930162339885)) (node (node (lf 46730922074117) (lf 139648178307096) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 14295802005) (lf 2056371)) (node (node (lf 32437539397651) (lf 102266795671606) (lf 32437539397651) (lf 32437539397651)) (lf 102816351084699) (lf 16980336853) (lf 8523849793)) (node (node (lf 1351717) (lf 14362001487) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 125909316706469) (lf 3359031)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 138552827412566) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182341) (lf 9076870068535266164902)) (node (node (lf 1187975) (lf 10469212167) (lf 1187975) (lf 1187975)) (lf 837765199746654370) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 30238247673875) (lf 11274715176) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 6936696433977169445004) (lf 123157785346106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 105785658228184424664121374) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 48933166964805) (lf 15638257865)) (node (node (lf 5436219409) (lf 1695879) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 123709085524113) (lf 16040730801)) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503578662) (lf 5973385241) (lf 16980599003)) (node (node (lf 18144022470681) (lf 17046683712) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211743) (lf 15101272273) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 3539303) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 7969930299079227113608) (lf 16846266603)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 1744981) (lf 13651140118577370775602)) (node (node (lf 84122774184073) (lf 524340) (lf 84122774184073) (lf 84122774184073)) (lf 12416630952) (lf 1008925627771322520) (lf 8523833455)) (node (node (lf 1008894837687255184) (lf 17047249022) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4362592317) (lf 1876069) (lf 3408169))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 15906726061)) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 48934106587159) (lf 9224480056518695862450)) (node (node (lf 102815008792731) (lf 12214460470) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150619963546) (lf 16980386005) (lf 1024097)) (node (node (lf 29140078338083) (lf 15301640271) (lf 29140078338083) (lf 29140078338083)) (lf 46734412161093) (lf 9003074085041039229092) (lf 3522871)))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130181) (lf 138553498501216) (lf 125905424130181) (lf 125905424130181)) (lf 8412670170696942895236) (lf 57731273498697)) (node (node (lf 1433735) (lf 1105972) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 1695943) (lf 17114718439)) (node (node (lf 47832447000599) (lf 13087604776) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 5973401685) (lf 974937)) (node (node (lf 6375596055) (lf 139650460008506) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 140202833862871) (lf 3227913))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 57729259970569) (lf 15638241449)) (node (node (lf 11879456905) (lf 14362402902) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488437388) (lf 1728595) (lf 130857723101360)) (node (node (lf 7895918115861830975622) (lf 109962706092076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091763) (lf 5973286937) (lf 17114816699)) (node (node (lf 35736342732817) (lf 1597519) (lf 35736342732817) (lf 35736342732817)) (lf 96114251522628260181950494) (lf 6913040483) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940888539839889416) (lf 8560262142083443753096) (lf 15772442795)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1531272257522516036) (lf 2007251)) (node (node (lf 119307280490633) (lf 1695796) (lf 119307280490633) (lf 119307280490633)) (lf 94902964506261946789871642) (lf 2056411) (lf 140203773386943)) (node (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (lf 4362575905) (lf 59930430971973) (lf 3457325))) (node (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123400) (lf 5167947789) (lf 16980484325)) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (lf 11879653521) (lf 103367511405016791359471638) (lf 138554908639444)) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026805) (lf 16980385949) (lf 3162371)) (node (node (lf 24741763391493) (lf 16913129596) (lf 24741763391493) (lf 24741763391493)) (lf 55530236715013) (lf 9003074085041038983332) (lf 3375425))))) (node (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 125358553464916) (lf 29140078338053) (lf 29140078338053)) (lf 125907840344261) (lf 108203214755541699262988326)) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 1679557) (lf 15906480301)) (node (node (lf 702645114753925252) (lf 117658213859356) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187619) (lf 135804653068487) (lf 974903)) (node (node (lf 85835946946058649289785356) (lf 12482773050) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064504349) (lf 1008926177527169180) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 138553901154406) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 98531217785703672605851654) (lf 7047258185)) (node (node (lf 1187857) (lf 1105984) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 53331750363153) (lf 140203773485231)) (node (node (lf 84023517546408279781031942) (lf 117659019165736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387137825643986964) (lf 48934106505241) (lf 8389615707)) (node (node (lf 10671579287) (lf 1695808) (lf 10671579287) (lf 10671579287)) (lf 139100905906333) (lf 8265145767599913156766) (lf 3260687))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 99135754527527676485861384) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 16912449543) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468903) (lf 5839151123) (lf 974899)) (node (node (lf 48929945346069) (lf 123156845821996) (lf 48929945346069) (lf 48929945346069)) (lf 7010591510958326464662) (lf 123709622509721) (lf 8389500989)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866527) (lf 15504023779) (lf 3522845))) (node (node (node (lf 110511187370117) (lf 3342703) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289447) (lf 1794253) (lf 59930565189677)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622125) (lf 14295916741) (lf 2023603)) (node (node (lf 7969822190145161576584) (lf 15435874356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276699) (lf 15101288661) (lf 1148553160883421374)) (node (node (lf 15235080355) (lf 139651399532616) (lf 15235080355) (lf 15235080355)) (lf 680003) (lf 13134568224772871192612) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 123159664394326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907571875973) (lf 9076870068535266394278)) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 1679501) (lf 139104127393965)) (node (node (lf 954848893111279748) (lf 138548935098396) (lf 954848893111279748) (lf 954848893111279748)) (lf 3691405331) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 10537361549) (lf 13893058618) (lf 10537361549) (lf 10537361549)) (lf 35738221977629) (lf 1826911) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 8486430125394151096454) (lf 15638257893)) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (lf 130304812884133) (lf 123709085556881) (lf 16040960177)) (node (node (lf 100615985504407) (lf 138549740404776) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 53332287332377) (lf 8255135803)) (node (node (lf 14966579351) (lf 15301640256) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 15101321433) (lf 3211543))) (node (node (node (lf 40133852209157) (lf 3359079) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 128106595147913) (lf 7449960491)) (node (node (lf 82814444134824463330082835) (lf 85772107743256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 14698602707) (lf 811091)) (node (node (lf 10330573015638421454856) (lf 139649520484396) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9076653869361651826838) (lf 119311307448473) (lf 16980484285)) (node (node (lf 123705863938193) (lf 16912449603) (lf 123705863938193) (lf 123705863938193)) (lf 1144019321196232862) (lf 15504007331) (lf 3227943))) (node (node (node (lf 110512261177481) (lf 3473779) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 1794243) (lf 13429788191944845393964)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (lf 11215908654132681342992) (lf 16443416725) (lf 1859795)) (node (node (lf 50029725442067) (lf 12214337590) (lf 50029725442067) (lf 50029725442067)) (lf 7010609527555859234970) (lf 14698586269) (lf 1040481)) (node (node (lf 24741763391523) (lf 14362992726) (lf 24741763391523) (lf 24741763391523)) (lf 1728707) (lf 128108474179749) (lf 3408183)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 139652339056726) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172896167502018) (lf 9076870067985174806694)) (node (node (lf 1302673) (lf 10470088732) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 778319) (lf 16040943847)) (node (node (lf 47830433718291) (lf 100066832859176) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 1777753) (lf 16577781943)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 68723839311901) (lf 123710025195735) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 40136939708425) (lf 15638257833)) (node (node (lf 10805715085) (lf 14227767303) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 14027399313) (lf 15906709681)) (node (node (lf 118209782145171) (lf 102266124582956) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578646) (lf 6510288969) (lf 16980598971)) (node (node (lf 35736342749209) (lf 13422362691) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 15101272225) (lf 3375385))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 40134926016521) (lf 40134926016521)) (lf 57727112241161) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 48933972369477) (lf 2023669)) (node (node (lf 119307280507029) (lf 1597492) (lf 119307280507029) (lf 119307280507029)) (lf 12416630936) (lf 1794139) (lf 8523833407)) (node (node (lf 1335331) (lf 13422420040) (lf 1335331) (lf 1335331)) (lf 35738356162593) (lf 57731139264581) (lf 3457321))) (node (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034123428) (lf 1679437) (lf 139104127639781)) (node (node (lf 46732801122309) (lf 102265050841116) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 48934106488855) (lf 16980549861)) (node (node (lf 102814874558611) (lf 13893025846) (lf 102814874558611) (lf 102814874558611)) (lf 9224218816401005428890) (lf 15101239453) (lf 1024065)) (node (node (lf 55528357404707) (lf 15302516836) (lf 55528357404707) (lf 55528357404707)) (lf 55530505183301) (lf 8707908163813707907236) (lf 3359035)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 139653010145376) (lf 125905692565637) (lf 125905692565637)) (lf 8412670172895966150788) (lf 57731273498665)) (node (node (lf 1433759) (lf 12214255623) (lf 1433759) (lf 1433759)) (lf 26941055082509) (lf 1827023) (lf 16040911023)) (node (node (lf 47832446984211) (lf 109962437656616) (lf 47832446984211) (lf 47832446984211)) (lf 837769598262853778) (lf 48934106603545) (lf 860249)) (node (node (lf 6375858207) (lf 548928) (lf 6375858207) (lf 6375858207)) (lf 68723570745373) (lf 123710025162911) (lf 3244301))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 99135754527527676485877828) (lf 128108474212521)) (node (node (lf 14026940553) (lf 15033171975) (lf 14026940553) (lf 14026940553)) (lf 3288719403) (lf 5839167571) (lf 130857454665904)) (node (node (lf 7896026205551422750854) (lf 11543371820) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841255) (lf 123709622509781) (lf 16846250171)) (node (node (lf 35736342700049) (lf 14227767363) (lf 35736342700049) (lf 35736342700049)) (lf 105015911309487) (lf 7181475939) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940892388331929608) (lf 647245) (lf 16846250155)) (node (node (lf 46730922074131) (lf 10201194520) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 1531272257522515988) (lf 2007219)) (node (node (lf 6789122479188201341064) (lf 14227767348) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124558541550665770) (lf 1794203) (lf 1148555360443678942)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779502624) (lf 57731139018789) (lf 3309873))) (node (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 14027432133) (lf 15906676941)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (lf 797232803100295312) (lf 103367511432038939215052822) (lf 2023543)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 16980287693) (lf 3195139)) (node (node (lf 55528357437477) (lf 17046683727) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 1892455) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p2475757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd25d7c03d007e0ce25d6c61f046a096a5d5c751090e2cba5d4ca4706452e9e077832a8453223c41842238446001c1144ba587360c8a5d1c48d0cae11d25d0c55f02fd0ef604983bd0ff31e9c43187f8973f087413d4b9d834a03040524b998b8e102c31885f897271bec10e84150bf12dae44b88fd12062dac30c8b6f12122e4c47f8621121a189c48585c7173212b45bc8b9b8d3a1c3c0e7860d0ebe16742164b9996d62e4c47f8621121a189c48585c716de242430c890311fa225c47c877112221a7438786b90c1a19fc21681cf172f16743af4b958262143a5c9cb6b16de242430c890311fa12cc47c87770ee2243c4888a5317231a645c7c6730d712e362cb84cf0a152e2e2cc875e9713089c13c4b8785ea02925c2c671170717242f94b81848e184a5bfc10309e12df634e82470c1d2dee374876096e30fcc55b4b6b96d62dc2585c73116152dae5b58705120e1c0c486870112221bfc2ce869d0ebe1cc45ba4b6b96d62de64888b778ee223e25b5c72116d6241c29189090a3a24142ba8b75921e2dce3bb88f896d72dac5b8c90916df1dec47c4b6d896e02925b5c7110b3a240c47e88f90eee243c398875f0d32294a5b4c133085614425b3c30506fa0c8a5b2c5bd0bc52d8e19b8335023e08e411b879e96c322143bf4b5f886218e421641d588562c14377861283a7074c04b81d496bb191c32585e096b712fc27d40af888602bc21f4b5981de14cc5abc3250da613825aac5e514c329841914b538d420bd435f4b51839a26b2414c88b10f620a25a7cb45014a2d360ba83c106e52d2e3bd8928968b0a2c5a24b49881617ca57fc6fb0816086c57f4b478856145240dc81b08c12d161df83708f8b1e4c3e24b43878a0f1c0524b418cfa26ba59fc59d0e221d8a551c31715452cf6375850e96770a341bb4b398e6e1cf451549f38ef627ca59bc77b12f92cd63bd899496671dc44884b3187860d2a597c7330e6a11d2596c77b12112cae1c6837d126d2ca613e81dd04fd2c9e12180a4964b2a4c2704b23872223aa590c2f504f92c7e1c6839112992c7617c821b04fd2c6e18e831b00292c6610a827a962f1a2c2fa47c391121f0a563cac706552c5633e85f496270be434286c096231c4c1e5834a961f091c13d4b0d87462652585c69d0ec12c263c8887c960f1cf41bc4b0588561c542884b038ef6258a580c23f00292bfe34085fc911b21a44464afd957a26ba57dc6fb081617e257cc23f062e0d3257bc76f13692bd654c832695e70c0c1934af1802a2bbe1f583ed08b12bb653085e495d71c1c574c30306692b9e424886910552b96373834e95c70b4c570c1a301492b7e3c887e68f8f1e543e347dd90d21f72520ca4110892b76444884495b714b45668ac295b309fc13e81dd044d2b5e342875095ab116c22c847f083d2aee37d86ef0b962aec2784ad3897e1382568c7110a1d2b3e24486c08fb71f9443d87da959b2b043904acb85f224e2564c6f70d161d42563ca450ffd2b162a780fb02c92b0e29684e49583295443b49c19382005255fc4b308b52af62de861b0bc92aee07d8014956f12fc55b4ab9899a036255bc51d09c1211e43d8846956b262445180149567247c31e89e0956306ac0bf4aaf82962ab63f6888f0f6d2aae04984610f46221440d4aa9899214423fac7950fe921e643d8878954f171c319860e954b29a443a4aa386320052550c4c90a1d2a7e11a8604953b15ec54dc56b08e92a663ca87ea952f13242854a958fc622243dc4a9394e61fa2548c9db0a3a2772547c1d101492a3631189e2951721ac36a4a8985c61acc357825b03da17d2543c09300be1e844418798950b1c2c30286d106711eae04182bc8f17024c3c587aa950707ec1914a81873629fe104832284a307941284a7d8fd61c843ca888094f70b8c3604a798d0217d24ecc9d9149129de101832294eb29344454a738f2620b2538c305064929be15e82b903be0a6a443c889110d29b6533887494d71c2c2de81ff046a178c302884314d3223c4274a67911e1fb2532c63d05fa09fc05f86c094c721e443d88008f3f0004049877f110a1e8a3c1c3050606262c1e1897280fb062c0c4807d02da1e7c3c0c0010f061e02530c7e714bf21a44244a5d86060c92401c795100529662b6857f08e928ee088833693b326e44ec8a3b0d32294c52c4a5b87860ea252cc9df14af1dec4d14a559112209a529c5690af211d251dc9a314761dec4ef4a3f812e02641e64a3b948627944ec89b9147619cc3418a3e947b0004230878110e6207251dc75f0dae290c4f28a3d0eca27644dc87510afa15a42bc847514760d941d44a5190ee1c82527c4730b1529363c787e4949712e417e86be8f1300043c58788947b28f43428a4993ca290e3bb89a29483222443b4a3f8ad211d251ec75f0e1e278c51f86d70e2625cc38886ff147a268c5208a43148f21dc522c8890fc5290e3bb877b13ca277c3a883a706f615d447f895913b603d41924a4193ba1c843bb8a310a3a27942ba89da947f186431186bb05f2247a51ec30312b128ee34c86610dc61d7a0e7c7390e7611d20e3c1cf038e029251cc61b0c52278c123891e946f18dc123827c88e311c400a4a35846a18143688334946715c42c28474946328c4291853713b928c6507852513bd28be291853b11c528b650185231409) (ReplayFast.packedGroup 6 0xc0c2f388f901ea0c943f187e91112210443b882d149e12cc25685b11346162c298855b09be318425f89aa949f229c4d38a4f0a2e14c428e89a3135619042ce8b53151e16e2527c8a7134e1c8426f8619097e2d4c4d58a8f0a8e2e6a424c469149d179e3838c1511b2269c4d08c6d0af615ac0e6847515021f8c3f287e7111221ec4348877111621242f387210a2e14c428e89a3135612cc5cdc59d0b71179e1cd8619173626bc104866b0c4e1d244d186c9096601c42a88c570bcd2e6e30c8699114e269c4d086710b921ae425989a3173618844d84a81934e26842bd856b08ea1a640e7830318362a040f689af0c7a19c42e486b90bea16c4637c6d70ebd31b63ba89ac98d7128424d86be8bfb17f436d85f698d312fc27e4c67848a1aa4307458d8c7617ca2c4c58d08ce16225cfc069173d31965ed89de98c71b1c3628c3698c31c4424d84b3095a16d4287850b008a0fb421781cf18bf1a743af4c5d8b8e30ea62dc8a3014930561cd853501de1dd44d388a7135a316c192832b182a1b343698303041207ec4c3882912de26bc48d86630c7a1dac4da873d0e260f0c3b187610b62168435086c105fa029262dc39b0a6a03bc3ba89ad114e269c4d087e30fca1fa4444887b108221dc445882d09be1b1436587210e921dac30c86630cd626d44d78c59134618844d885c70d3a2e6c25686b898b314d407787e9108220b426f84bf13561dd44d686c50ed626d42ce87e3111221dc39086190966316c2dc81b318b1316e07785350a8a16bc4d584bf09be20b442087e9064a30543b58303130e26d44b7873d0e260f0c3b14c5981de1f8c3f4888910821ee44168c2309ca012c62bc3f308b9315632d829698a71bdc10e85f498a314c43c64c4f84260a341594c4d851a07aa625c2fd00de09f2624c30507120ca25c0c6d70db62e02623c6d70db61a7431a860e988b13142c884f898871a4c34e860513613106441877d000130fe36784f8987b044427e479d90e61e72560cac109b930ee387869d0c1930e638785cf0de92e8e37583ef0dba1d442ad8ba2986f0c9461aca9309bd30ce1c889b49863039c616482190421182617c4c909e12fb62de861f175a2fb42f14c2d82a22a541924c2b860a0df41924c2986060ce2613c387064909a61a5826906a13096253844495c30d341a582dd15c1308e077815098431b841a4488d8d9a1b443a4888d0bc5307e2e185c51479307636584de98370c0c5d24c19823204543cf4c1784062bca60ac38914e1304e115834c97d70fe45f54c11864e2b7e36984de8faf2b7c3eb48298e9220a426f4c0f823a1c3419b4c0d8846181a605c6030d261af2446c88d10912f5629c8bd48f7721ec3dd4a598e62280439989d50f26296450647bf910205443cac7950f7d1e8e3d1809298132a540a84c078b7a180a602c20917532ea43904c038ef626d2600cbd113692ffe18583b111021fd45d84b0996121f5a3c8c7910fad2f263478bc897fb29b43904bfb90ea1c825fcc24706912fde3828bf5897e1c8456084de908b18bc2fa478d908a1e3443b87210d861b142f28ae709c12fce09b834c97e31c1c4c2481d903a1182422c827108a2f8a5f7c5e917db2b743ea4beb8b7a17825f4c1330a212f9e025826097cb03d45f04be38bca1b3c2704be18a562f725efc3f915a52f761fc84e497af04cc1a54bd583762ed25e6c3f309c92ede2998bb580b20542519c70314511e4e39889d50e6628045198792965f04cc1a9834a94a718cc2fa486b81de13823cbcaed16cd1e4e398896b0e6e267418289d514022cbc37486d912220e1c07a83250fc61fa43c6879310ee20b45298a290f2e279c298886b0e421b1427083f307f228943448bb490d71cc44ea8a01165e189c5db8a248f2f1cdc398899d070e03d4182886b142e0c943f087970fda1bac5ea88ed0a922c145e681110266261419b83b113692f5639b8731133a0e1c07a830510d6285c19287e30f1a1ee431a853508561cc44ea8a01165e12ac243845308ae15140258a1f03760542529c73112d61cdc4ce8911070e03d418283250fc61e3443b89d514022cbc37486d90e062f6c4f38a5311da14d439086190c3628943418bd494a71cc44b5886b142e1cdc4ce8911070e03d418283250fc61e3443b8bdb13ce1fa43c9882d13aa2804597873317ae24c42a4807114a6287c56183f30956190422e4bdb8e0614c45ecc6210e41294e4ea8a0114a52f5e381873112d6244439b899d070e03d418283250fc61e3443b89d514021ccc31187210a5a294c50f4bd5880e17ca5e7c209144921ae39889d514021ccc43580f5179d2f463bd8a1e90d71cc44ea8a01165e1a0c39887330e6e26745e8830510d52f4e32086c090d712fc28e87050e461ba436c83250fc21f8c3f487970f1a1e4c4358877105a1b543908ab70bae18641f985f314492f4650089d5070e2f3e5198910979b1c0c3838a29130a04cc5824bcb8456181a5e4c08905792f1e16b81e505352f1643f87bd90821ef25e1c5c914a51e3e3f287e70f1e1e44445884917831d2436485e2977f0e145df42bb87460a4415d4bbf860a2a0a5decb93043a09ec2fa85f9091200ac20c4a8f83922a3a5ddc133069a058c0b3802715452ee6099834c976f1a2437b85c7090e2ed631785f29767171c38a842b0c62184a5d8c70b046a)) (q (ReplayFast.packedGroup 6 0x20c448d83250ed61f843f289b5111e21ec63087f7111612e41af87490502198c35e82b518f607b463e484f914e2a3c1e48c8a8fc71ca4182853518c61dac19289b50fc61f9462c888910f6268c43b888b17b61c843a489b10c32198c65048318e86177445384d50b16063c65b8cbb130e026404b83cf105b1d0c26a85dd0b12063c60d871300d62e6c1a9872911f203d41ce84b9146e20c464989b10b5e15442a3855d134626ac3af8621097e108c34984df105220944168663111e2104360884f0fd218f43018c490bb626ba65dc18f0786322a655c1330a19316e54e80a5062a01140238346953b263c62d45dd831e31b44d389a1153a17742bd8caa8bbb177465cc2fb114e269c0c78cb798c2322a5cdc6ff0e0a2e6c65ac547135532ce37786eb0cc132c618a83a1195932be18a8cad8e7e0a441b845dd8bba31b44d389a1153a15ec0c78cab934e26843b589b50e26073c654c6990ec11776636818f134e268454e88a7191617746304ca791a2080c4734ca58902123435e418f8ab6063c49c45f78e7e194432b85f70ec11fb631387208ecf21dc5ed45f78dce0dc22eec4b91635063e3b58c6d0ece156c4b789a3136a1c1c1818531031e23e41ce80f50bba0c944d787e30fd21a04444884110ee20b43908bdb09ca186431689b107e617dc48d418f86061c1c45389a7134215ec54e81cf0d32063c4c387290712329456582fb05e6246c052862d0b421c842f3875f10ea0ebc387888f13621fb45d84ca58d3219d458d86bb0b6218642f3875f0e420ebc37188750cc2223c14087f706bd063e54e867507420a440c7866105f60bcc37880a502ea0dda0c7ca9d05221cfc0c782b89947136426e418f8742063a650c69d0d752dee298852d13bd144e340821b0bf9143628686e50a251fe638a842b0a25162e231846b0b150eee1dd87f901251e9e43187a686eb1a745bd8c3a86df0dd4376836e97e31c045f84c9f8406252264ec3031761326e296851d141d32662ae855f06e5325e382870712f5325634386bc96032c046434c93818e123c041858a883f0fac20f498993122a7447b4c918c6a310e34e86be94df1a1c2478a6e96a306142c54b3d81ea30da58dc6990cea1af22eec39d01ea0c0c38383250fc61f943f4888910f6210443b888b105a1c8426f84e50d9617743a44a9b86061c1c31482031751293e388859d0a8a2cf43b147678ab624e44b78a4f12360d543b38629135e1a043ba876b135a26d42598c7a94770ebc51d47678ab624e454d80db01ea03bc47c88d9134e26843ba876b135a2d444da857b0ad61544259847502d219d434c806d0d7a0bcc3b34a9b98da0c0c2ad8939134e268458d8663091a1a044d78203064e1e3c1ce88f90cea2a6a58dc3030e0e156c49c88a7134e26843b589b509662c6c36086b905c60bec17986990d3a26c411a8c43135e323c0f685fd090e11d42b588f9073a0c9462c88d90aa22a3c3b34c8f864e1f5e3eb825a98870c0c1018bad0fae0c9a58dc3030c7618d44d789b1040608d42de83270fc21f8c4478889109e1f546218bad05c61af2527c64112de0c0c3838a4e831f021c0c78b1b06ed136636784d90bc93236096850e949f269c4d0855b0eea1dac4d68acb136a12cc643856b11f20e7407a83250fc61fa462c88891082236443b882d149d17de10d85c70bed156e2ad8c8b8ed626d2644c4bf09bd2c9e1a58349025e2c9a643c6bf0d8212343288474990b00cc0864a338e0228ca641c4870902114a640c0ff02d131fe446878f064531e610481fb125531ce1818a82982b1c1c4c04a8d951a18b4310892c96030fac1f68452951b2a3448f455b9602156c6368c15073626844d388d9123625bc63981fb0e0e0c0c63c8ba90c5218b431189af134626c4259870f0d3a31ec3af848d0ce2156423a4c79914e269c28b85310a3a268c4d584b318e31c442ce87630b721d7c1708a8e9603156c6368b01123607ec45389a7073631e41e483c318c22a3c4c383050e522efc3f187e5111221ec43b888b0e92198c33589af097231ec63e8c710d7131f63ae869d0b7226c428b8703175131ee30c86230d721a744d84c7998da156c639891b0e2631de3b187610b3a15644d58c758a3a269c4d086990d3a11d44d8857b0c4623e407a8bf698e7156c48d89a713420e6c37486d90e461cf40e78987090e12345df87e30fca222443d887711161d2433589af0be631c6317863b13622f6c4d14b01982a23622adcc6d182a156c46c83530e262c043828703135626c42a3859d0266091c28786f306992c0660d88a7134e0d4c14e8b010b6607446384b019342269c4538b0106a61c4c41885b50b5e31c417e8765091e073c3b1875f0d3211d42b5808d005a00bc0af834504e931c63898c610bce1d8c35086ed014a04bc1a54b0186a61c4c0358065154631841a5834902562c02630c3c907960292418c8a7134e2684389816902ce036c0888133025e26ac25f84df104a223c41884fb0b1e16e425c84ad014a073c1e4876298af12d42dc4c1b914e269c1a987130a2e14c428e89a3135601c42ce813302ce143c0e886f315c12eee099816697370d4c45389a10e0a1c0c4d589b1048e2eea540c22910e91d9e2dc849f0b420294022804302cd1d9603580c68bcf1d9c37087648ab731b460a839b09aa1d0c46c896f0e0e) (ReplayFast.packedGroup 6 0x14342878049099e134400983ee906f0044009883698fb1bbc2854c7b8026004455a4c778026004442e48a9802622a25b2c1ff16c907be11681ef04b931ae2fc85f50912106262dc70f0d46183260fca190c5224a260dc3a101060aca4e3c9c713e222fc3cf4b5f89721b023d5c3a10f552d3e35185cd0cc12c1e17b82f118b51f8e14687e3002528be18e8cad002127565178a0f0a5223924e8c303115e0c944e6ca450fdd272e476853d13cd27264e488e50a7a277a4e4c53b0a6e23724e2c50d0a1e1c5421749c18df6172437a49bd862a0f0c58349b9863a0c6c23749a180da12dc0634971860e0c243c049578e0228cc124884092770c541e1873d06e1247603180c691fb16fc41348db8df617ea094c31d099a04a445cc17b01b105f62af874102fa22d618d8376916723bc101890a915f0c0c19b417d8e8211bc0be831d06ed184630886e30c2905f60be846e915727ac1468291001222a60088884841f31043c087cb103a19a4107489b85720acc33a8681002600241124897934e0a4400489a7051a0a44008886e911f0e845a748898e1a306a00ac8c10029220e464888290e7224c4394871914221c2437c8a710dd21b644e886c910b22e44e04869917a21a2431c8c510c5217644b885c90a7230c4294841919a210241fc899107d20de44d8836903f22bc40f449d893a2d7a23ac8b508e91fee45987fa87db01241f643e191520f82128c04704a110c624e8430885b1274216442f893a10ba214c4950851109e24a8426884b1254212442987ca10a2213c3e5084d10961f2842488eb22ac23a4013802611d2004c00908e900460088474802b272400a488393a20052439c8db002921c64b8801490df268400a486d92ae0052434c9c50029218e4e6801490bb23f400a485393960052420c9d5002920fe48e8014906f24ec00a481f937200523fdc9bd002911be237801487db0fb400a43e187c200521f7c3ef00291196232801487d70fac00a43f187e200523dac7fb0f69118641f8460812720fc0494001907e00023c2c8630f091f3e43987ce8f6321cc3d8480d90e6203240dc88510351dfe442877e8f43220c3d04805910621723ecc8050fb11e9644487a4819f21040674817908220da40ac841102d1f2643488528f5b21a440a41db911e076a36ac86f0da91ea643886d48f4b21b436a4461903e11820edc7c903b5033e3d680ce81271ea404947a18f42024a3c3c7a5012500063c380008f0b1e140004b638e122d8a593c353164d2c066358b00983300f460c4bbd80122ef25a7c315169d2fde1f48c1e975714745fb4aef87d62eaa55dc3f115752b565778ad494d7187c5354a8780762a1a60dc51f1835308e29a8c2297870fc45e141d58e2a0752625c6411895319e3878c669313263c4c442bb8cf60aea62ac61b16c92d7e1f68b5e968b0c545a24b1d8c7a2c7251cc627147108ee01f823a824700f4091423d807e08f234ac4990d29165624b8594880b0f8c202440387c6100a02fc03b00bd017601d805c80b700ec02d4429808210a2213c041084d109602084248953124c2544127807a049a092c03d02492b8e1e18ae297331bec5cc4b9d893e2e7220cc3eb083101ce02180728977126c25d413d808a04f209fc045027d04ee022813a84a30b5c128424f808e093a126c047049928b664d8a2c8b53127c2d444d387de134a20bc3eb082d106e1f5841a883b0fac20e45d387e2174a2d5c49f0b55169e24f85a688630fb4218442d87da10b2355c4a10d5510be1f6842e85b70b6c62a4c758b7a181262cc7150856183260dc4bf023a13ea3d3c7a701252d860008b610f5d2e6e30c827c95c71c4c39e876895bf1b8c36b85fa8eff1dfc0004aa380c609d2545c23504b929be43e8a5f0bd11fde44787f681830304571487b8b9607aa427c6e90c1d212636885e2906304dc1a5477d8002083c3be88830f9520b63168720904f223c54547eb85f60bcc05247e5851a0dc23f1c73f06e1156e1f984dc82b3156c0ac89388ecb01ac3b28169091e00b404645dd98c6162e1a787208b1315742ac8762869f220443b880511121fac41381cf95be0c920c7c045008e2334389835082b31d0c26a85dd0b1616240c7855b114e1f944278159039e1dac4da8acb05f60bcc48d8359014a31dc2d086ed0aba179c5888c75027226aa0e7c159031e177442787e50e8613542c58589069e246c3b589b50fc6229c4d082f318ee2a3c052855d039e168424085e70b7231d465a47e385f605621a7c1590ab62b2a0acc76b136a056448d818f0bba213c3f289a10e8613542c588490b1231dc0e7834f0902123435086bc869f1cf40e783ab14dd05660c785dd109e1f9445389a10e8613542c585890fc623641a9882d151e07441218b27069e2a8c0ac821904e91f8e0c788f9073a03d442789a10e8613542c585890a6a1f8c3b58987136a1cf43b18b3f0ab216c44d58c870c322fda416c18f0bba213c3f288a713421d0c26a858b10920d4c4168b27062a0c5c55183ab0432019413a824306860a6c0af802d056520b60c7874309aa17742c487e5191620c44168986909f1c4c645483186a60c5445389a119161c4c39e834b069204ac11f801501021d942d887628fcb32e41d785dd11f203d41ce88a70e8613542c58589031e32ec4c383ab060a1ca43f188d9109e))) (q (q (ReplayFast.packedGroup 6 0x201c20149199482178a451c98f11460e3c5ab8db5132203d466889990c361dec4ca87770ee2266c4ce8793096624dc48c82030656291443b8da50a2e147429a899318e2235a49bc4b30c361904589893704120cac3f38a4514be21dc55e8da507e6145c29a8d2f00e2235a668cdb5132203d45ab838f1b7a246431482030656291443b8da50a5a265431a8cd09b7b2d5c31c877b132a33463bb8771133612cc6684b0f86a62c3a6ddc42b1a4136e61a9812f02cd36de1a98a36994305a40d0816496af2d5c4c58627071e1dec4ca8ca11b4a220454c832b01ea26442ba8d939b26266a650c98b0a6236da5abc98b19422d5c6dbc9911b6b1dec4ca87770aea266a5abc38f17b603d41fc8531110221dc54c8a5516ad0b1616282c10c0932861048937040624644cc87770ee2266c4ce86370d0a0be46504b0b8e1e2c2a668c98f133a296434e870f17221d7c35c859919a136ce19186d10bc9369639087770e061c144cd89991b4a264a6d8c1f90f0136be3178daa9b5b0fe455b4dab8b8e36a637b85f29b4f080c2f44da58e2a1dc43bd899d14b226546d1c69d172d368634b85cd18b1367e34b85cd0c1d367634b86ba9b3710846af4d998dee350a5b6cc911b2e2db262ec62f18b92d2637d8b489b2f1a74387875f03621d826cacd0909f1364e3bb89869b2307fc6c7cd8918a9363643a8bda9b172a943044d8995ba29426c3c88714aa137436587489b0b0c0c1914d8385f21aea3cfc83b0b2908c6118822d0f3d36060f685f89a5b1c2c08e85270846360427e86d30d9e0ce469686069b031c2c41c88350fea1f2419c86d10c0d35fe36984fc9afb1c2c08e842318d135ee06f80ed0efd34163ca87d91a0a053a6bcc22918d135de37284f09aeb29a43044d73835e04fa6b8c7c9105535062c78d409adf343434a4d6d81ce06e4604cc090655212642483229ad70fe403c4d69804e00cc13d4d678432021c15e82b30cae0a6a6b2c0cb0245358e37786e317d12abe55788ae9ac3121c20f4d519aa217ca609c3011825357e25f84f89abb012c2224d318bca012c6984d5b8d9e180a6acc5cd0de9355e08184f100560592206c40d16fd35561d783de9aa729a43014cd38406334a6a8c037083129de3c48808821f0c0c53b4109821200140874d4f94aa20ca6a6c0ef13a12b9e2f08ae709b901e607780789a97209c3f04d4995262e9a5eac8810f2a2f526a3c4fb1992052a6a2c1bb0295350e33e875115de1ba42f94d419a321d7a69fc217043e11c269ec5c70c252c5631e8b149a37153c27843838706346a69dc77f10161092699c2d71a652c960758b2502a21ee45228a55064e00944354d39841a0c9a592c01d003e2c9269bcd3511061f9618d87e49a6b0c740bb83728fe7303c3f988889a67079414b4b8785fa2e1a5acca4514aa2d62698c3f308a901e610180790da21b3c592cb25064d01e610180789a5f12cc22e4d2d8f921fc2613c0e7184d34463338d109a5713142638a3c9a530c5c18c83ea822f046c08b879e9a4f0c34187877e992b0bec2588c949a4b1bec2058d1d0bf1348e388854d1a43167454b4d1f8e7e0f0c3898ca89a3b1b6c37784f08d4f1a9c3b04d1b8722254a68cc6930c05345e3358cce976f178436784dc976703a40dc8bb68fe7205c3f94ad3826e1344582464b8a3e2b4a0dac64b104d05ae0b581b50311101e37f87010e0a28cc5f888cd1402279c50b85c7096615145d9842b0492183422d8b8d08a61a5c01583eb080e0042685cd0b136134564ef842b141d344e50789df143610ac62e4d118b7e333a687c3110b821e92189c31309861e92686c2cb058a096a685c4b31921342636786069a0f1a6439c875e9a0b0cc412f4d038e2e173c124860e97c72b7452a8401040a2f8a680c1f10efd33fe1c1838912a91f7e1858bb085df1f7c1774cfd8162054267dc8cb13a62aaa67cc53d13b533de1f383e309b92ebe5d7889e99c317046704cf5899e1bd25a3c6eb0dc22d1a679c715168d33c631d841899df27f400980090022220a067c9eb019d33b63998735195932e633e8cb899d71a0c6564cb993ee1a0c0098009197133a633e896499cf1c145ad49498cfa2522672c67d1215338e383895099c307cc2f14cdf84b6007412f4cdd87de0fc437a4cdb87ce0f8c2704cd985c6096a491c0ef185522a627084010efd20fe49180090026004441f48218c321b023eec1110295163626084de854b101c2c64287880e18c42f942858456183a067c009115101e62f2884d10962a6453983270da621aa03bc1fb174e1f9c3ee87e900ee0a94151807b00f2033a141c22b022704441a840cf81de0c141428283050e207441087810f16130c0b68113019d32b64d38cac98ef002463b4c9f83f6327a66bc03d007605324b8c80d12e21094193860319ab1f243f34cd38b7a187c2f14cd18d0631ea65ac95d1969333e0ff85e2999b04440a64ccb838606e4484487192ee004c004801110e1332611487b68a5f14bc07484de998f28440ff8944998b0fe42f24cc38e1608d430f8cc0986b12fc2978c34998316f43034cbf83c61bd263dc00918f5070602981c102a132f6026825c80ef0bac03b82a4997725043418837801220da65cc01110a532de26184de996b004c008800910d932b60098011001221ba64dc72d06bd324e0778324990f) (ReplayFast.packedGroup 6 0x39864818bab01ea257272fc77114010a8e17481fb05452986187811506711d063bb89a686d7080c5308cd28677382c1df80a481130e84006828d01120cec18d836b0e7a0dc41e387409cbb2594314891486d70dac61289550eda25aa45ac19b02951d063f5868705710cee1d0800d000e1d041468089002622d40ba833b0fd60ae219dc00d000e1d0433a801286670cec363833286d730941b587771cb705644d44e5982b2259272bc9250c52281a72aca950295394e56e8cd29ca302f40394e4d8da21b0c19a4e4999ee03943bf4c25984a1cdc7244d658a2e05a25b0c0f701ca2d846b247e38eee2552158c39112dd022600680070e820e8404482b10fc531361208c4c9c971ddc48d436b87420dac3f285831c961cf47268e4f8eee26d2726c3a106d6160c3b58e4b8fca392659c8dbf8ee226ca627ca4115790dae627836b18490f4e38683d2984b0c6c14683a106e20ddc0d482b1001a001c3a087eb184a226a627c28d001a001c3a083a1116a16040094b3b8cf22cea158c28d001a001c3a083a10636022404180131686174445a873f0352223c1e88dbf05c20ac43304c25851a0034003874107420c6c1098c4f1836022400985d1116a36fc0d480a491370ae4343889a96771a3400949b9891a1d4202bc05718491d061d081790e8226e459d4e4792320c9a65bc0ef09bd037e06f8cb689071afc24186ba9c8b10bc28a4e438eea260a720c8790e4138fe33886990d79310e3178c4295eb2bd44404e3d810e0af2432c09310c932a639c8ca89c771c8430c86ba9823220443b8a9914aa3042678c5fb0bea121c67848b58e7e22d2624c6710be929d63948c4914ea1d2271cc74102f20dca71bc67310e138d63398750991b134464647a78f4e1ecc0934e33944a0edc4bf4e318cfe19c46774aad955a0cda626c31b0b9e084c6264be78c3e16f4101879114be334c2f2866307e61b0422e82e317cd38be1d083729c57187c7154e2d8d421aea715c5bd0e1608d460b8cd50c0d38a6343867519dd389e14886750d2e1982709c0f5097e146461b4e0d8df634742f94b698e322da26b6c0470092184203bc39900ed31ae3848c6a9acf0f8c7064231807e08c251ac70b1469045e01e81169ab71c246ad440387c6100a69bc0071acd34ae1c78d6c99f70e8469b43e787ce34aa5dec9ff19f51f8e18d87e295c338045704b9f973e2ef25b4c54916d137163198dc49afb146c6be43758e1e0dd2613c305184d2a8e17b8aa29bfb1bec7094beb8c3a2faa6d7c7131bf92e5e3888b9697d31c645f448458b8e211258ac6f716290a1e2e38286854b19fc1524ce78a3a339a65dc6851975255e4ab8bf097e71c645f941378e3204da6d0c6351b4131ee33e8dae92931a144a44b4f8e722d3a62dc5cd18b520de4a08836931f263c63d412981f604a26e0c73f1b811276024849c88630124218442f809210ba712c6e10dc6388e16c82e10cc10a9e5008009054d38865e685f29ae3079412744e18b7a12fc211851b07f2181c6b884e098d7146c21184bf0b7a18741fc85e51086212c114881514e613f422184e10222012c06d816495d31b5c3718c6a87a7187c2de82350606080c2f28843109a299c5348a990fb20ce457486050646096c12e8121059a0f4c1c480ad07753406148837681e30c9419180f11a01386611a8e189c3f04fc0b34e1d8ace15cc0094e1b87fa08342f24e198c4a34b2153ca0100260044420418d8102001401482ab054e0dcc063818d02fd356e1148a691ab613f270bc6e30dae17d270ac2470e2e34f2551c2191545113628a844d0a1d2e7e31f8b9e9c27102c5c1c63f170534f63198d3c9c2319dc3a8442d809210b21dfc31504860efc1a44e0f8de6142a660c61d198104de26881370a29303630e85bd1819129e25384469c1b0fdc1fe8a3c9c170d340d683489bbb1b046ee86be9c131cf41e187609bdf11a46f74e0789a61bd240bc817109501fe03f81949c0b1d843af81b10b4d380e2788487083538060228047069937fe09e89bc9bfb090c1e483489bf709dc014827c9bf3196437a4df785ee018c6fac21904fd342668484fc9be707d43c0413d81ae04f26f8c21d04fd37be23985869bdb122420f4deb862e0c644374de988022a1a6f3c42b08b1379625b86c09bc71a843b04de188fa2aaa6efc4a1093e1d7a6eec6510d552bbe038827e8a7301bc13f41c38dee19f457787510dd217ea0d3c1c30a7104f60d3813c8513207414487869bb716646ecc73b0ec5375e2e686970c2d37560b1802702cd374e015841e9ba30c5c1f64dcf9a2a239450289291b9b28646b5c5330c5635aa6e5c005001e08926e4c277017a09ea6e3c39d071e26ca5f9c31917e537162e3821d042a0fb43094dc381ce0c9263bca45110e0c8c36687489207240c63b4d439a862b961bd8c36868f2b941a346158e2a18e421586148a73016429c81509b831cdc3a08cee9b7f0b6416e81ea9b7b1cec3888cf4827711d4008801307de0fb4434859d0e221454285854702750c7e009831e9b6b004400481069b4b0c0c3838ba8863f00440048475063e3372668c0f5175531c627086cf0bc1246636386d112321c82451c8a3130d3016383830307323012628c12b15892e9609987190a862aa25abc2090f1e22345d24b0984b624de5848720900f0fe462844039882)) (q (ReplayFast.packedGroup 6 0x1cc43af869d0afa30dc1c7890c9b771c1438186ff142a325c50987310c6a1a742598d03171e1d7c43585990d060044004886897331ddc38387050e0611b403c81410dfe2e646dd8dcf144e28544f28a230d3a01641018b971a561ce45004dcf8e061bfc3988dcf0e0a15d46ef4dbb8e0a1c0c37f8e511416289c50a854b1b75394638186ff0e6239446e7c59d1b9d3946382857514052e665cc8dcd0b3a39445058983144e132429f85c70c5e1a7456885e7068a183a728c59d0e62373e3af85750d3a28226e6c42d18ba284a5cccdcd0a8a2e6474c8a089b9b280c2a58b998df6102c259863b08ba114c5cc8431099216742bb84f115a2009c068810697332e6464880291ca1336634e862f18ba1ae421084a3088921ae34e86350d7111b603c846d1d3626b47488a0501de1c1c4be8703143624a438281410d8e1cc44358a191b9a307c6e7820313be0c9c3f3869d0c6a2c2c3c88d6d0c220f245b6822b19b121ae29a870712fa1c0c50d86c50d8e1bfc43586f70e620dec1c7838d06fa24244a3899501120c541e185851962326274dc46d00f21dec4d4891b1c8e03bc29d86c50d8e1cc474d89af04060c9c3f48a73196d3a6e38189b10a761b143638e9b06f621ae64987e914e621ac1f98c7a9d371bdc2ea8b410ea13a66501842b18b93a5e48d8e958eee24ba749c77b1d231ddc50e4e8f8c6a30ea236c46d1d0e2874745c77713593a1e3bd8e478eea26ca618c013103d2ce61c8837d0562266c59c83150de911b62368b4a8c632a64723446d88da1c0c743446d8c6201e40a089c9186211b450c89ad13be080c02c8d2b1d1911b603c86310282272438286f90e621bfc3bd89ab1346016434e875f0b4633ac3a8858306f611b447c4ceb8ce633aa618c14113921c1c38286f90e621bfc2e38e8b135a277c4be8a0f00b2132437a8315132a0df46188e8d8b062422745c5c70e0e1c1437c87310dfe1dec4d5896f09921bd418b831910de105463d46318c622d2e5a5891a9d131a0c25586b88c631c0c3188e8793623a163bd8a1a8c631c1c03c8d430a8213240a086c70dfe10ac5828a970222168c3188e850ef6286410185831996242407383270fd21ef438e814a9d0b1be439886ff12de15fc65686a30b9a185c1a186f49ceb0d1430846318856150426486f9081618c4278857f0b06316c6da4d438e0a33d64d589cb8ef6283a03cc1410e0226d44988c0100f2272c67a8a0d1cea3a0c0778a330d8a1b1c37b862f1a8533d63808e85180101e638089b51d0e283474187010a6a1c1450b8545146610ac5f886ff0f262f5c67a83f3144a18a403c4e878e023a164da85751d071ddc5154c018e02300267acda1119a1bdc63d85c7054a103c1538d2919e93a0602280490a2139fe63087630ec2169473ec6a1014927f636286c71446282c4fe89e49b9b37345024d6b925e35ac4f24e759cea279a6b5ca231ad6282a73dce79135139de0228e769cf303bc631446d8d8e11b273bc047068d39d64988a251ad62832739ca930a65397e36286c7140a397c5028533143139c6502857d120939be50f8e6d8afa2442735ca1b0e1625f2734c69d0c1d399e4bc870b141114ce29989f29ccb0e9c5644c318d8e30c2731c73919dd327e2bf8cac98f30164616491398f2327c4894a798dde139c2fd465f8436171c53c433b8cbe07aa050c0a10675022605080889677028459d489b8142226a70ec0a11c3930960508c24838702840e14db5814236d209dc0a102750c7e050831e9a8702846a14b6d81422db26ccc0a11b312e1e0508b8680130284004401181420042517c0a1145d2c1e0508b06990f028464340138142004a060c0a1018131860508c60968702845a14b2781422c9a3f5c0a10fd52b860508ae0974702845d14bc381422f0a547c0a1151d223e050888e814b028405241c78142071a6f3ca27072226c2034c0690812379a158c2b11305060e0ca855f0305398658f89b3073624e26e3cdc7121e0e4447c4c33986628aa64cc0a119320044004847519b9389e0508caf145e002466e49fd8a6627f46494b818c7210ac5c049fd952627ca2b1c5630de920662e6873f1c4d204e07786c50d8e20644098a9914aa27f272fca931925391e1bd83229bbf27745018d6b142136065108d6b13c530c60dc8c3097af18d42598452965f2524340894c8f631ec40934a019416243c2c0856f19dd27f6435832707e636024f9c3f910d527be29a872093d703d461549a78e320c5459749418f12203a3a0c11d1a99170621184f889432a645df449f8406391a24dc79d00b9076e2e081da849b0794126446d837630c2235c12b0699118e0fd832a814302844a0849b09421ae2051c71917ad02864d3874113fa27cc30c80a11cc6397a050c771128211ac05180a108da127c23184a1140229646ef8b970bce15d436b89ef079a27ac3a883a51cc1398e3898dde93e727cc4d3478780ba1e743c34e3d846a0cca537c2191c7927e643f872093ef14c41fc8a6f0e4125de101825c9283250423586850e8238a24aec0cb067125064d3846b08da25044fb8cb90eee38c24a0c94108da118c2ea86910ee2028c050849f0942280452c8ddf0bce25dc38783cd12ba27e26efc7311bbd25de3898dde92bb198c4ae89a70b7a082430d85e3109a2a641c68d8512ee127c2508ae31cbd) (ReplayFast.packedGroup 6 0x37442438007083134f61a98247164634f2601c701180537462e388cd0cfa31ec37b8a59108a00dc4208d291ba13b2e5f9834d062e210269ecd3d1b9e0d32764c353048e0d1a763c41516fd3b1625b8c908307020c0c14d358e7a34d26c1c6371b053b0e39d85a30ebd3b062e3862f18f6316435c86bb090e031606284ba962f1bdc10d8b169d7f00444394ebd83960292429c0090022004c4294ebb87461d4209dc00902753ae62b58cee8eb71bb4375834b0eb6143a75bcb87146d1aa6354849c9d6b04cc2a3859d0a1a10bc28786eb1cfe12cc0e885b89d672a3c62b4eb18d723abe06286ba8893317433e8c7b085a11244354ead8492184a754ce0118c22c9a58cc23f16313a8e4e084109cf30ebc3498da38b1e179a6b4c8e30e1223a2662c20307f22d5636186c716a931f6030816898c701b40524b938d8a0fe429584dc964701941a98247068e0d345c98d690182057a3bcc633173d18ae0328dd502ca030401982748c2b1b0c3158cc480f32c8c46c40698ef201a4381807918c6282203cc0690e061c1c4c086151466340c2ce80790dfe14fc2648a971d02143c21781390c8212cc5c38567160127f63bb8a2680d301a44fe870712f214d43bc8e78982b1cc43af49fd80d21854383896f0aea213e3bb89828a671a7442740698ef2185403c86c50d8e1bfc1238c151b461c1403489fd135226ac649859d0fd231f453989a30a6626bc34e8aa693fb01e4123869d0dfe01e430a8ea10b3a31f4553877713f933e629a8cf8909f18dc427449d8c2e127430740698e0a368c60a87790c2a01e403489ab0b3a1a7438289ab048e1bfc31b8ea280d301e437f8ea100d21ddc30a859d0a7e132456881110d8e279429e8ead064a1fa43de814b03723aa2756c0e71d5315dc4874ea38c1e17346dac5671b693a863828e858eee285273dc6371cbf1a74308484f909e2e5a6d1cc150e023a0c4da4c158c2a1bfc60a87311b46397a63ec5450c7210ac63e86129cbf1d0c75080789bbf1a8c2e68616982b1c043bc8c15141a318e077853518c530562ba86148ef31de46ef87031829377e38087791466340c30a86ff065a2ce438189b106fa397c4cc47798ef2377c38382b09bbf1de430a870712de0e3c2be88f48ef3185403c870102821bfc196877918662ce46ef8cff1cbf0f0c59f4cff9cbe33fc1c889869cbf3aa44d94ddf8e0a26ac1c88dde8ef30cb430a80790e02050437f87430ef22ce46d18dde9bcf3a8c626c38f06fa23da3bcc5ad136a1d661c78e6e8c2b1c1c38287030eb2300403c87010dfe1de450d8a0f12fa091c5e486370d3a185430789df0b8e397a5e4c97d135a0dec59c838f07220e341be8909143a251c4ca83c3062a34d46268373195e063c00a8179111e0864742800895cb1dec4d847798ef214ec3ac877b1cf51de63838703180201e438086ff06f62ce457289b11302379c3bc838f071a0df4486894b133230941e18315195e34d40c7837310c6223c0bc821905ee2f240044b398dd21b6437587310e7a2ce47564ae595ca3a1a756c9b319fe261a754c37d13353a964d4839114152b963838ea91d4a30041e18ae50016000c006886f17130df455a4ae58eb2300475283c31d5603bc03c824702821d0c6ef853b0dfe18dc34e8ae51b3e2e22755c9a906fa2642754c77b12dd3a9e2b8858510e13a965858c009d47261c1c388f89bbf1c146ef89aa9d0b0bdc34787aa9adb19dc2fd4d038e061c145094b938de2091c3098dfb1b9d1d665c9875918d9316e3498e088eb31ddc5c94069848e13242a08b8115a610ac31c86151d02142c3098c5b0b461d6437885cf19ba01a40044b938e0e1c143818c0100f21bfc74289b1135625bc4d984c9048e1cc437c8b930c6e1a746cf8d6d1713340c5c44b938c66171c5c98e910de93a163818e850e0e2cdc03c8c011d4218dc34e8d6d0dfe091c6818d9f0c1e1ba42e38b890ef628725c4ce7f0ebe0bf42d186bf0d76120c05f868500122e22750c6370d3a35b43828c97142a091c3988b0b0c22365c1e4842d1d3f2e1c5b64ddf8e0a1c0c37f8c97142628541238dde9d3b373c37a4e9b8afe092a74cc3c3062a0d42748c2471b9e34f26efc731071e0df4483899307860c546ef8e1c9ceb090c0524e51882217e270ec3a506e5377e09e83509ba3134437a4dcf863237426dac5730a7e3874004801107da2a5a6c0cdb509e135ae2a285b899b30024008801310d1092e008800900260052089c24b0225317e316862913c12e6600482208823105420884750022004c1f54a418022004c0048862925b29042f2471d8b961bd21bac4110d1a17f203cc37512361ddc03c446d8d3a2e5a03cc37508da01e438289270b3a1c0c49686ff18be24ba1bac71d08da01e41ba8b99135233640ac89b296630c545984cd98e0a26ac2ce870313621bfc62fc73118bd2e6638289ab0e0626c434e8b970e721cec2b98cac86eb1ddc1ba4813896621aa1bac46d17321354382870300f21bfc1ba8dcf0b3a204c6b587310ebe1a746c048138e061c1426a8dcf01de2b9451389e50c5e171c34e862d00b22e5c36c873b102638c466c4ae58d8a1b1c39886f70cfa2b943a84dcf9b9a377a1bac07908da1c1c3818dbb0b3a15146e78983144e18d421587f90d3a39d41ba4dcf88da01e42ce8b9901de1c0c36286c70dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x2c6603883530c7e2c6422d8459081e2bc4694812b02ce030c5704ca7860a329a74ec5c90cc1355e25b845a993f15b464f4c6382ea318a5e4c76f1aad0e061c08bc89d2316f430f8d169d03102c31d84529cef0e3423140bb8e3204cc0b2816301762b82538c9871bce29c273ac47b0805390e1018b669c6f1cdc37c86f497130c545c44dcf8de6373c5f440cb898e032c27e4e27842609d417882f7014937461c0837d11e537364b0838f120d36ee00180651a960bc410c8d71848609d26abc77113591f363bf87cd0475352e03280ff1a86057c0e280a49a8701ac0e5815e9a6b071475e4cc59cee39d41a34ca79a962d9a651c585049532262b8824a990f1cdc75d41cf948a29540e747b385ae35c2091c7b30245318e0e2819497c315c47604b8997c22e22612c42311fd0a8e1c682a28087010c6314c038cfa18ec2fa4be186a207941b84bc99bce254a5cac38f11e12e261a8837105ae093a5aac0f519112d2e4518996967303fc4364b2b965626d459bc76f13592cae3bd8b1f8ee2287a45dc03d008231a445d4a93890e1d62519c3ed0a29262658f8969072a24ca426cb2b12a60dfc499484b971221b23bcc3f915ba29546518be087070e0c67f89688eb331ec33e8419006e211238dc0f901fe21a237fca930655101e1c7832a83ab173c7564069805200dc22b40618dfe01a4381870700c2340c51988e9130204cc0ea8a1b0b3a151c28680491d690d362ce81330a8e143c375850d0092305459f82e11d6631820eac0610e062b92030c70700d21bfc0ea8061069a101c64b88d5122e228430ac5470b3a1a7431b846d0a66292c2f386eb05ba2e5405244078dfe07541a684070c2a091c2994615880e0d340ea870500d21bfc4718353048e1a7431b849d14961bc47544407869a01840ea870500d2234449381330b3a151c59b434d8e0e0d344be84071c8517e60bb80d88a03110c057805a880f01840ea87070dfe0d3464b891711421cc434e86371b2e2e1c2418ec31c6e1aea1a6c069080e1c6c03087050dfe33d40998b4b06a6091c764834d17e61b7c37983170a022da42fc86150ef621bc00186371645185612381d50e0e1c0437f8bc9140a277c00a8a1900060fe46308b55154608244a345f98266150c5d28d5707d9140636f86f1048e1de4748418d806a17e203cc00900263afa030c1d500d201e442580610a8e23644ab873108d9018603089ad1c8e0184425807900d223642a489a30a8626a44d681d50dfe1cc434e875f0a0231744d782030c2901867498061109601e40c6877b00d2239450c85430a92281442689de831b329c425406183aa1c1c38086ff06f62ce41c88759131233fc7308dc7056223241e18315127632bc1b98cfb111e05d40bc8061010e03fc0048481090e063401c498986fa0754383877b12fa3b2c4ca484b80f20754382870300d226ac4718d430a9a154450189dd109621346e68a10909b18b4662484b8e0a0e441c7884d142901e60ea87070e0a01e442589891356300c4b749898e0e01e44c4884b184a213a61cc7390e76004a612c1d51d42300e2ce8133166f2b44375846c9313212c03c81d50e0e1bfc39889890b3a1d7c3518b37026615a45c9c57910e12cde2ce8ad1099e15e40048c869313212c4c4874303aa1c145c98a03166e2844314820316aa0fe46dd89dc972715d44254b37889207524c4c1d50e621c1c37f838f109a16743af86a313123a9c47a49898e622cfc1be838f07862622426c7050afa241a425c84d135a391c6e8884d135e080c314870712de1c144d5807903aa212c5aa83f3166e26a41fc8c0313452cde39884c9174a1be4278810301f60fb46e78c389097374442689af040626b403c81d5166e26a461289a30c2b18544258a731725309642680790e0a26ac383896f03aa300e2158c24966f0dec398870513561c1c4b781330dfe132437c85831d02143c47c8de70b4615fc1cc83c3062a24e43f28e26909b3a4c74e884d1ba201e43838b3704a607543828c030ef6307c50c820316aa0fe44ef8d15184b358c7474c038266075439887430e020dec1c6837d1d8e1dec4a3899507860c54612818f1a6a300c00a4ec79d96313274ece93109a374403c87071d8e2cdc0ea873104a61bfc099877b183e2864502820309922e9437c8b550a1e0fcc2d1857f09e2092c08185cd1d393b1e1c7877b1d1a2812760c585001137466e889ad1c8e329c6a14dd19a863a4c653c1d50d3a3002601c88f01fe01840e58160980319f476048d78df63b1a426c705139501e603488d91ba201e460088e080f301a438288e31ba21b0c60188e70c52094c6538079109a17941f9861511ba10ac5eb407980d21c1c46a88d903aa1b1c54c832316ce01e446b8ecb87862c2a6e8c069080f101c46c4c0380d21c1c46a870511c6094c1ac88d903aa1bfc2e387590b3a1a743178b970c1e179c1a2875a980315d44abc77711d51d6603484078ef623920eac7010e0a285c03488ed17e21bfc4da8407126207542a38bd0880f04cc4668353048e18dc5918eca83ab1c044da8e830e02101c51282030c5230042d689b500d223b43828a1717e204cc2ba8a0d03aa0fe43ac8b5483ab1c043828a1717e2279c31a8ad31b4207542bc85690012255a203c701136a1c1450b8bf10dfe18bc6018a1f080e10cc741857518f6) (ReplayFast.packedGroup 6 0x332466e89510e261dc43c983af1bb61d8434c85791969337666e8cc9023a2c0c7a0c51f0afa23cc0748f3f9e2a1ee479eca551dfd222608e87710f26147c3b1858f111220e479dc7951e2a3c425c9cb930bce21c42d88f39975618645c84b938d322e4a66bc47519ad3cce718892f0c52288a775c7131c0f1d846ed86990af633ba0f3c1e7001e381a5fdc7050a3e1d8c3b0858f0d3a222451382290c362fea66eccdd12c1353e6ed857919b1337666483af0ee21e4c59f8b0299af004466e4cc98eee25a2592c90f0af628724e3c7310e7a266a1dec19707791f6e25882fb1dd50a8e0fd82a30fb62e9a45ac4971e65182e28f84f31176332466b4197832e22d2198cdad1a9e3c1208ac8bf13e21e2c4078f130fd21ef43f08a69060603bc0308c2d02960cc408a84390d9e171459289c68873182c302843908493cde0778f130a3e3cd608e8e549c8b04746a34a4f8b3a1b843758a4f1c893cce24a8d5f13d939f63b187610b4239f2558c565156134ce32d8d329e632444484890d08da241a6f4c57d11ed0a8605682a11bd13cbe33e87509aa319cc4814d018e7e34024a4c663129218a424f4cc19aa217d2629c67d1786330431e8c529e5b03dc103832a93130a744c44f2b872e0e3c4b4440781ea101a75ec6410d7d0a865f582a11d792afe2158abe925b1b444964f118afa23ca6a9cd5310e9349619a8337047208dc60c4a879812052c1ef811b015a2b1c1738a8680e7080c19540298816116422980bf00e600a40138d249ce712fc7398922983706e40738aae9047039c60447a181063c4460d44a98f42208c2544f298cfe17ca6bfc11d14ce08a46bf4eeb8d0e1b026bfcd7f181d31262e48c4895f7102c31f8afb1dd63492793c641170e2ca23c2c03707d5048e3c281229e4b0c5c43649cd821e273464e4c7d820631f2791c5810ade3b52701c07100ca380a790c6210c36278278fc041007e181a334c6690bc11e9e38b824706a103360cc80cd0f4d174e2a287f883d319740f485d2955b2ab478a4ed18a8a10ba23ec4e508fa062a66ec00900263372763c04308a93aa66f388f29c9303d41c78a5c9c0318cc78f4d9181ee39223bcc52b0ef127de31389f69a7b1c0c6c84b238e2e2c8a5aac7171a79028618a80a08e171c2c76845198a322d524f9c7131d5125c60308970807700ec4f942318e1a08c25b1cec716c52b1e1c68ac68883380422045218e121482653c061194d364630f8d908c57000c3154e7f8e2639fa30ac7110c292c8e0018b229a7b18cc69e40a19c020282557c061155d274603089d0975301845d44d4b8006352a768c61f1da13b3e3868ece9c4f003471347598dee1d62754c3531d510d36389834c8eb71c4c3ad45338e2214ca3a0c70d0e81138638484e094eb0e2453a4d4d80c23532786c3a11e1904d618c813498af074462b4f058e123c125a6c315169910362a7840c9d4301bc7504c038dee300a606c70918190e060c283809dab0e8476a4e1d8e6e387253cc6dd14f1197e317865e915f01844574ec18dee3b0274dc5751d3535b637b8d6c9d871c447614e998e263a62598c7131661377e3878dde83ab1c5c0ea4b2f8baa2cba714c6851c5138c633e8e30849b0b5c1264f1f8b8e2c5a78ec06b04e93c6e0728f1986120c9209cc0450272029278bcd27066d3c560dc80e902952ee638c8bb89dfb09b43604c3d8d0a321a609c6530ba52f7e25f8bdf104a108c1148c3d182506de0db8efc9e270c0c6494c31802200246184f1186d206521f4c3e307d21782787c05904bd3c362b5857b1dab3b5439f80109903019c64041738c822e1c29c824304ed04d609a817301b114e63208b870a720292660c6f70c7a19f45e185f2982729a42de8cc11826209a59cc0f91671315e2a88c569e171b8c3304abf8c822afa784c42f195627725e5c42117953c1e1f283e90c053c1625f851b0b813c0e5e18b1489c318742704f0181a60de277fc4bf0a3a137a5fcc71717f13bf60df87a29df71bdc4b247a7807a1e9a77cc6810d813bde02c862d04c111067058b8704e910a622084470c4210a277ac68f19591eae44782fb0f552a4e5498c7a958f0ba40fd8ac707bd0aee39b80891182092c76a82bb010e11c2779c3ff09c93bc62e485f4954f091c55349f38da60c1c18489f30efe3bbe3cd805e9da70c247694eed8ce60a9a775c10315753ba65768d8498a7314c20c4ee7937232226b6c5c91ad93b962e4867718a53b8e3138b5c980f186c6034ed381ca3b4a69cc0f71a7137161c68a829b2b03ec6e245218a4218942118d949dc3174471b417f86e205fc1bb4e37863638da062c0c50d753b7e2b684109dbb103c2fe4edb904a13720bfc1a902fd3b66098850c9daf19cc0674ed5863a05dc68080109da7130c61b4ed1846a31d275fc2051d7d383e3738e0e8bf303e42fc4e9b8ada3a6a767c23518193b363b589b29d9703d452e4ec7807a00fc19945f9863a04b42fc49419282109a1e8c1a307a13b063458c8684630cd419b811f04613afe20085e4989f2f6c1fc8c4e9d7b0fe455e45f989a217e275dce03006e13c2227c44f085d3ad6104832a9d671eb443e41eb86ca07aa6dcc353170e0bf40978ae11b713ab674089ae958b2b1408183ec9b8b040c4374b0f848e1c5c3198dc5161d3a9e038840b0c7e1162750c6411aad)) (q (ReplayFast.packedGroup 6 0x18ec5c845338eee243c74989690a6614d438980ef00c21f9464987e9148a29cc43b8721115224bc31686230c520ecc4f28a2714461cec7188812915314d43908619119222a44f284b316a6071c3ee8eff142928e6037845691531c4c5ed8627144e288c34e8aa68fcb0c144e3899b07863baa299c96900c2014c4c18d4d1e261d0408887e1148a285453388770e221674575822b0a6a1c8430c8533125e327431683b3144e2d1c4f24533919214cc5138bdb13ca12cc3ee8b53038d1f76259859d1ad51e9e4b3874113010336279873d0ad62cfc5cb83c70199013e02a804f1a49017e053805e8b2f06742ca451f87860d221edcd7b11510ef633f863b0d710ece31686230c5227945138a2310261a745c58e30859312e42c785990eba13ec11488750e4218645258f330d710a8e3208a4a822b15ac2bd80cd8d3204ea03bcf4b1d09014e1ea8771022a033436f86d7059226143bd82a30ee2045406682c9130a1ddc51586f7144a25ac36f80770a3e0ebc33183b307b21a143398683129e014c15342c9822a1dc44b58077023a3952093c305186d033603b851f0ee21ddc08a8a2b075e25ac1d9818503723cdc1ec89850592033433186850cfa19cc341894f07522894153831500a708242ab8ba700a61fa43f389310f7a297c78a8c55024d033608a877100ee25ac1d981b91e6e26143bd8a1f01de147c25f877714560ebc26a814119a2073c65b8c370c321ee44178301060a3c5454c899d02222e9c64380cd03da253c70b8bce876704543b8877714561dec73742c98ee21ddc08a8a2b0f261d444dc877b143e01ee2b48eec80ef04543b88a170eee28ac1d7807b00ee1b7c4b582c906f60e3c1c6837d1222253c4ce8cb11c72161415342c9822a1dc43bb8a2b0dbe1c643bd874b054704543b8896b01de018429a877714560ebc26a8141143e39bc1a781cf03721c843dc87dd019b033425686e0832f15f45154127945204443d34077822a1dc450b807b0e321ddc5158793075e25ac0cb812680a703bc3b8811513a627fc46581fb00ee0a8c5d38d2b05921fa402987bd0779065e1bd838d06fa26e43a8894f133a1f9433d83151931049e3bd81150ee21ddc5158a1f024e19cc3418569054d049e3b88115143e14d44b580ef00c2285c03d8719065a1ddc51589d313fe0ebc26a81410af239bc2b4834f1da6073c0dc82a70e421ee432281971e2a044409387af019a0c046498c370fd213043e28a7308fa206a066c6e106960d4425983591472314c51240a981d21e540a880e903721e543e38f150312062c05480cc80f704543b88a170eee28ac4c2807b0dee2fc44b58a2517a21dc408a877714560ecc1c78e6c87670c0c0778535022a1dc47898a9b148a0f6c4988877185a1c8402586270c36279c5148545157d01ee3b88115142e2f4408a8771130a0ec44ce8777145615f4488896b071e0c0c6498a4510ee1fa43e280e903720ed41d98bf10a6a395461681110e4201ec33986830cfa0a9c5128597099e189c30d89e719e628a203dc57d1222321c2bc8569129e30dc0c582a7098201ec05486451779337634c8ca2931f15f41d44269890e1a246d5411587b60f5408a826919ba0ebc79b877b19ea09963b887930e261d8c2ac81410ee21e4c07784bf00c2147c38987630b1e351c088874d16161d8434c898f04ca265450d824b12461a0c3f086e1045212ac78289de931f147c25f80ef10c70c0461b426596161c4c0c7834b06a209ac73e8359047e09945af8683197632e40048011131e082443183050c362ea23a6c7130ec21d8c18a8e99031e1d342b28e0706e51d3659883591d320994389831504d61d8434c874d0dc2353c240824a9c0f26f41d18d329a9f2d7c73e474d862a1a6438986850d0634cc66b874d127533d61348cdd01de0ebc4be85790ad22e4a258c919175109ae1a5835104d60d6208ac53507b60f5408a877104d21e4c66e83af096225ec3898cf50ec21a646a744b180c23c4c5228cf510ee1c84585861914262f6c4ee84b30af215a45c88cd8822b1dec08a83d5075e1dc41348793167e23043888cdd01de05043b187611cfe168c2d2869904961a0c2588e071846052c02581110dc21b7c18a89b90b0a0ea40e9848f0fd6031a703c1cf0f711b861a5835106b209ac13286c0822b0ebc3b882690f262cfc4be83d519ba0ed41d983af0ee209a43c98b3f11821c443b187611616169434986a114360294053811484d3337407780610eee0ebc0a0853504d21bb4370873b0e72271c67783b11246260c3f48a4507b63a4c3de8877095a052c39081110c320d2c1a88359048e099451386c10c3619fc51142698eee14d44648cdd01de01841d7826906021b9c7a4831507063d1c64984f307b63a4c3f48a450ec230b473e84b914e621dc34e804b156e1c8421883f30c3210f422b89e484d31ddc29a88c919ba03bc03083af02823d243898e07121e3d1c0dc877b09e612fc50e87630ec2376c73e84b90b1e1a7434c8d47086233bc088834b06a20d64134826b04ca1f6c36083ad1a6619fc24483711446115c4cd8e7313c9381e3bb8f490e260ebc7038e929e972cfc7494f498eee260c66e8e55023a3d1e7a38e929cab0f5429a80ef1e260f6c72a4f478eee0ebc59f8a14895f12bc17b891c9e8b26541d8897c9e870ec44c14cdd9606) (ReplayFast.packedGroup 6 0x1dc400c87930a6a013c389831f01d213542bc807501522c2c34e83c907861d7c2cc81390ce617343008751102616c421686bd0c2e0aa419f81e7052902a618f804f00321dc43c980750af214d407481b900a6340c05484b914c615a409cc71319b2335c25f8863196902a62bc871302d602a468381138ad211d2054c5790b3211d42d88a6280eb15e4389859d167e341c2b48cd70022004c00486f3068228ca00cc31f0eee14d402780e90372014c46480190dd21bb4391873b0e72271c6778075142a12fc38280a9144e1a740898c95129a272c49782e907be3cf43ff41138e2631842f3858f0b42351c08980a481531ddc50a89cf13f6231c07480a914460a943db89e481531c1425f853501d206e402985bd0c361c8443a888110ee29a4401879514aa343c18983df1e2a05441ed80ad058a046c3d140758eee1cec39c8cef119214d40dc80530b3a01d434e89cb0bce24bc6308c95129a0ba41ef88010f763c545d981110ba6279203ac7770e761ce467789c711920cb403a848d0eee289c27989cf13f6231c05440758b3a318452785e70d4204e200cc31f0eee232429a804f0e2603a40dc805300322854382816b012e12e41d980751d8a310c4f28a230c4e2b346d6407580a60c7c0dc804f0e2614d43bb8019142a1c14464816b012e0ecc25c80e9144e10c477f8bab105e188c31087c7125e27940c5806f1d4201d42db80c6876723241718b8707be24bc40083b31c8105ae3898c611cf9006618f8777139e27ec46488c70a6a1c4c19680e90372014c279859d167e2e5c2368e7f1a0e0f0c3498a271336006467780a90d5a05ac4408877100629541ef82bf89be1b4c60e82be82d7133c513859d09aa2f6c0b589e50bd615146de834115a10afe0dc8053057d05ae381872117b6188c4f2892f0a8a01bc69740a98e0614d407481b900a610e40b586c90152307221cc7030a6a03a40dc80530da21b4c26f80a9904a20bc534880301520f7c16282e30c322d7a0b5c53501d206e4029816b089a0f7c3ff87c314aa11f200cc48d08ee1ddc5138703014e13cc4e789fb118e14d407481b900a600640b586c90e5a1cbc60e881d104a20bc4068a6910061e5405483df02a20b0421c40198eee273c4fd88c70a6a03a40dc8053003105ae053853501d206e4029844d02d60f7a226c5350372014c1718b5f0c321c8415fc875057e2202188cbbd0a290afe3fb80a9057e0d7a00cc6d30622137c41788030f2a1f1c05483df02a2062c173801900f90a2628a844d085d05ae3fe87ff10021fdc3e187bb06be05ac78a8a5509be037c26087b10511013e4fc8771063e325c67987930af214cc027897b155a2604585870f0d3a365c3af83cd0b320b643008870955b15e429a831f01d206e40298aad0ad221c2556ca63096625cc3dbc6211755013e18f81b9192e33cc3b887930af214d4074804f16161c3c34e8d97182a0f342cc82d91a4a18063398b4e809f14d418f8053009e0c2c4cc8993023a3c543db87bd14ce2a9c43f83330c021c82027c5790a6a0c7c07481b900a62ab408e89ed1386284c02789dd096633d4531c6990ce62e4435e861905c61c8453183de8a670c7c64b8cf301d214cc4bd856917252a1e2008a86972722842bc887117262d0c25c8f388a671dc43c985790a6a0c7c07481b90a661c3c34e8c150b3234ac692cd25097e3362695cb0b0ce61d441b28b4e8a6714cc1818961023a3d02692c58f0b32391466c45338af214d418f80e90372014c556811d13da270c509804f13ba12cc2998cf58ad23362299c6731722321c320853312c133ce3bb8c970a6a014c50a8983023a3c543db87bd14ce2a9c43f833308421c8411586190c02397c51349f98ee227e43c982e099330c0c61b42e1967e16743888c1505c2341c2368579179e22a41e687dd035a10bc28a86f3099e335a5e7c57902771c442ce8d07167e13cc1e38569027527e618f8bcf109e1c442ce8d070a6a03a40dc80530e0e1ddc4cd830b155a044464c86eb0e7614542878cef0a8a279421789cb125e2ecc31687bd13f132664cd830b139e27ec59f8b9708da1a8451388a9009e304e3ee89e4979f213c39e8b970d2611b43888535063e014c3838777144e2f3c49783b30e4221d45338a6914692f3e39e8b3f11922d0c25c846d144e2e5c34983c709aa2e1c5e78301182627942a2864100de1b04580845d0bd636f2609c6d10e0e14d45ed862110ea220453487950c0a0cbc78a4bcf939e27ec383859d0a6a03a40dc8053155a044402789e50a8a190456884cf1601013e383853517b621d44408a670f2a013a5deced10a1d272e256869d0c6e123435c404f809e05422f5c5eb1bda001c609431f93960c7c5964533928a2b1c493431f93960c7c3898bcf01de01843b885330f2614d42c28571069e2ef43bd824b19ba341c3b083cb0b4d2ef62b885850ef61c84460824b168e186473f8cdd1d5e2e424e5c9cb179e03bc29a834f16d5272e2be85328e9f1d04507431f979e03bc3b885330f262f442be85350b0a15c41a78bbd074a1d3c4b68c37063e12fc4e5431f80c21c4418f86991a0e1d842d283cd05a638ea5f8c6190e412f4647a8f13148e2daa4b6c303060a25b25e7cb031e2214ca5dec7710f2626e43a8877b168f19cc1254abf8ce632e2553c70d1afd22a60d183cc8fcb))) (q (q (ReplayFast.packedGroup 6 0x1d8434c857910a5045e3bb803b097e03b407781390a6a045c1e181271335045e00c86d902721ddc464816b097203b426a86fd007612fc07780610a6a1b5c36f81411bb61d8c718858f0dc2044427d81cf106500ee07680610ef6074c50788bd027214d400c86d902d61ddc50a86f7142200ec390861b0c4e18a450989dd124e1a74151403b83a600643bb8a150dee2844076877b141e22f436c813902d6029c4e180ef0a6a1dc40a0888110ee2a643ca8a5519262e9c4918073041a264c01d83c3199a1d32076c77b12c6061c0a681390a6a00643bb80ed12ce045c0748f1112d1046e74782291b35045e36b86d90d3a1d7c2c785d50e0a1b6c44e816b036e1c8443a8877045229546af8dad08423a3c4ac40ed830e053412b80e91e2203b4074813900321c1425f85350c3616f4390887505060f0c0e98229117622d4440880314d221dc3bb86d90dae014c3b889cf1192266c487816b014e046c1648143022e0b141ef411b9a0e15ec75c411795ba16f430d8705097e046c08b878b0f46343c433872d0e5e206c34a83ff0c0a076455e4257829a1c1429a81870c362fd20c3c0190eee06fa0a6c1d312c104e60e98c97003204e43bb8053029a095c3a088a1053e14d436c86db050a1c8430c861b0c4e18a40c38973122e365c6338e9e850b0a14029801903a604e40a682570e8222843bb829f02820d5c077888110ee2a6452a8c93174e01cc6d6896d0f0607b448b83c5078e14e2142c1d3192e006409c877700a6053412b87411142260c14f814106ae03bc29a86d90dae1d8c3b08b0b1cfa163c34989810662186c2de89730e4221d44408a6915321814039822b1896245a12bc01903a604e40a68777192e14d4029897b142a3c4c37b87e1148a0a14533887715d61c84115861b0c4e284c62389dc82731dec0298138829b074c00c877700bf06fc2ea8961097e325c29a86d90dae014c0a0805f113a0d5c4a8811d111205344b3869d182a163c27d87f304520c2c43a89530e422d0c0dbc619149639720a6c11d113a14d430d872110ea299c1148c0f066638f46be830b045624544ac895318962d0a02fc4bf192e14d402988c9130604745fd814d01da017c513869d1b2e1d7c2c782c90fe60a84185899a80bf047446489cf13f6231c29a80530c361c8443a888114ce08a43ca8c0f066638f478b8d7d061608e43cd899b036e2d0c02f814e829b05342c7875f0d3a289c30d8baa837f3bec4b4414d8c16047425f853500a613ec6a387f3107220cc11481bf061e0c343ca87f514aa21d40a68333156e336c390801f0efe10f412b8eee85071b6436b87630ec2163c34986d70dbe08a453484fb05061812142ca110e8225fa0e9c77700321b6c029853503a60a24030877b143a1bdc50c82bf0d3a2c2c142897d07862cd44918a4510ee1c8430c862718b2277a142c5350dae1b6c7898a9b0fc224a45338637050a2baa15fc28900c21dec0e980190eee287437b8a1901de14d450d861b0b150a860528b431bc50a2658181d38a6a1ddc27980190db21b5c029877109aa16b42ce846d172e1d8c0f386930d4206b40888045014a029c14480ef13a2074c2ea86fd05420f0c15f899912461fa43de8f150afa3cc215fc0ef00c214d430d872110ea220443b8a6915321e5452a8f0700e6324c5d3814d041a00ea150c05301de274403085351302045430d8bd10e422f1478a41d38b3a1b6423681e702221b5c3b18d070a6a0a7c1e182a10dee074c4cb8f15152a248a150c0ef0a6a289c4cd89230fd229143de887702962f6c0d98c12853f260c37b897e851314d44b489670dee1c0c4b2861b0e423cec44041e78dba1b5c18841d3921615ec2b5885283332a943904139827225f20c3c7a7142504e63a7896280eb161c33e848709023bf42fe404f896e2f4a00cc0191d2614d402787ff0ef6291409c807516160f0c4ca892312c504e600c8535063e013c40087bb1e2a1dec46088790ee23a4c3c9813912fa1a746cb8707023a1c84507861918023b0c60f8b870d76120c5a3404f863e006429a87711d261e4c0dc818500a613541ef82e3009e1c4c03a81871615013e029831f03720f7c17180190ee23a4c3c9818509aa013c585870f030f1a74144875e80eb0c7c07480750ffe1dec0e7896280eb0c7c74980e90372014c1ef877b13e2286c38180750cc61a1433e8947143234f4173861b0e42220443b87950f8e295456e8f1502a23154638829f054206640c340758e0623044f882e30e260cb43b8831f1d261e4c0c2814103a603a40dc8075078631844ca81e710ee295477f82be83cf1c0c5ed872113be18646f240759182135403a8589141e161c5d58481104104e600c804f0ffe29143bd897d1e26258a054c67d179a17f2027c31f00323a4c29a80e90372014c1ef82e30ef639ac50d897d03ce04e405484d5030a0a244be8e6b0a6a03a402981410e220c4c02781111836258a189c4d5097a133c26f858714aa120443b8bf10d810a263ae8559194a161a0f3c9f101d206e433186850cfa251c50c8d3d05ce186c390888110ee1e5452a8add1e2a05446388119054104e646087710f2606140a081d301d206e426a80750153283c08e8f3e80eb1c443b087630b121a842d28587014a120424786c1018e186402587bf0e41013e56885150512155422586c08033) (ReplayFast.packedGroup 6 0x5f453a89868897255421c80610066268c316844b11021c8429e85250a6e23644d589ad1b3203ec4d9886f0ed6172c0ee89b51a461c44734842e8897255421c80db03da2a641958d9907b510e64aa806101b607b430c863b0c5e268c217844b11022a64195832707b60c144c387370871112e390853d0a4a14dc46c89ab135a348c2ba843d9d9a26d221cc751137215b433b8cac87bb2554019821310de034c06a80fd1b8e379c39b83770ada15fc44b43db92aa00cc6e38e6101fa085c43743b38e7e05fa1cbc5250e410e0e28e84bf19ce13e408f89408703189c29e8ba8866708fc71343318c7a3be218fc7130c6e2df2189c9a3085a188431389b118ba26ba188c0610a56189c390877910ed0c3631b8c3a85cf26bc49c81ff12350b2612286a8858b0ec43ef42c1987232fa15fc7391ab10ac62f686f4854718f413f429f8c76355a144c1d116550a1638284230c42181a141c20304c109ae292870303323032132c49910ca1a5212cc59d0e22095e6838db483cf1ddc50541d58cfe1b020e9c24717f21bc430941c78cf23bc20dbc31d1e01065e18c8830831f026417b8d368317190457f4187948a05ae0738a5c829b1044794413b848e39ea08ac6f10b92335a085c21504ed03b61048d8481af14fc69040779e6a2972029c77b01d900663b88053003225ac3bd838f122203b4619405f841a36c2029c01900a6017c1c08ea880bf014c03b80190afa1dec4ca837d12c5014e3b880770f26014c18a801906f60f0c0c78141022a04f45a2831507860dcc38987630aca06ac55880a5145e035c13587da80a700641ee805300320454596838f1605014e03b8019022a04f43b887930a6a0dec0298ad700be0e3c08588f480bf00641bd80770ee21e4c08a813d15ae15e43a1813b00bd042e788810b01de2aba09ec127172a24ca093c393071a23ca08ac77100ee1e4c00c877b024e045436d857d0d0a16142b8824b052204e634c8660822b1e4c08a41278afa251c1c68962822b0dec2c285710ea2045c339838d196901de00c80770e7a0e0a03bc01900ee371c4b48019072e23ca085c111023a241c236813880ef006403b8382819b1c845368c0e80f72cec2fd40779d26050403b835900320dec03d831507862cc41b98f4b027901ee6648019072203bc29a805305620f7403d80cd142901de749801919920e444648e6106f601dc18a83c3168a32c44478e3919f6071c0048083095d01de00c8cc90722232473080ef00c214d41bd805309aa0504158835700ee0f1c5a1810b0e420f7430c8a4b019a0452085c8c916860f1c1e2814110ea22045338a9915d62bcc11581ed1546049c786810a80ef332400c82b101de14d402983dd019a01da09cc59d03cd049e05281c705ee1e8208dc4bd0de9045e3398cba819b0474557407b8af60332031c4cf0b46143a015c063043200e200cc771003214d4015807b0dee25ac51280ef00e6045c498407380c218a453e8072822f1dc400c802b00f625ac030877b143e1bdc512811b13ce12cc02980ed122206e4077853513fe045c3208b13129e08245d387e9149a29143de8a73100221dc390861b14522e0409c411b80c214d431383f90e422d6443b411780321dc44b580ef00c214d40298141130a0d5c78983030fc229345228c2d14ce200443b804b15d60f7c390822b05c62e6a076c57d143d01ee3b880191d0500ae29a801900a61dc43bb8a2b0f2625ac03080ef0ef6287c03d8127122206e40158931158e253c1d1899d12460c145268c2d069e2004390825907bd00ae00c8771024e24440dc811b130a25ac030877b143e03bc3bb8a2b0a6a23344ff8053022e289407689e709661904589894f04122e9c3f48a4d148a1ef4539880110ee1c8430d8a29005604e650b8a870c95045e2bc80ef09aa3c0c62981ed1a92045a093c0190ee21dec50f8777032d046e3b8801912d61dec50f8777145615e4077853513a627fc46580531e26353408c87e10fd2293453387bd0f8a29cc4008aeb1cde15a465b84e503720a9c2608c2307be062c32280ad0582378208bc67d178618ec710407b8af201ec3a840ed8c4e1c8401dc87714aa2f72015c635096615142158ad317ae116c0ea802b07d5006601d80ed00c21dec09c853500321b6436b86db09aa045c2ea86fd024e053450d869d16161d7c1e1858f166a248c73987e10236277a0a6c127003203b408b803b097e018409c85350c3616f4390887511020a0c54c83c312462cd2093c117007612fc076806101de14d409389230fd229145398877156e1c842eb85df183a329a093c019027203b408b814d078613542ea81270df905360a6801901da135408b85d50dfa00ec3bd8139161609940dc857d1219053600c80ed09aa045c2ea86fd007612fc03081390a6a186c2de872110ea22041418a990786248c093c8a31bd1045e3bb877b0032045c50c86f71439045e3bb80ed00c204e429a80190db21b5c26a8117029a1bdc09388c314420f0c630869d132e12e43af89230b32291455f887717e21ae20a6c6d90dae232437e8a2702d618bc34e84b90ebe1ae42cc8e30822f00ec07680ef00c204e429a81d300321b642ff8431022e1bdc461816b0972049c1e1899712461fa45228a7310ee2adc3908bdb07e6186431189e108ae01bc495412780321b6437b86d71bb6)) (q (ReplayFast.packedGroup 6 0xc0c50984bf167920e6572857d143520c641c877115ca286c43289e30aea282452c8a2912ce2664418886314420abc522887700c21edc25987210c3215e42b48b91148121964b389991062218c510820906fa0c145728a1b0c4e2ea429885751411218e37b87a7133220c414e8ae51066286a41ccae5143619cc34188389067263c3a848318ee228a45728a1b1296259c2be890d0aea282407a8c2b148a21dc35acae514361cc43428575141220744b38061118a1edc390861910622a3c41986990d6a1b0425688398ad2290235ac81d15ca286c46282f90fd61ad454685a10aa216e2419c6190d761ae417c84b3151920c61798e2c8f6f20745728a1b118a1edc28e8a8f1426208e3508b96807714d4077806100760f6a40ec9b113fa2074410cae50aea286a40eca0911d200644d8480d8a9e3a9a3ffc54917750e26182838906451ff639e86df0dae12ba3f9c56d022d0e06313891907011fb60328df0821708fc08547db87861cf418a8713074a38743b18e390fb604cc4d38b888fbf18ec5a447db8356169a3e1c62906251efe259854b1d01143604b80bd1c3d13ae3888760869b04cc2a3859d0a1a0d34217407b899613ac03d47bd86a60c5c11f8f1d13e51eee1a9812b0632350c4f947b78a3a14c43b88a1313c61f7451447b18ce219fc004407b8df61bbc266807b07dd1e9e3b88a588f47159c6c047798376208a23bc7030c42108c23b45c395ba221c5e045938ef22552290c6351b39015e3168705046a108c2908285188a18242c986d10b8a170c7268339059a047c02b40dd81ba3c623d0c71318b51de64d98775135a05642bb89a88e9f171c529474d80e2150c1a9871902662e9457c8ac502c91d06267850b171a168c595473f8c7e3b72245c0310916107a395cb7b0a5a2c1450d46fd80c20c143958826894b1344096851080af015c55587a3094a1dfc02884448cd3131c26283e71ace19a2092c339066a066c09246e18c7a2c5a354c5290e411a9e39c8df90ec11a3639c86a68cf3018438289608c970e3475a45b78b6e24e2305c9ab123623644d889af0bdb14a469e45eb930e0e9447c45df8d1a19e465645d78e52209a2e9c69d1c1116de33d8ef48b13167468345338e0e18a453e8c168a3f18ec6cc44ef8c521c82274c6251e1d12be5a182a10ec606ac1b9448f817a026425b8ddc88fb1f841148d5e88ef04741148aa71ab639e427f4457875e2baa226caed065107860fd81e0889712dc35f43dd8e26147a1d5c73b17150abe1828209070a0c8a112c7130692312c63041e3979229620f0c059181107763998c9e82fb03bc07381399352160c47c410786ca0b6414a40d3806605f427781dd01a626bc1118225055e11344da891b03c60aac0f08a59020d034e226817d0066034c07d810110de172c10b81df075a29644da85d51682041e2b6857f027232b2069c17d032623644da80db02fa0dec4aa81ed03ba246c1958a4510ee1f8453384ef00c200cc083800f04420ab415582af01a615b42bf8575195a13b44d685c9062618642f940d381a6255445389b307561dd439e89bd135a06dc4b783af1686327425c8c4313610c4e29d872083bb25541898215135e078c10981dd02fa0dec03080db03da0f741958a4510ee115c08088d90ede14ec22589b488af16b44aa8061075a0ea4595844b0a4626ac26487111c6d112e23b872087bb0c4c109817d006626b400783dd020215d41d643dd8326041a1edc53d0fd90c4e06d817d06f625540f6832b148a21dc019886f01f62364277806106260f6c11383dd134614f43908621136213b463d43dd881619f45c18c9e87b70c4c4aa80db02fa0dec0f6832b148a21dc07d88d900c2086c15789af0aea26b43b7853b136a1c8430d89b10d3a360a189c95501b605f41bd81ed0656291443b80fd01f6236403089b3075a1dd410d82ad135a26bc1898c8a82fb13bc226817d07b600cc1128223123626bc22b81e192aa26cc0f08dc7011233fa0f0c9b512aa018406d81ed06561f845228a6714d221dc31487210eea26b41ee89ab03c21c4c387896f13620c0c6618235058313dc19c41e183c215cc27482c087bb078426487110ae60b021edc95502fa26bc01980db03da112c22689b507ba24e4113800f03ba078c08385831cc20cac3f38a5f07b511de30c861b04de26c21eec44d136a112c46c895502fa26bc03080db03da0be41ee832b148a21dc18989ad0eea26cc22bca5915ad0c4e12c89ab0a521c8430d8d0b062511367668575166d112e4aa817d135e00cc06d81ed01f6040443788f903ba084c0f1893907320cac3f38a5f07b626d459585751d990f6e3a983db136210e631b826e87b73154331866b136629643a8426f8e1e39a20bec9550066036c0f6843902fa086c10a893910de03ec07e88d911f20e641958a4510ee01841ed89ad0aea26cc6458259135614a439083130816115c2598d2f0ace09bc58043db8eea36644d9417d8872366421c891b089611344aa806101b607b44d983db06561f845348457005210840be85bb0dd2171c4d884310c46180c3ba876b0d2626b45cb89b482fb10e44aa803301b607b445382a51692198c340867114ea0884656898703be05f222bc54b18d91136205843912aa00cc06d81ed114e03ec2a78abb10de0a945a481df0cc619f433889b3195a) (q (ReplayFast.packedGroup 6 0xcac4be8301132a24241bd8713078624ec7048e390cb6328a036ca0500c226b45e48a1f003223940f18a7d0e4228b4388806d15e630ac203897d132a24242ff85d280db01844d68bc9143e29f43908b7b0a3a14c428b8019117e27c43f087e714ce29a45458a1900da286c4be8a6d10961c5c395406d94be1e444728061014e12dc0368a8d0c2e16f462a8abd1d7e198c1f984550842180c3498d0d0c8e1af434a82e310c2126c1414a8d97ce1c5c22d4a8b80c226b45e48a1f0e2229f43908b7b0a3a14c428b801911ca1fe433e8d13150e1a64545897d0266286c03184b700da092c243845c95170c0c64e823507b2323a543c7610ebe1aec75881b113a20b4c4f183cc94fb094c3118c1f0b8e23342244a7587323ad2536c7e714be1e443f08a67157a10043c347f9801618ec632472b86061c445bd851700c20ebc19a88af0456044439587f90dde1d74309418f8dee38420c1c7bb06a6060c18b8015031e29bc1788a639a96294e09780a483070d4c3dd8daf13e628cc04b8182949f25f47a28c9c94830e1c194481788461c24634881717d528e61148a691a1128de26d87208f0f08d41818061067232740cd8bad12ee0b0c05687868ffb003c146808902fd000e00187fc80f7000c03d44af800612ba519c0031a69089600182248f0b000c3c242a180060a82517c00315f528a60018f268a73000c29c4173800605ca3d5c0030f55289e0018db89443000c58c48bd800622f250dc0031cfd185600186149133000c44c488f8006223a509c0031a5128260018d3e93fb000c5c343eb80060faa1f8c00307e111be001846e93f3000c5784471800611c21f7c00307dd11960018464938b000c4e240c1800603024f1c00318c127460018b429397000c59347eb80061faa4e1c003173926f60018a8e9363000c55d40a5800602924ccc52517b1118e1cc8462932f039c6a2498f80c221b24bfc00312fd26063bb8883000621bc00c888512ff11c43bd8e9a92e7190425b8a3892db18dc3178967848e1832414c0e70fb70e7452e46b581ea0e7435a83290fd22934539888b183a1d2235ac6cd0da620a204ec09d0d6917fe2ff87da869b17fc1a641e98bfe07a2247c5ff091d148629086b48ba7174c35a430d861a1ad2164c2c90d691d3e3a786b48c1717fc305431f863e1ad221cc4390d690afe15f86b484df09bc35a41d383a61ad2300c6010d6904ee09d86b484d309a435a494b9b6e1ad24a0ce150d6924ae70086b4924717fc784491995261ad2227c5ff089d245e58786b4921b17fc5c447598eb21ad2474c5ff1a05233660086b4919317fc73348c58bfe35a2461cec50d6923066c186b48cbf197c35a48bd9d6e1ad2453cec90d6921ae43586b49027204c35a48a19d1e1ad2224c4490d69185630a86b488db11b435a489d96461ad244ccb550d69127624e86b48f6717fc3d947f98ff21ad240cc8190d69225e5b486b49127375c35a488f96da1ad2444cc590d6921e66d586b490cb368435a485d9b3e1ad2422c8450d69212e58586b4907331ec35a48339b2e1ad2418cc5d0d691c5e68a86b4850f0a1c35a47158bfe2a32387cc910d691aae61d86b4848b091435a424184821ad2124c2490d6910ae21586b48d3f1a7c35a46a38d461ad234bc6970d691a9635286b48b9f173c35a4247848e1ad234ec70f0d69190e38a86b48c6f18dc35a46338c661ad231cc6390d6918d62ff86428c5f1c5c35a46178c6a1ad2128c5ff04a1093e2ff824e8c27185c35a46118c221ad2307c60f0d69183630986b48b9b183435a45c78d3a1ad223ac5cd0d6910c62e386b4885f17fc21843ab8bfe1aaa022c5ff085d003651b86b4801718bc35a400390ca11d43998003001600341d5885d008a22244608575110a21bc3b888410d322e5c45e851d097e2274410c303071e2cf223ac00d0006002c44785690af211d21d5c00d0006002c1d5888e8b1303bc1048af2879f19c435c43ab800615f44648777001a002c2bb888502b22272089c53508ee363204ec70f0d3a0eaa04dc1fb0c46369204acb09015a0972024c0591515011645080450e2620c2022c00d0006002c0228015008f1dec437404590ca20e41ad88a1013a026c023804500921bb439883cf06a10126006800b000621e444288a110ca208443780191126210441c835b012a012444e83051096044c36f86dd0dee27cc46188990c52080c5d485170a3a2fa445e4113913a0034005800310f222144508865104221bc00c8893108220e41ad80950092011c2bc811313e622642b484751bbe162435a88bd0c4615f4668885c822715e437881130d3219cc68386610ea220cc15485b1163521e60068003001621e4447c01511131dec45348798aea21964538777119120e6450809b012a027454e8045008e3a64418c8cd1043003400580030ee221ba40ec39d19691ad635a89b08f6f14c4416478f8cd61e3c4468a8285b71cf43b087630f6e0b6c1b8836f063a2ac23dbc00f06362ac41b946b593fa259c41c890d071e208450488310f6e252c5728a1b12ce1dc4514881d0afa1ad4486886381ea0d3a3dbc8210f6d20765728a1b0e6e207446285310a3a278c5098b3f0b3a315c5a147b795ca286c4b3838d14121dc451488310e6e1edc41c890d10ca26045e7886290cb2b9450d8d1f0ad215e4520486392ce) (ReplayFast.packedGroup 6 0x1c4517880d042a087421789f9099203ec27842978b960fc2149c69d0b8e1d8200ace8b002a258a125c42b0949078e33e8844836f171c3af41298c6e1842054c73308ea1a5c3304015802a26b2036c74d008a2e92031c305070e0c8a00ac063143a02a403689290df200540948771143e1cc442587511d36160c1d483650c0104a649480150df206dc0948995060a1dc450f87310d3a171c425883314fa15b47028a87119a1fac74d857f0992185c50c86bd057e080c25d80bf175228fc061851713920cf41a081668253206474d40158ee204a40db86f9143e1cc42c18c870ada3a6c48489950d320c1400a87131c0a286c17d86bd096e277c0228ba511ca272466580e718f1005650f86f91d361a640948c87132a160c4848731036e188c030897d149e3d143f78a67139a291443a8a1916ce309c39085c903da239428b8661180629e446b828f008a28c400a8711094904a631186f9128e0e3417481fb0ee2287c39885830ea23a6c1d48699018a25f463982350fad03163898e088153018c50e80a91d1a078c37c8185018a0ea458f87311c6a3a6a062c1850e6e092c74d8b2b0ea6031450c861b03c6251c10485bd0e6e0e3437c86730d321d4409480450526296c1b2897d0cc232cc7748da50dc617441f98517146212945bf8014852713ac3b08a310e2636944be41298d3219042a780710d762a1c4fe86e30dca04a4330840d052627e2125c1e3128e018447280e70ee2287c0628a190412186c32587e7148a297c43b8c5507b61c8433189df13aa19043888e9b0d322a1a062ca1f0cfa18f42bf8e9b17221a646fe80c483c71be461e858312120be43428061132a2c7c398856d1d3615fc58d86990d7618f43208a1913be011425d8099012e092c0f188e5184e291c1ed424b9c0a169c38983cd0bcd078e2758ba5147d06de1c78e8c81532874054806283071cc403a40a980da3a6c3998b1f00eb1a74345406d8ce63a6a031ca1d135a078c0318929030601d403680a9145a198c50280611792287c342867d128e28642578209132a12c44fb861b13be212c41989d113fa230a054c663140a2f2450f801911ca174c19287e714be1a144a3867d0d062d1c50c8ec3041231542e3406d943a018c494818300ea26b41c7838d121201b44a34075940a26b45e48a1f003223940f180750ea21b5c37b868b1432186c5d58a0f01520e3c1be838d1212265415d894680eb281403089ad1792287c0f1837b06d21a2c03a86f71432186c0548a2d0e4222046088a99041230ac58689468153281403089ad1792287c3458a190b7a186c00c88e50ba60c943f08a4514d221dc5ed872113be145c0388641150e1a4c34c860308421d0456a84590812092a03ac1e3140a01844d68bc9143e0dec1b4868b003223940548517145a2dec2e98641064a2a1c3f0869314d201d450c861b0b7a180c2108741190633742c34075943e19045438699140a26b400c88e500e201d4601873f0bfa172c1f88487191a15641254075943e2a1c3508699140a26b400c88e5043a086c10a80150cb60a5c646812d07521d742ac81b700ea0592054c061135a2f2450f868b003223941a78bdb0e42277c30c861b00e22a1c50c869909b6283c2a485d3064a1fa453984e501520fcc10e821508ba00542558c8d0ab200422e9c303060a25f44ca83c3134d136e25f8eff186e20bc1808303153225f4195835313e607b45324369940a1c443898a0f145a25f425f8c9885770e8c04485710b0a17e41b482ba8307018c4948a05135a2f2450f801911ca28740f180db01ea24242e984db074e1d4436d86df0dae15c42c2818304950da610c801483071a6468383690ec219840d8818305b20f3226dca0501ea242403089ad1792287c00c88e503c6251c26d86d70dee2864104868b0c3617fc3f38a4514be21dc51b8abc8bff08241c68b6701da26542ff897c8d17171c31b8a8689b7251c50280f512122f2450f81e309b6286432dc5850ae2092c2e48751074a18f458a8cdd0d76085433082f50529136e50280f51212078c3a883a5132a01845e48a1f0b0a15c41258209055e1f9c5228a5f10ee337432d8721145a2dec26d8abd10c9196e30c861b0d3a2a1a2e9ca0501ea24240318929143a078c33e8a190ba626541d2874b0ce63b9a036c06d1439174e2578685128d12be3318a0500c22f2450f8209055e27dc3f087e713be08a452f8c550c721a7434185c7109620cc3af89fd0b1e223c16e86110ce6092c76184210e2e28b46af406d8cf61a3c6444063943a281403180db01ea24240368995140a078c25786730d063222257c3a5135a2f2450f801911ca1d4436d86df0dae15c42c2824b06d312bc34c81cb0ec2381433085f906d20a4c03f801480db281407a890904a626b45e48a1f03c60c141be806d1432307c1018e4317521f9c5168b7b09b6297c3888da7157a198c30b849b8b8e2a1a036cbc9143e39944a38dc5148a21dc33e87f91cca1bdc12985710b0a092c2e48da90bea00dc11081df19ba1982031ca05135a2f2450f801911ca28740f1806d03da080c0fd8a19128e1bdc760868b1cca26546f78c2b0fc21fa45338a731dfe283c388849b0bea17f421883f3090e1394125851700c604cc527449b9856291443b87f880db28144d68bc9143e2874036888115322bcc1938c2b080e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c4a4894f190e26722d9c01913690f3e34b83ce836f1a740db42a598de1d42143c6f71b5217d41f981ed0dfe13920eec7a70c621bdc399873514b218341528287134618cc48d862d03ba26a429887010e6e261c30a872111022a640f685b312a918ce31887330e6a296430686e90c66121c6d442a58f4e07744d48a590e6e261c39987350c1a18540f686e90dee25542d98a4510ee2f6c15289a28b67018c2d988f880a301443c3405780a2015a334c0510cd11e3e0288a3c89530144254423180a208c21f3c05107cd0eee02883ba88c30144230478b80a2206a3a6c0510f15024e0288092841f0144107474b80a22fda370c05118311a2e0288b628d1303bc57a89ee8c4b0c8c19583050c4918c639a87330baa32e2312c99101ea23da30ac7350e661ba437b87a7195a1a2424385fa83bb29643b881dc8c1b1dc465645c180262e622dcc0e917aa27ba197c6d1065e181a2dac6d1065e0a122d8c4b508a9158e35785b08ac315842b145b38b0a164a028c05113f61ddc4d245b18a9a179a2d7c42b0a8a114a2d6c711095a341a2d4c4b30d81169e2568caa8b43116c22c847f00110146028895a8b3f12b43af43838e1a0e0a1e9c70917bd023e04783d28a4f07ec3c744778a4e11da2cec7091045012631280488a9f00fc3e6414d88ce053215dc54f0575166e38485c089571c244cc426b8c3a09aa125c54904950ef625583bc81db0e3407645138c7a144a2ccc2571ce1154e2d685528aab16b42aa44bb8b5a12ea2bec5ad0b5115ee2d685a6802b16e400a41d183a200520e4c1c9002915ae2b580148ad315a400a45678ace005229fc53f0029151e2a380148a8b151400a45518aa200522bcc5b5002912e625c8014896b12d400a44b3896600522bbc5b3002915d62d880148ae7167c00a454d8b4200522a5c59b002913e62cc8014895b167400a4497895a005224ac5730029124e2bd801488db15e400a445f8aee00520e6c1cd00290e262be8014868316bc00a42e18a9a005212bc575002902762a5801480a301444eb808f134a1efc00a877113fe204c04e86730d06095a12cc697171d095e009801100121fea06bc64308561832028c7bf002a01444908433011e18dc40689ff0b8e292c4d280d7085a1aac30886e9048a20cc05240d78c2a096406b88de84ab018439040518866023c24a849300c218b434588df0682095c2228721087e014443a888107e6299c1148a9908be27a41fc88b513ea095400a883905c109560478839011e27ec3eb89ff04aa0e244c6873d08d909562ce8547011e018412a8497138a04440998c2912e9125e375846c88bf01843908875045226ec22f88b1092e125426a87bf002a1b842ba84f913f61b4c263874b040607c4318474b8f462ea212bc08f0a6e1494298801504ae27a2370c08f04af20344ff89ed0c86167412b434180c2124c24a868b11be10cc0478811102a299c43f882d0a2e14dc2928531002a27b44f4864309921b844ba880d13fe16744e28111115e0ebc1a046e1899204cc4e2859d111d1a2e316853d00b2111475987208c6329dc2024499821e3354385408f8e9a27fc34586d10b7a023c00a849913ae018429b86210e42220454c877513f61cc44fa86f70dc23cbc318893f06f62a0c4904499811e0054170868b0b7a27d424c89e90c76023c00a852d0da216ec3188c031b3224840f6837b0e2f188c5d44499811e005434585bd13ea16ec3ef867d05c31dd44fd408f8d1616f44fa808f0c7612644f487170a9e0aec17044998d1616f44fa808f0e96237c3fc82e081af00644f4408f8d161d344ff87dd0b8a1b3c36889bb011e22c424b8499092a124c030804513ae188441189ed0e22035c4f48bdb0a6221d4440887f175229a454c88150c120c946498f1b088a00843bf82550f36016a411c68f15022662370c68b0b7a27d42dd86e105c11f763ee8901071e26923eec57d13f61e8e1c889a48e9b1a2c2de89f50fae18c4170c2e1124118c634585bd13ea1b442dd87a3162a18f444081ed0c623662345c0610e9a27d430d868b14d221d44d287770ef61dc439089fb002a27fc52c87dd117e006428e88df13da208c4de47dd93fe230c4eb85750fba27a428e89ec919b0e6453f48c397b622fe2ba89e88e9b0b8449080610f4621d4534868b0c421d344eb47d78ed627ea3a6c63d0fae1fe43a688de8f471f5c3d188df00c21fe44eb8bdb133227a44f6825913fe1dac2ba89fa8ff318f42a880710966116c21787f9111f27fc406c77113491fe62598b53137a1f723d1c7a30faf00543dfc77b13491e8e030872b13ae050431e874d8e9a1c5e2b987168e9b27a43a5c01913491cae29e8bd88e2f1bec20587bf0a962e1421784c90aee1e8a170c2e113490d3631d85cb16910b8631187770ef61dc44fd801513fe1cc437b857d0aea24044f4801919a2237c4f6834d05c11a3e29285c08d17125424c86028cb7288c4cd8e43125d17fe0bc8e2e8bf3160c48845818b0237022ebc2030ba70c145d44029895621aa013c63b08161f7c22c80291c1a009c2e5c40b0a9e26c22c3c6d71aed02fe17b82f1014902e605c80bf056e2f1c13c44db86a612be0958b3088d719045774409978e0ada1b4c31908d50d0628585e7008a171a19ec30b0bad04ee1a9813b117a01c421642bf862a0f7215dc40b0df6) (ReplayFast.packedGroup 6 0x1ddc5158a5900a624c4056811b144a1bdc33e863d0ea211b412b8e6f0ad20dec50680f5054e1724143411b815a014c498877714561dec12b8a0d003223b409689e70aa2046a096c77b0eee28ac0568257141a018431383f90e4221dc52a812c82df08241c68db2825b39bc07a84e4823728342ea84b30c8201c4589845d129e0fcc104811b002a11b42b48b01083e27f401a81af02c1046e0e48289039a27f405289110d7e03d434f861b0f1902b602989310eee28ac3bd811b144a02b4104894f05f21a142d489e70a620b3208dc71f0a2e014c498877714561dec37b863d08da095c7378569141a334415380190a62285c7728c4911da279c10a84b300e22c0442089fd04da04b40e48166815b1c7c28b805312621ddc515877b00c2095c50680190a62147447689e7142e12cc32080711626117422d894f07e61084215838d157a16f44218ee90f2e29a44c2899d0c0e0d4c18a880c80a71ddc515877b059a0aac0298a250ef61ddc51582e505f6145c15c8c4f0a3a279c2598c4f13ce16f43bb8a2b0b661dec03089d3119611b47378569071e03d420382a70fc21fa43f3864514d21f143c88a5f18aa2af475f83f308f602b433782e904b60984119822f0096115421086030d2a218442f879d0f021e2c02e816f037a0622056c9d31196216442b8971100a35ba029c77b0eee28ac17282fb0572014c4c28a590dee11b412b8e6f0ad2283466880f5054e14c42038a170b92279c3f487190c76300c5398b85006e0fcc056811b09c50bee0f68203144a11b412b8569141a0a9c29885c91806279a172c77b0eee28ac15c8a5900c21c84172820303f628944a78ac904ae39bc1bd886314190b963bd877714560ae4030872111022a6417d42ab8ef61ddc51582ab144a0b94522820305f7095c50684071cdd0b961558a2504060ae403087d510ee0b9439042b98c4618a41558a2480a7014c522887700c20ae439040538eee28ac3bd80531222392416642b9865a1ddc515877b0faa0f641558a2504060bec15c838f0bf228321ecc7d50fde08d41628c9d133a0f6412d820303f62894760894e85f726146c287e10fce299c3c882fb046a188c64e83d904b50bee4c28d851c9e28ac3f387910ef60aac512862915360b9615c82cd84ae283215cc5170a6214744f38a170966185c321842b0e8221942d7845b054e012c2448a7b04c10aae005826904ae15a43ac82a709660962056c31706322102041c66312be28344bc82ab1416296404184990c8e02b2041c95f1d560dec3a8895f000626a41bd838d071e250c48282fb0b0a15c404188ab05710aae4af8a0d0e860aac33289910e7a3a94056c61f12be080c4bc82350606283446488b70932043c4e686930fc21f9c1d782cd09d6299c3c8869514060ce45d6897710ce0484056874c85570d6c055c9a900532644055802883cf2264095891680531dec0f3895f06fa0c140148771141900a64af869d0b8e1cc4172875f124a12b427c8a0308921a2c5038e570052080c21a89da81571dec3bb8771141628343eb80ab05561dc4506877714161cc43bd888f0ebe13e42a6868b13fa1af2055c0ab0ee228343bb8a0b0e621dec343488f81561dc4506877714161cc43bd888f0d0f1b5c34383890751223e50687310aea1d7a43cc2091b491216310848481571ddc505877b0ee2283405587d78d32206a242c4ab0846354a055c77714161a14155877b05f216a44ed86210ee228344c8895f06fa0c1417c86850d7a16a44ed895f090a15d450180ab086b14945d442ab8ee228343bb8a0b0e621dec4c889250b32061421a867d0dee121440d87511406172434c83a90cc20aa41558e3f180615d44ed87d709562ffc4bc443593221dec3b88777141624943118a0d0e62257c1be830500c2281c1018e4306d616f45d487970fc2198c5338a69058a25e438988791286223c4ed8635086a3464543488f8966206c34c8d070a9a1cd243cc95f1322390c3f3879107e6145c1748283009610ec24289db085e20ce2598454905b04bc0af48238be611fc35c44858e2215a425684848f7f13e40db42e58c6e1cc442581b7106613e43df89fd05c912162368484903715a423680ce90270b4c1678f0b0d19204644088770fb22b746988260901b08ac5dc4803823e13f2014c5c70c2e00a4543873b0e72033a3fdc6a101491fe61e5854d0ec51f76256850a8e6b1fac35e468b8d063b5a343c751137219cc39a42eb8966116a172c49709720294067869b0ce61aea0fec4b9002907be11a8059009213a40f781fd05ca0bac37044859a0e033a1efc6870cea033a055c2f90d7619044ed88c1008a1af4251861903da26fc2f383af090a280c29284230fae25e42558875110221fc5338803102a10fc222802512be0c0c3bb88af1416048439882a50d160dec05680ab07bd1f5e2f3871313c61d7c6838c950e76033a242c5e70d7a1c44761875f1a0e033c3758c95090a145415b81ad05b202922d4c6410b511f3638884ad0ec51efe2a6875d0f4f27f435f47a38ad211b430647878ee226a239ac569019d1bfe2b2857c8c631bec6248e508c2b1dac727447988f219ba2d9c5b3141a18c430a85f88c6718a45d446318a76095a30ac0610b66283430a8a4510ee20b439089e70c32188c3148a25081619f443c461581ce16cc50686f908c6)) (q (ReplayFast.packedGroup 6 0x153a0e9c54f0ea626ac1a9822503a627cc04b806b054600bc1998df70b4d00be2a789f303ce00bc2a789f3012e27f4035835315b100be035809706a627f413f802f05e31dec4d542a38a9e27cc04b813a83a70894216854f0e260d4c3788319062e21a40e98df7128a0a8c4b341d386320c5c4348961044a10b42a7871313560d4c4f181d30546251417d82f10b161582151c1e7142208944ee861d12c21bcc36f8301135608242628ba9189e036c28b84f1140508962a78353054627cc1128973085e091a151c0710a9e26ac378831f085e1da422c41e7854626ac2a7871300e2079c2178a210ed31dec2a842a38a9e1c4c1a982a3001e0c5c11f8215041e1102151c42d1282153c3a989ab0546169e434802912c10d0e38d87ba85470a8c2a789f312c210b44a089ab09c6241c31e83428b170d4c53143438dbe1bc41a987ed173e0b441a18d4a85470874032835305fa0a8a2b0c4e3120d153e4d58771142d152e03580a489c70114271877b09f7151c2d344e382de0634271838f02de131407a84fb1405138e381835306021b44182899307ba08ac3d0860514d221d45ed84e31405083e032806b041e21a227dc77b0eee095c50a44e38eee1c8450a853704ad13161928a450ef61ddc43b8a1517b6095c501440384521c0c51c8d5b09fa0b2c2a786d303b22ea21a2c2cb0a9d00a618c802913e6014a14cc31906a62ee42688243023500a60c68703005109ce298834f17b500a6029806b02560d4c257877b03a2057c0b380db01f603e428b8029189a162a0b7c353134605bc18c812b04e624f44ac87710ef61ddc02989e50e2627cc342873105f212e41a586bd0eba2762139c16f02560c644d1818d06a60a644f0877113ce1c4c1a589590f0609ca14cc9a30baa0c64129877113ce27cc55987770ef60bf44f284b90cfa1b02138c2f11ae1083e18b89f282df268c138816f103e152c0f4c3170f7a0bf44f9416f84e2268c4ac82530f8a2acc31e854b134605bc49e82f903d20dec1c7839111fe27943428a6e83d3268c1a9806502de24f417c827504861c0c0c682990e42220454c84e313ba08ac2de887514d21814349887715ba08a4129840313b6040c402810313ba1a4c49e8713002e16f44db88ad022204bc1a18345014a020401c83f31b6617845ae81f90cc60adc0f487690b1e13ec2638561098a083c2bd825713c915864db88ad0aae158437c820f13c91da6389876915c61ce45e344038486100c08883451b462d6a201c9a306a6100a271c9a306a601b409989db0807352c59888ff13d6262a14cc06506a6145c14c89dd124601b4256852d13b50a6628b851d0a46276c0818ca109c605a20b7c713002e268c456818d0e060d4c1398301060e0c14184878313e6262c051834b0e7a2774088829913b605bc28b852303a231f20b7c209071a12c4390866d110221dc2018a9915ba05ba14cc51d0e4221d41148ce70b1e2762139c209071a1d4c5d487770ef6279452c89d904ae12b45484271934625643e2863d031a01140f6827104c609cc3eb881f043200cc49e838d0532279c40683010dbe1bcc5d4851717d23aec54847d783da268c0c68317042624f41c687d70a9620361a989a30e2627cc1a487830ef62ea40e88d648faf0c5c4d183530ee21dec3bb805313ca1c4c4f98af903a212e40ab83890ec91f164ac89a3031a1c0c1a98841101a036c52b87d70f8a27f417c812f039224f40b3838d0a2e1c843b8888113ce2a64588830106491f1613f8b290f891f5e1a989a30fae210603582fd04fe2ca440f877b005f0bf40e884b9005d20364d1835314ae203409781c902be1f5e03287d6901b268c1a989fd014a090c6fd87d7903e0c5c4f9854b8ee2279a17dc0651be906361a986190c42186c4d189e102161f5c17d881f043a1fb417e89fd025e06340af877b03910636081818d006a1dc42fe877b13ce1ec42a589e31bb10bee310861b13c20d4c30c87d7163a268c002831902561dc44f38b1113e627f440680f90ef6074417d480d82be1dec0e8480582ca1dec17047d780d60194085881f063227cc4f382998ee2268a085c353062e08fc10a887b02160b3c4fe82f9025e382c1a386d70782312414c402f805e24723e2c033103d1e761828a408f27059c3b785468f1b18f44b2418d8dae1b8c0c6471f80e215440b3418d831a2ba2345c5590af51a1e50581031105191e45188f68c6714fc26487110fb917e60e881c90149173e26683ee8b671dc43c943a9853a0ea2271c1d1014912d625684b513c61f3225ac1d1096a0052248c061050e18642c5424183f618b45d4416b871e05aa06bc5cf0482035a224c4b30d7110d62c988f8883333a43a843d9935e2d0437b884487030824335838085f712e403580c70d8212440464201892e1062075c20101d62bca172c20519790b360308c28854f0a9c4da42b98ef60e22155c52d0c650a9e029896a84db039c1ce80610a6a09961a789ee84c3108c2de83f910ea21dc43f822914d22b7440a8f0518d2303430180af033a0b2c5ae8264848b1904259845c84671ffc099828915c106f61228b20826b19b43338134835f14c431383f9176d03ce52a8add09ba139426084c301e6136409ac1f70f1d04b652a8add176d046e09580f91a8604d40524025804a008c19540ad81fe03e442040538ef6) (ReplayFast.packedGroup 6 0x5a409581d1014621b418b80ad93e625ac3b6825712d1028e1a9877b05c232840b481d1014a090c0e68165025600a44b2800d09e6001c05181ed0f0a08642c38d1d126604f41df8257092a159c4a9896900121ca433587491116211c62a86a50939028e1a9877b05c232840b481d1014a090c4fe827480731bcc37289ca805f1e2c3cf40298052087403280050baa1dec1a9878d005e00e409781c902be00d404285fd0796158a014c771005101f6038855105d500a63bd835312d601f411f886d063204ac58889f300d607440148185097227f458e80a3011a031a051c5d50f1a27f40ea407d86a625ac38985d506d221b43c68353062e08546e489f2805f0d4c017403986a627f4017c10b0fda21b2015c35d0d9a0d82006c02b005e003438c813306a6151c01c8dcf1772090c123805b15c2029438f81b1008a32aa02dc06b03a2059a01cc00d0a8e00bc38c813306a6375431581d1067e2b82017c00d0e3204cc1a980a30de600ac2a38dcf0a1e37542b981d1198900ae3bd800d06a61c640998af912aa00ac03e886f01fe00cc08188f9135202dc4d1802f0a8e00e40c6805b0eea028c1a389b30de21bb411580ad162a26ba056c06117ca16f44128a690c0a1a4c3b784eb1369016e006802b06a61c640998af900fa21bc07f802f0a8e01943ba89b3015a003401785470056036c1a9871902662be403e886f020626a44aa8061016e06344d183f915b500be00683530e3204cc57c807d10de02dc4d189550056040c4d480ff11f200cc03280db133e2294017814104a6059c0d980bb0c5603040d1822b0486091c13f80a5008a1864053828903a22fa4598852b097a261c26f882f0eea1f1c4d98189015a05b402d40bb82660d4c05188a70de601145f440b786a601943ff802b0a9200cc38c8133016e028c379850f034a05ca05bc353018211aa03ec00d0056036c4aa8061133e2294017871902660d4c18c8bf309a2065c07c80fb0456091c47c89a9016e01c43ff8549046606cc57080c1094a1d6c59880a703a2030c21089870a5a02ec4d7861b0b7a181c42a885115321f1c52a879d1de6082410681f900f902ee31f827f08ba17c415840b7801a255401580fb135203e447c835317e6091c121822b0e32065c26880c9133e2294099814104a6268c0228be90a2a145c2a3815d036202940c680a70eea26cc02d80ad935e077437b835316821dbc58e875114b626d202dc06107f22f942de8825105629a43d68a5f0c0a2af42f08e1b16ba08240fc805f0f121dfc42c880f0f3611e402d842880570d4c38c813315f200ac437831917e6065c05d8243048e152402280ac805704cc1a9806502ca151c0158099013e33141e48af6805704cc01580398c6e2272015c3530266352c47c8039062a1bcc03281650a8626a44aa80f50a92151c0af802f0e3201140c685150eea06944e189b3014a0a2405b85a301b200ac1a340d985121bb436f8353067e2a8c52d8751137219cc656403982660d4c03281650a8626a44aa80f50a92057c01787191772028c570824701820a2405b818d166200ae015863d0fd900ae4c383051352268c4d785bd07f211340f68209007224e40158416815b0d4c05d85470266134408d80d9026e06a42b286ff16620602017c02f0e3204cc1a98955015a261c4d38b31077e0f044da80a500d60a243c940ad805e0d4c38c813315f20d6c1c28de712720a646dd886e805f0d4c38c813315f200bc1ad837d1ba2213414c8dbb10d900be1a9871902662be40178953109a313414c8dbb156900be1a98133166200bc1c780858ee225aa017c71906a604cc4d383c1077e02940358b310512057c59983530e3204cc57c8771015900a64798b391a8500364d5800d00520e344b040298a9e0d4c4d5800d005e264c598812f0052136c434831513e61cf41e1837b128a32bc58380810432373415e85ff091a3362017c37d12c100a6006854f13560d4c18b823f07ba0a8c4c9837f128900362a7871313560d4c0f38a1100520fcc006800f062e08fc10783dd132600bc2de861b088207b43cb8960805f003418b823f0a9e0d4c3898e0b02750036014854f0e260d4c0068369041e1e1413d82750e260bf422086b313c61bb43b0400d801a00a41f981e7142226ac12385bd005e0c544b089930412186c3cb402f805202141f580310a9e083c123800d053a27cc0e9802f04ce25842a789ab09c60bc448381cd03d312e406341d38a9e27cc04b8029010a1e141a98172810b00a40f3854f06a6001418c812b095e08944f98b1100d60214233818103a607a40b9841c83d303ec55c41d383ce0014006829d044d003601481e70a9e1c4c1a98945001a0c64257836913e601ac17b8085091211fc01582630d810216002841b18a2107a015c46909120214204400d80521e144a2854f041e0d4c17c800d08d6084a014c54f0e260d4c0e986370c820c7c4a281e90052098c10c836910d100a62a781e912c2153c3a989ab06a600a4271820f10d2241c138871b010e00ac2c542138a9e07a417c875313560d4c3bb8a1512c21cc4342802909c6083c434890704e21eac1d38d3683d3084c0f4431f83a619040f38a110c6e26ac3bd8777142a27742a789ab063e25842718c4f0b310c7e10489608547153c1a9871306d2083c4f98e0b15460ccc43442258686))) (q (q (ReplayFast.packedGroup 6 0x10264d582e58b5a07ce24a8567195905261728a61008210944058d270efe0ce40f9814904b9100e2de89ae828b13a466f8d3a82871f640a281430042341416186e087b30f6424c83dd8eee26ba1ecc3910e8e0f044218cd3135d0f0653483b58e1626ba1aec3b506b90efe61e80d8877303dc5f143b591b21dec1c1c07911da1dc446c437f89ca29543b3437d959a13920aec63d198101e644887530e620df4236825700f2238433985ad1722083c47188c5096615d446e8d070a361b8c36b8cc10c420574473437d8c320e24467825711c201e42d688e319a2234a1b4c45d0a8a10ba03cc56900f10d8633f882286bb23ac3bb88d880f311b403c435b895a179a1a3c4ad036d0d0e30b8888867f19cc341860c86770b8c17483378d820cce34080d880570ee453387f715d60b1c015431f8ace32d2187c703180d0a26259828885e300a44a842eb8ad60a6216cc6f710723b7c48c4217842e036216ac013001200441f642c98732384a158c01911cd0ab6471801914050a8e0ee8ac88437086c06c429f8996177c53c4299853211b4592429999de0e2448142638aa2027413142898bf2005213fc6d90db619ec33082d905220f3213dc53b0a6a257c138c25704df33244aa42678e12108c1148a691a823c12131c95f0032234a130c569196908963f5889a83ef321c06c418985a61d8206aca6b01b101f631d86f703ba15446cc84b304ae1b0435c83890ad211b416a8cad0bf2312434c82590b92005415680d505fe029403e8573085d035631d8097091e16ac14f85070a1214140b086f501aa32120a7c4b30bd231541f986170b5d02ce6138b4a80ab21fc40a88810f2a015422280b3029d02be2928703015e082c0c440af8a4a1c0c0c480af14d221d425540af8846149431381f7015e205443f84aa83ef303421186270e0616f430182cb03ee14943bd8721084614942de87030c4e21d443b887f045229a456e88151e3e180c2f0843f1dc619b41f38225095108ce2de887514d23c7c3b88260844f14fc54b422589fa067434740f38cda199c52a862707f233dc07942138e261c444bd420f8d3a126a100c0610f6d079e259820081e30dec10782131346095c29b81e70746255407881ed04363694316891a81e3261c1828c9f0b92160c47c89a304ae14dc38386fb0bea18643908875110221fc533822914d22a6440a8a71184e038411284f3133e22942ea83d90c7a246c11a80f10f5e0492112c9a30a6e267c45285d513560f6431e80571235084e20586fb0c762e1464f420f8baa2d020f3c9a306f61be412b8537193e17240f385fb1b5207b430c821283cf327c2bf89a304ae14dc0f385ef041e07b44d1837b0c42084e6d28954841f096434b81e99d5e12ea0f3cc9f0b92268c12b837b01b2255429b830304822c5448d41d58ada33aa0e9c5831351063e399818e839308242f440b783f202da0dac591070505fe39b86f3099e13445d1817e835715940d5857a83532b2c32086ba834b1b3c33440d981b224e20d1c64d036906661da833683231a6433083650ec1036606c89350eee25343b8894f026e250c3bd838911e215a423688370b5a251428e84bf104224ca0c4c61b1b122af20c0c1ab0dfd05ce23b887482db163c2ce40bb8e2202ea010c01b004209720b2c30f12b9057613084aa82b70b8c12f41578e0e188c0cc81538e0e188c54f413d862e1c7206cc9390eee1dec4a680d904ae250a06cc93912661dc402987130eee25343bd856908da20dc68380d9095a14744a2413b845631d41234025864636cc42483070612009473a41378ef6095a097c7f30ea1046e1e1890c81af18e406b40d992721ccc23980610ee21dec02983890e26045c478813d0d3203d41a78bf1150d032e0d8868a818f17544898050818737fc59840bb8a7e2aa205bc6450f1d02b62e8833b0de901a632089fd0a7202940348ad88147190403e4069896e01a2050c26f0b8e185c2168612810b2af41f98832805b01ac032807100c200341a987530e2627cc4f1805b06d21b7c3798a13068e06340b7811102aa056c29284ab084613c443a8d790059016e123862f001a13cc1a989f313c61bc41a382c914a500b6030872111022a6443a8229001a0d4c1968253137e283438989f313c6028418b834713223aac44281111856005c065840280530d4c3bd80a3015a00a405b805a8053028c04b80ad017e1dec0e8806b005202143b8896b0e2600344af896509e60d4c2a88959016e057c09d84b9005a031a05bc06b06a6025c19980bf03a204ac436808103d102b63bd80a303a201ac04b8029010a1dc44b58713001a257c25f896509e60d4c09d89fd097210bc38485bd018e122c4b989590a36187421180ad005a057c08884fd102e20d433187c9181500b6006835301b6055c01684e115f221b41158368815b074403580c702d206443b240a38ee225ac389877b13e6278c37687610ec615343fd40858ef60d4c051810301f6040443680b7015a04bc0a98333010a12e417082fd0ec90216051810301f621b418b8084815b028c08180fb10da0c5c3bd82e106a6016c05640b78146040c07d886d062e01ac042c9f30109028e3bd82e106a6028c03580b7014a04bc0e48162816f028c03280b712d61dec12b876b12d102de12183530e2636bc1b48f2481471dec170835302ca) (ReplayFast.packedGroup 6 0x1363838623046a02c40138049009a0364340805713b61544259863b08b6024c36040578eee0562026c39b0135010621780270092050411a86230e0e01044638a1512d202c44f28551096600845118e810c76282c22d851d0096061c4d9833b04bd008611a870b0406215454c87f50fb2008460b4041846a1c1c020804d0ee2015c4d586230162268a02bc9ab004e12cc0248551060610bc11a86230e0e015c3f8887d059a327439084f50eae147436a89a90b7a3ab202bc2350f221f2408a83b4809b01043b889548083010450b8027046a188c38380b113ce095c506804d0a3a28940c381148083010401382350c461c1c12b804d00ae0e2402c8095103602c44ed84b30fc902c62118d8b0955025601382350c461c1c28e8cd1030e1c8408a8875184a35d202cc02704ae08d4311870712be14740c38721022a21d453486090846256202bc02704ae188c503896507123344485404d865a16f4385815710a2147456e895f0106334a020c02714b2095c5018041009a1d4437b896107122844483870b01ea215454c8c16809b009c12b8a03008208d4311837b009a28441c4846d0ad2241c66c85c912c23b2c07a87e709221e44298811513b901361bd849912c10106331867d0d0a0354508402784a6015c28b852d0a6e148c3ba876f008210bc50189dd142a29644b0804d06f61264508867d004d013637c87510a3e04bc3318a6b142101063ba80570a6e14b428b804900821754026895f0992235c4b4895919d20d32026c0410ede015c3ba877b0a6e14b428b8049046a1c1c026885502a616ec4d485d5134626cc5a087de809b0c0c2ea87f5067204444d484c911ae01344d18b410699013626488d713ca28ac2e58ad1009a1f7a020c76f00ae14b41968041140e257c38580831ca62142020c0570ef6148c29b86230e0e0164088809500820f94212880b01621fc43e483b4816308d4311870706722a141668d2710aa21444b287d915ba081412e801f1579025611a860910aa1fd4166895480b31dbc02b877b0a4614dc28b8049046a188c38380590c1221543fa87d9135e050431188a512aa08d471582030043008402840598992050411a8421084a144440787110f6a2894385885512d62a643fa8303182e059409240578ef61dbc20d887514ce188c5348a35046a061c05a825b05861c1c04a805700b20dec542819b007a220454c83bb07162efc05840b580ae01641bd81fb0169024e025815a80b3015c1bd8059083621d45348a670c4628d411a8a85033600f40c38707012607b40e18e468127096c04a82c30125015e02c841b10ea29a40a985c50d9e1b442dd82350c46299c542803d0e0e3c1c43f881510ee29544408a990452061c024814112aa2974541832302ca00840f6877f0f5e049402b8775165e02ec4f287df0c76282c2ad85fc8177300c4d140b58eea02c620d887514d21c2c0df805912d2077420c4059883621d4534870b0ef626ba026c5591c610126311870706ba02d4058831306ba02d4058853b030e02ec11a86230e0e21d4440887f14ce29a43ca881514c22a1478381530c1228d401e8111023216ec2e28421028a0b0c0e084250866016402481ef03da013459780eb094e0fcc56f88db0bf6155436e86f70a222852075c2c3023200f43ca8143034e024a026c87514d208d43118a67150a0d743838f07016a02c429d8609110229840a985c5146a1b2443f881510ee221c05d85d5009902d611a86230e0e0474294841717fa2a12058c35d0c461c1c0a380b10c2a27bc3bb8409135102c61ae81470176175411a86230e0e21d4440887710fe299c5348a99110e20545308a851e0e054c3048a35007a1b242e2804d0a7a1094405877f01d609ea026c623046a1f6401e8145058604643ca80b1084a202c407877f0e9a01340108cfc81630b0c08c803d0fb21e5411a8623009207bc058814301260f5c5da40b180b202c405a8bb5088e00843c48c4110121f2c10880ef0642101423d87488127024c177414785da095c05d82ed0292188c11a835d028e285421980450c6628ac31187070e4221d45338a69146a0edc4d942ed86ba0bb4505801913650bb6311823506ba02ec0a383890c461c1c3908157110221dc3678a9914aa0bb42cc89a902d6257a176ccb709be03a4479411583ba1bdc33e863b09661ae423685690d822a243718114830f188c3838936828f14f429a814919f2282c0a3851f0faa16641bd818712bd052612b86fb13ca18ec2058567170a125467741478a6a33e4505867d0c7612cc37b86c10d72206c32c8a8881770d7411a86230e0e100c17680bb0fa621d44f7841b0a7a14a41e0870b10aa1fd420e89bf12be052416681471c5510763118707017621d4201835d05da27bc20d83c10fa61c2c42a87f50c4608d4294853d0e0e095c4e7814908be243c13d80e71c550f065118257140d02ee1ae82ed046a188c383832d14ce29a451a8a850e161824088811d084228441e080191c6602ec503441b8c461c1c39042ed8c461c1c189853b046a188c38388751102299c53487950fb2298451a8a851e0e054c3858609007a047408c85c5028a0b0c0e0842508360bb44d741c19016203c3bf874d0042070220dca69046a299c542870b146a1e540a181a7135d105e53488750e0e1aa2201c35d07b21ddc201827b02ad)) (q (ReplayFast.packedGroup 6 0xed427e400191f200044828777026e243a015c63900e2035c12589f8800300045ba4003892e0bca000c8f9000600ac47a80010ee224441e1884a80572de401589070006000439b8b6f068d00ae001802d00562dac4408a9910ea08a453380010e6e23ec5bb8911052606dc1d789d10b1e029c673812111e60c0c69c823080b706d43c7402d92160004151802b16d6220454c88f30606371447c402b96d6220454c800311de23e447983030056242c37b8295071a0c8c0f68ce50e9d00ae47c88ef000223cc5b5888115321cdc00180ed0ee224440a48074800323cc47b80030002242c37b88f916d6220454c8b6703da078a000c11b11ee0c141bd800311f6225447c83a900321dc4467891116d621d44408a991c8634e45b38f1b11de07b40fc805f00021f043e8802b11ea091c1a9802d00b500ae3fb8a67060a01841d88335047a024401582c702e21cbc1af411b91ee000c08d86db0dbe1bdc479890b00c20c1447c80190ee2233c4888b6b10ea22045338a991c860abc5b388ef03da0b1447a83b1066a08ac21c42c5848e0d4c4f9802d805a04bc13a41278e5a23f208dc8f9000616cc3b88911036e1d444dc85591aa1000e1628ea9058a23e45b9890f024e000c1df40d58456094457583af01a9000e5b9890f11f21dc448886f71216046c4798b6b10ee2954162812706f605240928003009e23fc2988c4f07f20c84272411b858a0dec47c8b73121e16cc00c88cf076e23d4754831507821b5c3b889110786000c08d8373012e04ac5d043c1824e0efa1dbc8ef16d621d453383b7193a23ca1dbc8f907aa0b1647c877b11e623e41db8b6b11022a6418183c1121629fc30d82c516e6243c3b889110e060f642b4846d120616b409289070b52147411988fe87b32dcc0a4890e87832dcc48783b7058a2dac4408a991b0a1bdc0f6856906720a62162cb73121e23e43b88911076e2dac43a8a670b6623bc31182c5004223dc34980eb120e14744798da501360a8c45943b791e623e43bd83b683e307c41838ba8876f23e45b5887714aa220454c887504521dc448888f50e262dcc48785b30032233c38188fb112a0edc4778623078223fc022853109f6241c25f8c250b3a099c634819d0da217145b08324878323e45b9890f0b661dc448883c10032233c2a884b5120e10bc28e84bf07b20294021855b0b610f6638983c90d1a1d8c1ebc4f905310f0638987f8876f23e43b888f50032233c00684f3085e028c47c8019119e23d400684bf0a3a2dcc487891116d621dc52a887504521c4c2d9870311f6225447f8c25031a16741338c69033a17145b084de876b067401743ad8cde118442d43a783fe19ac1cf85c2804b2a6456e8024874704942d443a180960a0a0ccc12103310e2e33586b48107257c4bc830301060daa1bac56d0afe0bda1aec8eb0032282a1a6c8dd0032276a14dc29b02e50cee182836a85ef004c17b42058ba2081433043398c7a312219bc4ed006a3582066c70701990cc62b48cac85ff01841ed88d885f7130c07184de85f325bc4bc801911a90a7e14f8a0683df07bc64f42f7802200244c08872856312fc2de83f904ce3b6a14fc2b1135d036614f80d884ff09fc06c4225844a036214ec2fb01b101a614e8068818f0a7406342f38e6a0362177c3df01b10bb63fe80d8817f02fc06c40b981720362173c29d0b8101ee03d80d885cb206406c42db91820362161c29d05b5041e14e8106857b0cc406c42bb853a0b9a15bcf2301b1071e0e380d8856b144c06c418b83160362159cd0101b10aa614e8d3285473b0406c429592560362148ced501b10a3e14e8e60851b0dd406c428b8cbe0362044c08901b109ee71480d884c3282406c425f853a331a111c7eb01b1088665780d88103020406c421f8552036210cc2f301b1023614e808c84230a4406c4205851e03620f7c67b01b1070e14e8690810f021c06c41c1851a03620dfc3a701b1069e14e822083370a7417f4187853a0a520b9c2b701b1059e14e822282cb0ad406c415b857a03620abc29d14b5054e33a80d882931a1406c4147874603620a2c21901b1050e10f80d8825f0bdc06c412585f2036208cc3a101b1045614e83ac81d71c442cf40d58e6e0dc2068c0e9175502ee52389ee815b134c05640b582e612aa058c2a301b1014e14580d8809318fc15d404185660362013c96f001a246a010c02112aa008401380410ee21ddc4b589690b5a11b413040218092009c0208547046a188c3838303004202c43b8877700a61c4425685ad016a1fbc3f88a450f92182421086330a161d0470786dd0dd6335c23682991c92282a05acbb1058a0ebc4e387cc80430c0c0248141046a188c383832d0b7a1c2c101815710aa21443fa87d915ba2ebc4bb8abd08760082058c049004e01044d7809513661dac4da82e51cb5025637b81dd0cfa095c1c4807d0ea226a447c89a306f603d41008531069d01360b380d102d1010602687e300810136020842f009a024e3bb89aa80b312cc31d86c0809b01343838623046a02c45218027009215442598e8107b101363838623046a02c402481410126147445b8021009a01643e94093830e055c2de804c80b3299c53482cd09ee1822026c04d00ae281a026c7070c4608d40588027009a145c28e89db096618ec22d804b04ba097c0fd82e3066d) (ReplayFast.packedGroup 6 0x149406240838682020a062c2e9016b07fc58440ad897e02d2041c007009a1cc40db80070e86020c05640b5904232d2056c007015a0b8440d40ad800e0dd440d408380320e0c2a8854713b215a42368299039a004c00480110c423344436404d88da0cc2003c699000e01342bc81b280f30d344d1404d8e62001c0db86990ce6095c2f382a50ebe1b8c3308365015603ac712871311520054259804d13b2108c28d84a3079a06b42d688e90c421c845d5887f01b620546ae8160809b1a64398867304ae001c2f382a50ebe1b8c3308365015603ac38981b700f20be400c81131345001e39886730d3215342ba82f30712001c3308cb30db61b8c37886a70ea2055c33987310d32001c33085c904ae16b4300842f0aea1af42a68813014a02f41a08b9113fa18d422a8d61000a0cdc36d875106f60e2400089c30c321d4c09f81610105001e1a086990ce615d435e854d0e62204c05280bd138627f42d680070e260d5402680ad000e1c4c34c857504ae2e4434e85ad0712000430c807905f2034450180b513b502b600387130a9a1a6433985750d7a27f439886d70ea2204c12b8b91014a02f41a0869d0b5a10bc1aa837b071200044e186190ea618ec22a833702d2020e03c829f01a2020a003c65d0a9a1a6433985750d7a27f4398881305e6095c2d684730ec203143d980070ea2064408383cd001e0c5c0ef80ac818b02841268249018a061a003c6f7071200041a086990ce615d435e854d0e62204c05280bd138627f45c8861905e6095c2d68753085e18d422a83371ac2001c0c380c506aa05a403c829f01a2257c09b808381062492068c0d101d506ce39886730d7a1d7c2f382a50dc619841b2821f07120ea2075c73101d606cc4ee81eb03a626aa0d9c73101d6135425982250ce62e4443586bd0c3218ec3208703085e0b8c50889270b7a084c2a682f304be26ac156855110221c840d9896084271cc407585e70182084c00a42258e6203ac0e642138aa20ab44d541eb8e6203ac0e686730e6203ac298854d0aea0e2435e82f3000227f449389ab0726258407a834f0401074e39880eb036e1d7c1098bdb11022a641c480011c9225820e6c56908da33620d9c5b30ee20a9c07580190706145c298851d13ba0e2400084070fc21f9c5338a5f039a1d7c2f381b308ae084a0e6c4b301d6153427c846d19b219cc0e686bd1026010a0e6c4b30ce62e44435863b085e021450841b3836e1d7c11a8212831f12cc2a8838d0ee20a9c030892f05d207ec0c78001080e2934522880110ee1c8428e8a15095a0a2400a86a1036635541ad418f896615440e6801500fe12b434c8a150a3a36945d48983060a03144cd41818ee20a9c6c2840700020e2403f865b1a3e260a033c3ef07da145c28e87dd10d1011e18d831d00ce011c437877708e211bc0c28298808f0c74033831b008d019e0c7838900cd01fe0c282ea80cf01fc033822f01fe060421e407f80ce08bc07f86ed0dce1dc403f82a6831f019c11780ff03d6060637686e700ff01fc3b1406781fe08bc0c0807f00ce1b9c0c2877b0eee32a41eb41818496019e112831512aa019c0c089b30eea26cc147896f031e117c4d481d309f218520e9c9a309aa14c409c89af0f6218f415f418f8de61b7c2068e5a83030e24117857101fe0e942c280090dda1b7c0e9857d030206c40c741d3874a01fc37686df0bee1d420c7c36f0cae1d42033c955062a089411780ff063a246c1aa81fb0b260e942b8858503a600241c4818f1346019c640815f0a0635ca0c7c311031e26ba15fc6df0de217cc2098cc080ff27441b1836700fd0a864aa8e5b1365089608c808701fe08bc0ca855f06da318c020c225017e05140204295935e0a4e3bb8a22845f07140e681cb045e0a4c723422f845e2f82149c6ed0dce1dcc15082a684cf0184671424b8ee20a9a117ca3303961b9c11782a713a21a32117c76f039907ae3b782a6835f108c51c40f381e606ba0bfc5bd0c361474153871307a636b439182671049059e259870e818f1efc15340a784120e2a02ec209054e1dc412580f507320a4c14a85170a5a147425989ab00ba246c013864100e200ac181845d0c3616f41f9844c80bb17543b882950a3a26ac07a82930a5a12cc28b8433030a08c4452899f041201840a082530c52059c53a87e10fce2a645338a690f22297c0a78663057e2af42de8be70802135c37e80c70c8e25bc18a81330e3205fc0428421061e181c3498755045608bc35e87a906a20b8c18482d305061dfc0cd879b014e01720bfc71902660c540258067089e09742528be91ac608ac437817f03d60d4215fc61708561b0422d82e307410a5607a8295049e0a8e5238a74852b1dc407a829300c2246c0388a750fd2291453988770e42186c3b7802b0aa209145b889aa852708244d18627100d093e03084ee84970a9c3b7824a80571524038864110ca190c215802b0e821682125c001071208c211ec5bb0b7a25b2118c7711d9906d607a8a74809b01342864197839a00020b8c45f1b8d04060808000803f007c4bb4137871a04da09cc62710f100ae321802a826f0e6409c412188be000208dc5f902d2058c0358a5281af21dc25540c387120002048c61b0b8d018e451820300c501d6320844a80bf0afc3d980c306f213240cb813d1562093c3508ae2805b)))) (q (q (q (ReplayFast.packedGroup 6 0xa9a0e6c69d054d06f639d82a683731ce415341b78e220a9a0d7c713054d06b639e82a683331504550405184060142033c06100cd035619680d4825f1c24119404d8a6a013205cc12f0171033629480cc832b1c240d741918e1228e20c6c709090905f610182aa82d718b42dc41678736149a05fc30b017d0586386819882370d4c08d414d8aa20a220a5c6c7065d0516381872a822b1be41df407585fa01d2085c31b05d904160c6871481fb18f408540f380160f3a06ec637037902ee00e817c8153049415e404f85fa013a04ac0411b09017e399805e81231bdc0f1408f8ce602a2044c21d0e7d021e29e80ba80ef06444d4407387e6091202fc6771d39007600c8191003a1dec22f401d8eee05844e788c700ee00640c880730df617540a0804100c2000407381b90ee20a9c043808911022a643ca80dd184e05ac3bd832b064a05444cd89c71306062400e8301060e06b402f82530ef9022600c81910df61c843bd818913ca03cc395828b125d021e3bb816100ee00043b882a70372039c039801903220104030877b031227940f0892f0c7a021c52288770e5610c40d68095028a398a043c77702c200043b88115054e309c0b5899b029a260a03fc4f9054d01de0398019032214f429d8189017501ce3bd80730002006422f819080e7058414981b901ce00640c8804100c21ddc3bd8771054e001c043864b148a21dc03f852900ee01cc3908089130624bc048808f13f9021e3bd80070ee20a9c3bb81b901ce00640c8804100c2021c039892f024a022443a888114d22a643ca8a5d0166052c4c181110e26382474c8693012204ea044c3db0e42279430d816680e7010403940878a5201fe3bb8a150b5a011e24a856719dd01061c78001057201041c7800107221dec03f4041871a0e3c0008cff01120e4423484730522220c043821106f603f402382b302ea010207ec38f00020e3467f808907220dec1ae84d501fa0adc44180870b0228041088105013e025c0ba8b4d06de06544e883d0820b0e3467f839106ba13541c78a01042200041bd8089056e220c043856f008103f608280fd110506ce24b8ace82b72fbc12d414d8e260f0c16141458df611a40a6403f9e5a3c6c6f98322807b00f401f82cd113d02fe1d883348103025c05f8081028a056a0b9c25102e5046608c8000835b20c41a3842c83231ddc0b08a0a83131bec2b3809d081612cc31d8e81170a125416a4183895a0a9a0bdc6ed184105964d7829302c31dec003405f8e7a0f0c389835900bd05760f486b882af1a7c16e8610827f093433041358ede001c76641138ae20002083c07f000103ce31680c5800e279205dca490a76001a012c881004a21da050c35d1365023e2a683cb0bcd007e1538203021e1f843f38a6714d21e44050869d0c3e3b3c11a808f003e0142050c10f0fc2299c65483af15d6273411584750141025639d87be810702ec5d3407d8c4e0e5a003c569000d017625986be800f001c153833f04ae001c15387a3000e0a9c04a807d01061e1c3b889a30a62041c3138697071201744aa82e505b6379c4c385d7123502ae2988a5515ba03ca04ac07d000e0a9c37b867d0862002c23682570f46020c660407d800e0a9c05587710cfa1bdc0ee875106f6001c15387a30b920e2400082571352255407a80c500fa02d404a891a818b0e0c29a8490815b082c09a40ab800e0a9c12b81070c3602b408986730e66031412b813f0ea21b7c1c483a30156084415983b302f6372c11181648157001c15381070c3602ac3b88de712a904fe00382a7020e186c1bd813f0746051c055413f800e0a9c083861b0159044e00387a3054d02b63c3805d854e041c3b8805c8157001c15381070b7a02ac3b8898712aa246c182820307121c5c31287e10fce297c05640c5800e0a9c7908257020e1e1c3b889a312aa001c153853107f21c041c4800101ea0df202ec955054e1c0402e82090189041e3b889ae81d703d452e8a4717b503160338382816b19cc23485c90dee0572056c6fd09ae1792041c4b30c2e0962033c53513de03bc608404d81d20e64132400788da001c398804d04ae15a40678067095a336428e854d0012004c00883ed07e20fac4c78cad05ee020c2ba80ad018a3b1c07587590306083c2e380a110a620fc30c86bd05e608ac17180b481d7001c2b48083195a0bdc008801300120fac1f680670a9a15d4398804d015a03147638c3104ae033c2568cd9097e05b2062c6a103121af2056c067000e095c2b484ad19b232b438980c510e1019e003856904ae033c65687430532019c389871110e2073428e80ac818b033c28e8743015a0a62033c731036e001c2b4804d04ae033c004801300220fb41f883eb07de32b417b80830ebe019c28586a1039a0a242fc8c31002a188415886b11b52214a026c007009a0314381811301d6186c0a486830cc6001c0838d3d04121c8443b8add027e055c0098009002230c44bf8beb1109055e39884f90ada257c5f589d8827f001c2b480130012004417b883f07da028a089c683000e095c2b4881b00260024008851d00ce1c444344107818a198c07580d18c360342075c6830cfa001c2b4885281a31c0c6c740c582921a0c00387310d3a06dc1a384f919d632e400980090022336438283f107da1aac05088a1061a18641158c31107e) (ReplayFast.packedGroup 6 0x33ba011c20b00ae00241998663000e155c2ac855d0556031c16b80af00460e7c521870317b614c443a88771b0e08a45348a55110e0f8c1fd83f50eee22ec17d87490e961c943c789ab12de08dc14240238e06231c4e789e5130628545ed85310c422eac25f802d084621d401180e30b3a0fd41148a690e9631a40c6819d0b6a068c017420b8012001c1058e310ace282a105c20b025b0024338848d01af1ddc6564057801219c4199848d000e1ab40f18045025a015c11d80d713b6159c618423b863e257a06bc67106661234331839b04161ec4067801300220fc4318822703da336463b80d68417159c03b412d93ca38c44b482ab073209ca02bc00709aa1ddc150400980ae002450380070cc607643bb8e5880af123402b86191e42189c62f81e305720b9448f4057801204b44ed80070cc6076402b8958825b001c331800903b204b42988076825b198c105872110ee04b41fc8076825b221c56e8663025a17842f4895f0d9208243a482ef073a0aaa105c6c30d8a01844af83f915cd07664f28a231416189c29883f9025a21dc39086c30d8a2b9a016c705097e2b043904009800e12343318567005a317c00489e519de09ec51186550ca207fc0578a150e0a149469e8721039a0b1c43a888110ee0a2411582290fb22b742c7825d199e17a421b8c3e815f060c0db8288801300b462f81210cc600241cf80af0416011411381d88417001c24681c30ca2195433181cd0512060c0ecc25f142231fc4b040af801204840168c5f0e0a0f740b383a710ee1c842928958801300b462f81210ace12340a988531862207424685670012004c16a8227002221a438285250e4221dc33185c3040632d2016c1210ace123433180af02a609ec42982d50012004c0088c31107e089c1f088690c4e1c14292872110ea21dc1148add110e20743a487230d921b2c39287270bc200b40f182e4823f1c1431385250e4221d411486cb0e4a1c9c01640af800e0a54003848d0386194432a86450242198c08f839f015e0c1c0228f21044e2d5c4b040af8242001c24681c30c8a1954328811f015e0764172891a83b30e7c003848d03863c840ec84ab134507662de86450cc621d443b822915ba221c2e185e107d21d2410486cb0e4e2564016c7050a4a108c1fb802d0b39047e3318007118e273c4f2892f05ca01142de8703044e2854292826b0956108c0c680d103b221d41658695041608a443087cf0f0208ec2638802815f001c24681c30ca2195432286630eee231c4e789e5125e0b9402285bd0e06089c50a852504d612ac0578423031a03440ec887507fa0fdc165869504520f9c43084fd0f9e1e0408f823a844f060c0db8226860f0b940e6892703060a220e0c1af038109ce2b382ab141603d413940cd86160332173c8eb144617b450a42e58c6e073414482590aea06c43d342b78572031c0e682b684ef18dc123827685bb001c4b442d985ee32b216bc1af05110b3e259861708b90ae60e686e9037a06e415bc2d50b990a4e3ea825a84d3114c6e9845a82bb001c16c867d001609a434b815c82ab001c4d940d3826a365411f81031bd60d4c06981af15f20554220421f83c604a20ccc4c90a7e06dc0c181991389066e07589a282fb185c22440c3818626ca048c3050bd5023e03082030f86220454c832b01ce02ec21a4037806e26cc048808f033626bc00587750ed607340f1828904b2031c125818302fa1ae20cdc7750ed607340f1828904b206c431480c7030605f40b382f282fb12cc25c8497085a029465682dd1125023e01b82a1011e00dc4d9876b037a06e415c4091806e26cc150848d011e159c65681530ce20adc4d7408f9c8e00de01b80770df2001c129857f0ada327c6768ceb011e1a5c23a8751012226bc314820302fa185c4d1853715362ea44b783050c5e261c1b2876f04b105f675886bb043e0b3c0cd409180161f7c0ae4037800e094c296817d135e2d040058431012220e424882691b3200dc07a800102260b9c0d381df011d05f6003852d04a618a4101831102fa12c41278a9b13460c14331834f12de185c4c380f50c5e044c1498cad011e0b9442e86970a420b5c758819a8383074c12c40d9899a098406c410b82320704085817906ed06ae0d5826485fb0dec6e182ea83df07bc3a842ed985e26aa175c001054a0abc4c340ff852603fa166c69304a101464aa88a512de0c0c69c8050858f11d412482890c26060c21640ff822632b207cc0ff01f221ba136c6d70dbe272c11280a4836709b44aa406f8c8212cc05289fd058e01bc0d98368858f27f432081b312e50b163a182a0858727f475e42bd82a60bca15cc49519590ade3148166856707ac12c42b18d26078c2de818c837f1a4c0c689aa830b06141d4410d830a0432046c1850119022e0c2808a821306140844001837e0002156c49300010aae2b58000838b071400040ff81fe00020c9c1930001072e0e58000854f160c00042a5874a000207cc0f900010a4e2c2800082f305e4000417582ea00020bbc17700010a463a983aa85171d4c2d542898ebe0a9a132c763054d09663b082a684a3179c153424b8a9a0a9a124c6a3054d08ce1e282a6845f0f1c153422587920a9a109c3cb054d08462d182a6841f169415341eb8d420a9a0f4c699054d078e2e382a683c31d7415341d38786)) (q (ReplayFast.packedGroup 6 0x1c0f48046821f09ac09885d3114500b60b2800712d2080c314820b021e36943f3879102620ba45d6802c8263001c0018a150a4a2794259801f02f902be3bb80108047004403b8019029a1ddc14a40038342151c0c181b7015e1bac0de850f04f6008c098800282fb0024179414f839a078c30b82cf10ba05f424481c2829b059400880a1049e1ddc16e8629030601dc0208203052609cc3f38a5f000e06044f2814d0cc6053a127c01102ca02843bb82dd00ee09cc5228877049e1474145c007142909ce101840684bf084c0524011814200440b241d9835e06b413581d303b20de2126c1eb05150536259801f029a07ac1794223892a06842b382d8834306e40f480ae82cf07a412585750579030637580ae803f027c12640158a6a0052008c01102a900561018c11049d00464aa82030c520e74008801f11b2039c033832b00ee1f9c5228a5f10ee334c748824f0cc6145c0438529096626ac0c18199002a12540d0856704e632b200fc955073a05043a189550c5222941508567092a059c1708cad037207a405789ab003e25bc0d7826905ae09642fc824b0aea088c06040a18142097c48d88d1003a245214fc295003a0b7212fc0a104be0a66049807704ae1ddc4b4801d052b0e0c475409389aa00641c1809284bf097c4aa428b844a094212fc0a111b20594314820300ce097a0c0c0070c5201040c7829313c9028614580a1025b001c49740a18516028416e40c388ea10ac09640a182ca0a2c06180410406001c0908a0b052627940c08551096629140508877142a14741274293840618a41fc8531040224b45d4428b8eee098a133c6790476099a139c1e905e509ae0d681c0821706b4085426983d2015a0acc15912a9098e1318954818f06f4063426382b2097e090807684bb06b411982b2805f00bc1d142198432088c126c24b029908ee0998198832b06bc18a81d303ca0d24088822b032908de0c18caa8443074c110410b8636042a041c0610105082e349802103c507fe1d784ff1ab6163c16641e5835e074c1a541e1844a0d220ecc2a9069105d60d6822f02e9014e0d6823300a505d608c817506e504d63b88134836b1dec4aa41a389ce10545098ea282c7151c1258ed882b7060c113825108421a4c18781e282a707a4330413f9e86266a096c1cd049206e409f861281c71734057842c81af078c12c405380a60dc2067c9b3003a25a2060c09d002a1af42ac828b03c102b6003802d0c361c0c05685170aa2151439088eb142a21dc25f8a55196e25a2056c00709aa02b4234847316a212cc01685d5013a0304067842f0143001c05040c189aa12cc00380c1085e02864d980a10ee2065c0c180148183001c320892f0b7a186c38189b303fe12cc3b882e90182204439040ad805a001c30d8703013a041c04680c10159033e6418268818312cc00385350a3a23ac50a8183029a07ac35e82d304a102b63908881153206d44b4402d800e00b46df81e28157189c29880ab14a100b600380cf141617544e788c7013a00b4380817d13ca0764313853107f21c8443b8a5515ba137427284c1098602b426c402d800e033c50588c7013a05f44f286270a620fe40168a15030602bc12886eb037a06e401182990902329405586b905c603043ea8637002a24bc2a381ff1dee23aa067c09d000e12542b38cef0d2e11d404681cd03720b940be8259058e1984711824d03ca07040c340bd8d7602760038009005e36fa046c0071b7d00be3b58008802300dc48d4009800e002400881eb005e15642b3814d011a024e3bb835c811b00bc2b38043800e0a82017c0110d5e19443568009096612340038cef160232d404e8551019e0bdc0ac4011891a004405786eb037a06e40114011801200442b382ab0aba1564128802f00ee147425f82d70966001c15080430c321afc06082d3002a0534131882105f1010e6688cc8805f001c50a8a03005e05644b0402f800e3a12008c0070022024c50a4011802200bc04680090966054c32a80070cc6035c05e842f01c6288c17389b302c6154416b805708b6092c02140e38c461ddc4d7816712a902f600484b30d7e0b8c3298655000e0734307828904560b441a0824b014a02f416783f301c618a414a40e382a6198c00380e3144607fc0ad40e382a6198c071839b072a2552071c2530eee26bc15d85c30525035e00380d705ca3a5a06bc00909661afc003842f01ae028c74b40d78e0a001c2598e970586092c12882d7018208bc00a8517013a01dc14f80a105f212fc2de861b0e4221d419e8d92811b00bc0a980070022002433186170c8202343058e950eee0b9a046c0090c2e10bc32086b70c3200bc0a986550e0a001c00884b3091a198c2a880d701c604b474b81a305ae015c2bb824b014a3b1c4d080310119068e382816503fe333c4218a6714d2058c4d9896f073e08d4661888d0581058e0ff877705d22fb44c1412d8b7a0a52071c72110ee2b7444380e314462d9449740e3873e1d243bb86c9135e345c48d40d7801215442178705096604840cb8077002a14745d5858f04961c8401680db10ea0fcc1148ec719ce04440b1835500af06bc1128258805f001c24680d719dd004600484b3091a19c431d87b105aa004c00883eb08a6154416c402385aa060c0db850b0a8e0b62004c0090ce212340118007025a) (ReplayFast.packedGroup 6 0x96414481b104fd00de00087510226045a017c0110006059446c802f00a20aec01b407f83d2096414482130af501be64f81e904b20a24109868a80c7145c29182ec806f18a452c8955073200ec01b80770df2018c4b7806f0cc61d4403ec185193e07a4135406f835e00dc2de80610c52333c69e836b1086148c180830514d226ac4c38133174a074c5e5835080c70e643148a5900de3012028c02f11b200440b2862914b2000c4aa8203007601dc37c807d0cc601441bd8147006e261c03183050fce2ea452f85230a6e327c57e89ab134607a410283f30992365468d407d80a20dec0a380370676261a037c9cd0042148c1d78693135606dc12c405194b2011e37c81ee807714b407a8c1104a900be008800302ca00ec15d805b12aa18a446c8a590a5a09544408a9905d62efc4c3802f035e074c18a8373008e243409981aa808f078c135402f8c522554296825510ee2b74688888115320ee452a87d910ea08a4533831114b225bc02883030a66039426c84dd07fe011c331802e808f18a468889a3133e22946678ce10b76011a01dc0110006059401d805b854e01da01dc03b00b601bc4c3405b94b2236402d86290a5a255412a887715ba29544408a9910ea080c030899f0e860c1419384d909ba049c1ff85d9104e1cbc1d6406f8002088407f405b8c522554296825510ee0ee456e8a5511022a6443a8229114a080c18889a300c200044cf80d119c217a42f1849f07fe16fc0728d910f1e202c2ab84270b6e31144d588970dba1d4201dc6290a5a255412a88810fb22a6443a8a6704060c44028803b0c522554296825510ee295456e83b9114a080c4b7853301ca136426e83ff0622220454c887514ce1f6402882291346267c67085e30b7616fc023c05b1356082c1a1403b8c5214b412a887714aa2b741dc820312de14cc07284d909ba0ffc181887500c2296433185d9104e1924017c0ff12de08a44d1899f114a030c23a82490cc226ac140805b045a076a014c17906e5004600880198ef6000a008ce47000500260e680d68007001c0178003003a024c4b44003805e255c00c802f00220594133800305e20024014877713060034023826b11460abc522887700fa01ba004c02f0022000c17880410032099c0b282530126273c4c18353001a08ec09081250012011c4f2842d026209ac313823d11461c840878875110207b40fc820d14d22a6413b8c2b050a06340708344800700bc196801900220594001826f01da0c0c3f08a6714d21ddc053803b142a1494023806f80fe279201dc707033228ec0ad4003803200bc0088165012625a401480090076089c001804503c500ee4f28627118e273c18180410e0e0cb450a842d0a4a0ac43908da510ea22040fc820d14ce1fdc54c832501c21e24433803b133604fc05f822b043e16f411c818d0d2a021464d403b807608cc11780a5097205f201dc251049615d40be402982420066003802f00ee00644ab803b00ee00bc00881650052024c03780ad13c901be279800d0a62029a014c165005e004404980c706a62854014820900de279403880a3003e10bc45e406f8866313c158842d00dd031e50a851d014f260c1378989027221e40a789e481271ddc017407f896604a2029c1e30c6e1afa01dc03b00a600ba01dc165002200bc01d87770a8e060c004800300fe07ac0f180a5008a058a03fc1d103f900ee01d805280e71a4c09d4053812601da01dc07700a600343bb800913ca189c28e87050075014e64b8777142a14740298009824a00242d4405393ca189c01dc7210a3a0ac409782db018e09ea01cc11902ea014c052402f800e01fc01c8223007223644d5852912aa00bc01d89b3073e0594335807f0072236410483810962268c30c807280ff00ec01c802f02ca01dc0aa88d90a6a01fa01dc1210075027e0d7814c807700e446c801102ca00ec04f89a2807701dc01d8954813f1904259809e80e712cc24a856700e5027e15582ad00e7027465681e90d7100e6008804305c201cc0d7835301a6046c04c809f04860894136817b0072380c0b4857704c901ce053801102ca01cc0a7c61b0966078c094c01f058501ce0b2801112aa00bc02180a7024225bc18188cd0fce297c03882e102aa19ac03981c8814f25bc021802f02ca268c31380a70a4a048408fcc0512a9029e0b2896f008600bc05389ab033204444aa8303119a1f845338a69115e0ebc0ad40a78242010a03fc0a712a901be123812880bb05640aa402f82aa0b140b2801112aa0184131802f11b22b2c111805d135614a43908881153202cc41481ad12de06bc13581d304ba09940f482b103c6092c03f8cad00de268a017c011023e00bc4d1411f82ca22944cf895504c60044565805d058a0b840a789ab0562047c4b7835301a6046c121822502f6015a08fc0610a4a1c8443b888715ba0e741818da503f2083408f86650e8a176c0d287a4823f02743a480230d92047c2f0414f834207ca02ec6190c36189c0f1805d1345053612181e0815f1c1438380268143091c10f402383c60b6a008c011025a392c008c01100460a62042c64f0d2900b6349826a804705943148011015e008c17080a1000e25a47958203005a260c11d8a15008e09ac087806311460ba43f383050f22297c5d4828304b61494025822b13ca053c2178084808f))) (q (q (ReplayFast.packedGroup 6 0x2c46c891b1c3225bc311813512aa0d646138195130d01ae4aa8c27130d00a600581250186006400e8135002201ac05d806f005201144d182d90b7615b44d98775044e06fc35d4089811210d204bc00b00320074036812500ea1aec23f8291012e026413c84510975033605480ab0159031e00582290c421c0c21180cd023a07fa02ac11d1a5a2a9c27f80550472067c1dd4097812e002a042c0851abd0306005823500421a4c05f828b030606dc2a380c10a1502fe00586210e0612ac211852510ea06445338a6902960cd414283af0d9e05b412840838da209ac349818c80d3004c0348487010500ce019810c814703d44408877153229540708328812f0b7c14840898152004c01b40858b2e31a2013c6df063202fc01340738056031c012400b810a001c04282310112078c00580a3096601cc04b82b6814f0fec07b8ab68147028c36c808903c6029c15c40a3839a02240f180e2810b1dbc0428e86800703d429683990006024a042c0dd0152073404480850145038656181ed01bf0fcc01240ab815625ba000c1a30001036606c800081bb057400040d7852e000205ac0b5000103560c4800081a30afc000405f80be0002065c3390001031e0a180008187086c00040bf84c20002058c0b10001016602c800081770a3400040b7842e0002059c13d000102be07e8000815703c400040a983ba0002053c361000102863188000812f03cc000409389220002047c287000102363f680008093012400040898862000203dc07b0001002e0058000810736a400040818f62000203fc089000101d6054800080e70ef4000406f838e0002036c2b5000101ae0c5800080d33304000406398060002030cd6d0001016e208800080af33c400040539c620002001c003168101464e080008097236c0004047842a000201cc21d000100be31d80008057103c00040298bea0002013c5fb000100962fe800080471724000401d8666000200cc63d0001005633e800080271bdc00040118df60002004c1b90025000e2ea8001800600043b5808d0001000e3b78001803200744d1816500220004001895511b2039c15182fe800700540018019003a268c29b81650c4e00440008775136629640118009039a18dc0f18289036227f40298483097601ac4a5811f12dd008e00a8003003200744d1853702ca189c008800114b2008c03b80ad06f625540c282091b4a25bc0d7835300da0c540e981ab03b1008e00a8253003202bc00e89a3114a004400080ab02c900760b280190022000400a8003003a008c0f181cd11b214ec4aa877504120e644d9877914b2012c0048075051206c4052822506ae0372011c01902ca000400888a50866007446c80030a762554381861b04120e6439080830049007600c80031c8e00540018a59003a073401580a2803b00640b2861b002200044aa83990412005412980af08662294001801d004e148c66880250e4100760b28003000200644aa80110c3629641048303180a233429685230fce01dc4d58a5f0df202b40db84c915fa061420683f3193e018c77080fb08e1004600c89550006008c00c8011000200540b2805b11b2082452c8311134600744b7802903c6002403a805704bd00a630d8066803b23641048311134603bc29d8a590b12007461a81cd03c6024c4d5828910ca029a011c011054e01dc0b28001003225541048011002a094c001802312de009c1a984f30052268c216855318d60282014c01506a606bc008801914b20004038802901f200e4217804704b207ac017882d00d1011e00080150426089403440398012084c45e4029847e0c5c7058a28804714b41048253015e296418889a30c8200740e681e3001200ac03a82891356163c0d880a50466055c4c3842108fa0aba00ec20914b2186c0688da50cc60dec1c2804f0ea2261c07f86d704ba07a4052822f04b10006001877b0022005400181650292255401180610c3600e446c853b062621d44408a6915321e54014896f035e00040598997062a074c13581110d2604ec1a8400191b2186c030831310ee2b7452a853b133e229452c8001003a011c4c38077017603fc18286890102163477980df016d00a60018165002a004401c88d90292008c30d895500c20c4c4408795153221d4533853b15962964196830306ae00a417e81bb01ce02cc3a8815115e61b7c02581ed01aa09d201cc95502922b2c52c8253007225bc01381af09e60144039806f00ed01ce1a980230c36018428c80f5104a05fc53489a300e219040d4807304f901460d78a5901fe044c03f40398292008c4aa8acb14b20cb4014803900ee04542b6857f193e07a40d486bd0976025c51f825904a206dc2bd40398c36018429680f50e422b6c1a78c1110ea0fe41bd838703da299c4d18751130e01c432086df01aa09e2014ca59006e1b5c07f81e900a100760008a5902160c540e98029044200e41b985b7003a0b62040c401041a2af2017c1cb038a029200ec1770102119200ac0150032246a00ac01100060594017801d0ef600540478954815b1be40ea8750811f04dc0474015802a2552053c21105b100560778014803b00bc008800302ca029c00e81b4814f18a452c8955011e080c033837b008e01da051c1e30012032c144409383c6185c744402f803200ba042c1e3068500a60e9802880a3) (ReplayFast.packedGroup 6 0x80200ec0090016007401380130152001c00a877b0a5a25543a8837b006225bc016891b0c4607ec01d80910e2d00b60008029002a001c00c800d06a602bc01684f310de01a42a98065011a03443718a26806300040058009002602a400a875106f6001c296809b123600b405a89a301d603fa016c01500fe035c437804700c5009e014800900160074381801700921dec4c48771004e09bc3bb892f0c46063c02280c500b614c41008a15048221d421186d1060a29a4301802d1335009e005800900521dec3b88703001a0d4c057801f097e1474082816f0e42167421188750b1e08a41268c690bf204440af8065004d005e005802900120074137828f00921dec00b802b8eee260c49786230136063c29880c4802f00240058771051e094c00c801703ae011c00f802f0eee273c4c180c5060618842988bdb01d6369443a888110fe00c41038a6704522a6440a8a15007e3c6c25f842302c2166c41e8c410b2a1e642ab801b00a6037a00fc029003e27f404e8058802f002c004801904a61dc41478703005600bc3bb80c5139e260c44186210a622f6c0758303002e00e46d28875110221fc0fa82291532205401f8f1b107a31043cc8031142a108c00d808507e6155c040802480630684083402f8016002401e88ad14ce3632015c0290aa201c44fc802900ca15440158244803b002c0048703003a00bc0188043002602a4003877b0a5a255448d86230ea200dc390837b10c5010e0058009009a00bc19687031d0e012402181d70ee233240208051008a016c3bb88c7139e031450a853117b612fc2118875110221dc2ce8229153229546348f1b00ab029c02f40518052007410c8058808700a40058009009a012401780311d0e0cb43818055002e010c02281050ee2016c025804100a21ddc46389cf018a28542988bdb097e108c0f88875110216741148a9918d23c6c02fc19d024501760e9835080b700a42a3823680ab009c024c001054100c60148019024a01b41a980af053a0faa017c00b0012007400880130152001c3bd852d12aa25bc3a8803706f603d40758093134600c406b401180223a1c11880491d2e213c00e820b00aa12cc01786b880ab002c01480450eee0152028c7770259012602e800880870074018c02f00e5009e3bb88828023000400e8019024a01b474380110043079c03a40118052002c0618065006205cc13c400980ee0006014800b0042010c08080db0002009c06a8007008a014402d80090eee118c0628983148a2e9402440098052016c0218001004e001c07d810309aa1dc43bb8687130602dc03d8027092a00440d78567001202ca02dc00b0052009c06a8045004200043bb877100ab03040624021804e001c000826f1d2a00a4005802701aa0114021810100023cac07d80db09aa008434380c5015e260c52e8771148a089c024c87709562852021c02704ae00a40058049004e159c00080d5008a12540288021018a1dc46778227037207a40608a15130612ac02181c11102059c250899a80a3009c138404b8eee0b72024c02704ae000474a8029004e00442b3800105c2006402a81ed008e00e413785cf09e2016c02487771306046c17a869b01790126005802701aa01140008095148a21dc01080c509561dc4113828a80431ddc000c02704ae009c4d98567004225bc04e84950ed632b40d781b903d2010c011826b04d20004330816700de012a010c00b004e03544d189b30ace012401082350d261254656876b034202fc4d540498092009c12b40498052002c48d8049008a01444aa80271366017c06d810101a625bc3ed876b148a089c43b84ab1355017e4aa891b00be015600c805480bf00a401382e11366246c01c805f12de37ac08d83530ed6027a02fc00b0052009c48d81ed02e226cc024804500a218846d2876b0a4a089c4d540558052009c008856705c2032c050805b1a39009e3bd877513661dbc02f802680a300a4005891b0092268a00dc04d08861404103801b065501360a0802980521ddc026829f005101363bd8028808707a40dc82d6805300a402880428053002c028807700521c0c46c805500c2246c311804d12a90186005805100ee04d446c802900aa03a429a870312aa1dd408480cf0732000c0268013015200543a881cf0dc61bbc3788621030a1ee44d1825d132e013c03f80a5022222e406b40558016015448d862312aa07ec0334055803214d44aa8775019e03bc00980a9002a1d4407f837b0046023a028c00b0052236409a805f1366014406a8045010e268c11389ab00aa25bc030839f12aa002c0a288811532039c61383250106261a030c05102410156005814510ea08a421186210e062294063805480a304d4014806b00a1017e05480ad0ada02ac64f81af000207a4134806104d6017c037c1df030d01ae3ba89b3015202b403e80cc80a30a9c723402980161c0c46c80890052246c311805100ee27bc04c800b10ee295400e87030eea05ac29789b313461b4c058802f12aa0dec05140518016246c311870311b204d401389b30eea03541118087134626ac0378720804f007405480cd0ada06bc64f80010046036401380508053002c044801d11b201b401483f300ee14d4074806b07460dfc03c406b81d200743ba8ac3136620bc00981f7153201aa04cc1b302a901be43a88811532)) (q (ReplayFast.packedGroup 4 0x7a40a986bb05ea061a008c00b0012003400980a9002a001c3bd89550ea20dec2968017001e00141df803701ea004448d86230bb900460548013006e0054003801900da030c09280750196121c35d80b9012e07ac045829a801b002c0148009002e1c0c024877b002204ac18c801b131209bc3b881af001a1ddc497862305d207ec0c780c50a6209045848305045601744cd400d801200a40d7800d06a6036c07a809f0696065c109854b02bd006e014800b00120134008832d00921dec00b80c9000a1c0c3b88051003a0114082804b00b601043bb88c7139e24bc0628a150a62080425f84230b3a07c443a88770452295402a8c688023002c004802900921dec00b8011131209bc015800b00121dc4064870304a6006400f80450eee00bc01089cf1306031450a83030c4214c45ed8423175221d4440887f03da07d4103822915322054620877f0f3220ec00d808507e6155c0298024804300a42a381b709490076000802100d9005e0008009003a036c00b80130152001c00a877b0a5a25543a8837b032604340198035004a18642ee4017801600a4004801d01b601243bd8017008609bc3b8800d0eee24bc3118e77031e291401380c4801b00a400580090e0600341a9801f0a3a04140b7872110ea22040ca8a990eee30ac4cd402790ee) (q (ReplayFast.packedGroup 2 0x8c07f400380520044006801301520054003877b0ea2005c0078019000604ac18c8353026a006c0f281848007002c00480190022003400980a9002a001c3bd89550ea20dec00b800f12de0c0c3b7801b0592000c0c289ab0dc609740cd8029009e1524646820f0149006e00980a9002a1d4415280ff0046) (ReplayFast.packedGroup 1 0x2c0008009002e0014007800d0026001c00a877b12aa0044001891b034e188c0fd80570076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475757 : (runProg 6 (evenMask 217) (s2475757,get4 s2475757 0) p2475757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h96 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475757 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4131,Z878,Z878⟩,Z1732,Z2604⟩,⟨⟨Z285,Z3864,Z285,Z285⟩,Z1023,(R u110 (R u101 Z1933 101) 110),(R u120 Z2792 120)⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,Z1235,Z2201,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z649 u69 69),Z4045,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1503,(R u110 Z2373 110),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z911 u90 90),Z4153,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1765,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z331 71),Z3906,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1089,(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,Z1305,Z2228,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨(R u71 Z736 71),(R Z4066 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1534,Z2418,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,Z1840,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z368 71),Z3926,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z546,Z4007,Z546,Z546⟩,Z1379,Z2251,(R u121 Z3150 121)⟩,⟨⟨Z776,Z4086,Z776,Z776⟩,Z1591,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨Z178,Z3821,Z178,Z178⟩,(R Z996 u28 28),(R u37 (R Z1888 u5 5) 37),Z2748⟩,⟨⟨Z446,Z3951,Z446,Z446⟩,(R u71 Z1175 71),(R Z2141 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z594,(R Z4026 u90 90),Z594,Z594⟩,Z1471,(R u101 Z2313 101),(R Z3259 u128 128)⟩,⟨⟨(R u65 Z845 65),Z4108,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1659,(R Z2562 u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4135,Z882,Z882⟩,Z1751,Z2619⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,Z1038,(R u101 Z1937 101),Z2796⟩,⟨⟨(R Z489 u90 90),Z3973,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 Z1245 57),Z2214,(R u57 Z3013 57)⟩,⟨⟨(R Z675 u46 46),Z4052,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1507,(R u110 Z2378 110),Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z916 u90 90),Z4161,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1791,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z335 7),Z3913,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1104,(R Z2035 u56 56),Z2850⟩,⟨⟨Z520,Z3992,Z520,Z520⟩,(R Z1313 u58 58),(R u60 Z2233 60),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z745 71),(R Z4070 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1547 u90 90) u96 96),Z2432,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,Z1845,(R u37 Z2708 37)⟩,⟨⟨Z387,Z3936,Z387,Z387⟩,(R u7 Z1143 7),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z555,Z4011,Z555,Z555⟩,Z1389,Z2258,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z791,Z4090,Z791,Z791⟩,Z1597,(R u121 Z2519 121),Z3477⟩⟩,⟨⟨⟨Z183,Z3830,Z183,Z183⟩,Z1004,(R u101 Z1892 101),Z2770⟩,⟨⟨Z453,Z3955,Z453,Z453⟩,Z1193,(R u110 Z2150 110),(R u121 Z2939 121)⟩,⟨⟨Z598,(R Z4032 u90 90),Z598,Z598⟩,Z1487,(R u110 Z2358 110),Z3263⟩,⟨⟨(R u65 Z856 65),Z4114,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4141,Z889,Z889⟩,Z1755,Z2643⟩,⟨⟨(R u7 Z314 7),Z3895,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u101 Z1941 101),Z2804⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,(R u57 Z1253 57),Z2220,(R u121 Z3037 121)⟩,⟨⟨(R u110 Z696 110),Z4056,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1513,Z2383,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1817,Z2676⟩,⟨⟨(R u7 Z342 7),Z3917,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R u120 Z2053 120),(R u120 Z2891 120)⟩,⟨⟨Z526,Z3998,Z526,Z526⟩,Z1358,(R u60 Z2237 60),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z751 71),(R Z4074 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1554,(R u110 Z2463 110),Z3425⟩⟩,⟨⟨⟨Z157,Z3786,Z157,Z157⟩,Z969,Z1857,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z415 65),Z3940,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R Z572 u28 28),(R Z4017 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1393,Z2267,(R Z3206 u128 128)⟩,⟨⟨Z802,Z4100,Z802,Z802⟩,(R Z1604 u96 96),(R u121 Z2532 121),Z3505⟩⟩,⟨⟨⟨Z187,Z3841,Z187,Z187⟩,Z1009,(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨⟨Z457,Z3961,Z457,Z457⟩,Z1209,Z2167,(R u121 Z2943 121)⟩,⟨⟨(R Z621 u5 5),Z4037,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1495,(R u110 Z2365 110),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z866,Z4118,Z866,Z866⟩,(R u101 (R u65 Z1704 65) 101),Z2587,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3660,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,Z4147,Z902,Z902⟩,Z1760,Z2647⟩,⟨⟨(R u71 Z321 71),Z3900,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,(R u121 Z1277 121),Z2224,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z716 7),Z4060,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1517,Z2411,Z3351⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,Z935,Z1828,Z2683⟩,⟨⟨(R u71 Z364 71),Z3922,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1126,(R u120 Z2057 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z538,(R Z4002 u96 96),Z538,Z538⟩,(R Z1365 u28 28),Z2241,(R u121 Z3142 121)⟩,⟨⟨Z770,Z4080,Z770,Z770⟩,Z1564,(R Z2486 u128 128),Z3433⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,Z989,Z1868,(R u101 Z2738 101)⟩,⟨⟨Z436,(R Z3945 u96 96),Z436,Z436⟩,(R u71 Z1169 71),Z2126,(R u121 Z2931 121)⟩,⟨⟨Z577,(R Z4022 u90 90),Z577,Z577⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u110 (R u101 Z2304 101) 110),Z3251⟩,⟨⟨(R u1 Z814 1),Z4104,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u64 Z1615 64),Z2547,Z3515⟩⟩,⟨⟨⟨Z264,Z3860,Z264,Z264⟩,Z1019,(R u37 Z1908 37),Z2786⟩,⟨⟨Z467,(R Z3965 u96 96),Z467,Z467⟩,(R u120 Z1221 120),Z2191,(R u121 Z2978 121)⟩,⟨⟨Z635,Z4041,Z635,Z635⟩,Z1499,(R u110 Z2369 110),(R u64 Z3280 64)⟩,⟨⟨Z873,Z4123,Z873,Z873⟩,Z1726,Z2591,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z4132,Z879,Z879⟩,Z1734,Z2615⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,Z1025,(R u101 Z1934 101),(R u120 Z2793 120)⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,(R u57 Z1239 57),Z2203,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z651 u69 69),Z4048,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1504,(R u110 Z2374 110),Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z912 u90 90),Z4156,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1773,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z332 71),Z3908,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1098,Z2011,Z2843⟩,⟨⟨Z514,Z3989,Z514,Z514⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2229 60),Z3105⟩,⟨⟨(R u71 Z739 71),(R Z4067 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1535,Z2420,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,Z1842,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z369 71),Z3928,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨Z547,Z4008,Z547,Z547⟩,Z1381,Z2253,Z3158⟩,⟨⟨Z777,Z4087,Z777,Z777⟩,Z1592,(R u57 Z2499 57),Z3452⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,Z1000,(R u101 Z1889 101),Z2753⟩,⟨⟨Z447,Z3952,Z447,Z447⟩,Z1182,(R (R Z2142 u46 46) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z595,(R Z4027 u90 90),Z595,Z595⟩,Z1474,(R u101 Z2316 101),(R Z3260 u128 128)⟩,⟨⟨(R u65 Z847 65),Z4109,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4138,Z883,Z883⟩,Z1752,Z2620⟩,⟨⟨(R Z295 u69 69),Z3876,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1051,(R u101 Z1938 101),Z2797⟩,⟨⟨(R Z490 u90 90),Z3974,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 Z1248 57),Z2217,(R u57 Z3014 57)⟩,⟨⟨(R Z678 u46 46),Z4053,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1509,(R u110 Z2380 110),Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z4167,Z917,Z917⟩,Z1799,Z2663⟩,⟨⟨(R u7 Z339 7),Z3914,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1107,(R u120 Z2049 120),Z2858⟩,⟨⟨Z522,Z3993,Z522,Z522⟩,(R (R Z1314 u28 28) u58 58),Z2234,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z746 71),(R Z4071 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1549 u90 90) u96 96),Z2434,Z3390⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,Z961,Z1849,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z389 1),Z3937,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R Z569 u28 28),Z4012,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1390,Z2260,(R u110 Z3201 110)⟩,⟨⟨Z795,Z4092,Z795,Z795⟩,Z1598,(R u121 Z2523 121),Z3488⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,Z1005,(R u101 Z1895 101),Z2771⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,Z1194,Z2152,(R u121 Z2940 121)⟩,⟨⟨Z602,(R Z4033 u90 90),Z602,Z602⟩,Z1489,(R u110 Z2359 110),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z859,Z4115,Z859,Z859⟩,(R u101 (R u65 Z1692 65) 101),Z2573,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,Z4142,Z891,Z891⟩,Z1757,Z2644⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3896,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z494,Z3980,Z494,Z494⟩,(R u57 Z1254 57),Z2221,(R u121 Z3038 121)⟩,⟨⟨(R u110 Z697 110),Z4057,(R u110 Z697 110),(R u110 Z697 110)⟩,Z1514,Z2389,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,Z1818,Z2677⟩,⟨⟨(R u7 Z343 7),Z3919,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,(R u120 Z2054 120),(R u120 Z2892 120)⟩,⟨⟨Z529,(R Z3999 u90 90),Z529,Z529⟩,(R Z1362 u28 28),Z2238,(R u121 Z3136 121)⟩,⟨⟨Z758,(R Z4077 u96 96),Z758,Z758⟩,Z1558,(R u110 Z2465 110),Z3427⟩⟩,⟨⟨⟨Z158,Z3789,Z158,Z158⟩,Z970,Z1865,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z418 65),(R Z3942 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),Z2112,(R u57 Z2928 57)⟩,⟨⟨Z573,(R Z4018 u90 90),Z573,Z573⟩,Z1428,(R Z2270 u124 124),Z3211⟩,⟨⟨(R Z807 u96 96),Z4101,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1608,Z2537,Z3508⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,Z1012,(R u101 Z1901 101),(R u120 Z2781 120)⟩,⟨⟨Z458,(R Z3962 u90 90),Z458,Z458⟩,(R u120 Z1212 120),Z2170,(R u121 Z2944 121)⟩,⟨⟨Z626,Z4038,Z626,Z626⟩,Z1496,(R u110 Z2366 110),(R u64 Z3274 64)⟩,⟨⟨Z868,Z4119,Z868,Z868⟩,Z1712,Z2588,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z903,Z4148,Z903,Z903⟩,Z1761,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z327 71),Z3902,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z500,(R Z3984 u96 96),Z500,Z500⟩,(R u121 Z1279 121),Z2225,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u7 Z722 7),Z4063,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1518,Z2412,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,Z1833,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z365 71),Z3923,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1127,Z2059,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z540,Z4004,Z540,Z540⟩,(R Z1366 u28 28),(R u60 Z2242 60),(R u121 Z3143 121)⟩,⟨⟨Z771,Z4081,Z771,Z771⟩,Z1577,Z2488,Z3434⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,(R Z992 u28 28),Z1869,(R u101 Z2742 101)⟩,⟨⟨Z440,Z3947,Z440,Z440⟩,(R u71 Z1171 71),Z2132,(R u121 Z2932 121)⟩,⟨⟨Z581,(R Z4023 u90 90),Z581,Z581⟩,Z1447,(R u110 (R u101 Z2307 101) 110),Z3253⟩,⟨⟨Z833,Z4105,Z833,Z833⟩,(R u64 Z1616 64),Z2548,Z3530⟩⟩,⟨⟨⟨Z267,Z3861,Z267,Z267⟩,Z1020,(R u37 Z1911 37),Z2788⟩,⟨⟨Z470,Z3966,Z470,Z470⟩,(R u120 Z1224 120),Z2193,(R u121 Z2980 121)⟩,⟨⟨Z637,Z4042,Z637,Z637⟩,Z1500,(R u110 Z2370 110),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z875,Z4128,Z875,Z875⟩,Z1727,Z2592,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4133,Z880,Z880⟩,Z1737,Z2616⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,Z1028,(R u101 Z1935 101),(R u120 Z2794 120)⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,(R u57 Z1242 57),Z2207,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z652,Z4049,Z652,Z652⟩,Z1505,(R u110 Z2375 110),Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u90 90),Z4157,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1787,Z2657⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3909 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1102,Z2022,Z2845⟩,⟨⟨Z515,Z3990,Z515,Z515⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2231 60),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z740 71),(R Z4068 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1536,Z2427,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,Z1843,Z2700⟩,⟨⟨(R u71 Z370 71),Z3930,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨Z548,Z4009,Z548,Z548⟩,Z1384,Z2254,(R u64 Z3160 64)⟩,⟨⟨Z785,Z4088,Z785,Z785⟩,Z1594,(R u57 Z2503 57),Z3456⟩⟩,⟨⟨⟨Z181,Z3824,Z181,Z181⟩,Z1001,(R u101 Z1890 101),Z2758⟩,⟨⟨Z450,Z3953,Z450,Z450⟩,Z1183,(R (R Z2143 u46 46) u58 58),(R u121 Z2937 121)⟩,⟨⟨Z596,(R Z4028 u90 90),Z596,Z596⟩,Z1475,(R u101 Z2317 101),(R Z3261 u128 128)⟩,⟨⟨(R u65 Z849 65),Z4112,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4139,Z884,Z884⟩,Z1753,Z2641⟩,⟨⟨(R Z298 u69 69),Z3877,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1054,(R u110 (R u101 Z1939 101) 110),Z2798⟩,⟨⟨(R Z491 u90 90),Z3975,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z1250 57),Z2218,(R u57 Z3015 57)⟩,⟨⟨(R u110 Z682 110),Z4054,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1511,(R u110 Z2381 110),Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,Z919,Z1813,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z340 7),Z3915,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1113,(R u120 Z2051 120),(R u120 Z2886 120)⟩,⟨⟨Z523,Z3994,Z523,Z523⟩,Z1341,(R u60 Z2235 60),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z748 71),(R Z4072 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1552 u90 90) u96 96),Z2435,Z3408⟩⟩,⟨⟨⟨Z155,Z3783,Z155,Z155⟩,Z964,Z1852,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z398 1),Z3938,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1149 7),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R Z570 u28 28),Z4015,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1391,Z2262,Z3202⟩,⟨⟨Z797,Z4094,Z797,Z797⟩,(R Z1600 u96 96),(R u121 Z2525 121),Z3500⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,Z1007,(R u101 Z1896 101),Z2772⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,Z1199,(R u110 Z2161 110),(R u121 Z2941 121)⟩,⟨⟨Z605,Z4034,Z605,Z605⟩,Z1490,(R u110 Z2361 110),(R u64 Z3268 64)⟩,⟨⟨Z864,Z4116,Z864,Z864⟩,(R u101 (R u65 Z1698 65) 101),Z2577,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4145,Z894,Z894⟩,Z1758,Z2645⟩,⟨⟨(R u71 Z319 71),Z3897,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z496,(R Z3981 u90 90),Z496,Z496⟩,(R u121 Z1274 121),Z2222,(R u121 Z3039 121)⟩,⟨⟨Z699,Z4058,Z699,Z699⟩,Z1515,Z2406,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1820,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z344 7),Z3920,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,Z2055,(R u120 Z2895 120)⟩,⟨⟨Z531,Z4000,Z531,Z531⟩,(R Z1363 u28 28),(R u60 Z2239 60),(R u121 Z3137 121)⟩,⟨⟨Z759,(R Z4078 u96 96),Z759,Z759⟩,Z1559,(R u110 Z2472 110),Z3430⟩⟩,⟨⟨⟨Z159,Z3792,Z159,Z159⟩,Z973,Z1866,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z421 65),Z3943,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1165 71),Z2117,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z574,(R (R Z4019 u90 90) u96 96),Z574,Z574⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z2275 u124 124),(R u64 Z3213 64)⟩,⟨⟨(R Z810 u96 96),Z4102,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u64 Z1610 64),Z2541,Z3509⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,Z1017,(R u101 (R Z1904 u69 69) 101),(R u120 Z2783 120)⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,(R u120 Z1215 120),Z2174,(R u121 Z2945 121)⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,Z1497,(R u110 Z2367 110),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z869,Z4120,Z869,Z869⟩,Z1723,Z2589,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z4151,Z906,Z906⟩,Z1762,Z2650⟩,⟨⟨(R u71 Z328 71),(R Z3904 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,(R u121 Z1280 121),(R u60 Z2226 60),(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨(R u7 Z723 7),Z4064,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1519,Z2414,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,Z1834,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z366 71),Z3924,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1128,Z2064,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z541,Z4005,Z541,Z541⟩,Z1368,(R u60 Z2243 60),(R u121 Z3144 121)⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,Z1579,(R u57 Z2490 57),Z3437⟩⟩,⟨⟨⟨Z163,Z3818,Z163,Z163⟩,(R Z994 u28 28),Z1870,(R u101 Z2745 101)⟩,⟨⟨Z443,Z3948,Z443,Z443⟩,(R u71 Z1172 71),(R (R Z2138 u46 46) u58 58),(R u121 Z2933 121)⟩,⟨⟨Z587,(R Z4024 u90 90),Z587,Z587⟩,Z1468,(R u110 (R u101 Z2310 101) 110),Z3257⟩,⟨⟨(R u65 Z840 65),Z4106,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u64 Z1622 64),Z2553,Z3531⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3862,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1021,(R u37 Z1912 37),(R u120 Z2790 120)⟩,⟨⟨Z473,Z3967,Z473,Z473⟩,(R u120 Z1227 120),Z2194,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z644,Z4043,Z644,Z644⟩,Z1501,(R u110 Z2371 110),Z3317⟩,⟨⟨Z876,Z4129,Z876,Z876⟩,Z1728,Z2593,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,Z4134,Z881,Z881⟩,Z1750,Z2618⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,Z1032,(R u110 (R u101 Z1936 101) 110),(R u120 Z2795 120)⟩,⟨⟨(R Z487 u90 90),Z3972,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 Z1244 57),Z2213,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z673,(R Z4050 u96 96),Z673,Z673⟩,Z1506,(R u110 Z2377 110),Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),Z4160,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1788,(R u60 Z2661 60)⟩,⟨⟨Z334,(R Z3910 u96 96),Z334,Z334⟩,Z1103,Z2029,Z2847⟩,⟨⟨Z519,Z3991,Z519,Z519⟩,(R (R Z1312 u28 28) u58 58),Z2232,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z742 71),(R Z4069 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1546,Z2430,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,Z1844,(R u37 Z2703 37)⟩,⟨⟨Z386,Z3935,Z386,Z386⟩,(R u7 Z1141 7),(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨Z550,Z4010,Z550,Z550⟩,Z1388,Z2256,(R u64 Z3173 64)⟩,⟨⟨Z788,Z4089,Z788,Z788⟩,Z1595,(R u121 Z2516 121),Z3458⟩⟩,⟨⟨⟨Z182,Z3825,Z182,Z182⟩,Z1003,(R u101 Z1891 101),Z2760⟩,⟨⟨Z452,Z3954,Z452,Z452⟩,Z1184,(R u110 Z2148 110),(R u121 Z2938 121)⟩,⟨⟨Z597,(R Z4029 u90 90),Z597,Z597⟩,Z1485,(R u110 Z2356 110),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z853 65),Z4113,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z4140,Z887,Z887⟩,Z1754,Z2642⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,(R u110 (R u101 Z1940 101) 110),Z2799⟩,⟨⟨(R Z492 u90 90),Z3978,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z1251 57),Z2219,(R u121 Z3036 121)⟩,⟨⟨(R u110 Z687 110),Z4055,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1512,Z2382,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1814,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z341 7),Z3916,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1120,Z2052,(R u120 Z2889 120)⟩,⟨⟨Z525,Z3997,Z525,Z525⟩,Z1355,Z2236,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z749 71),(R Z4073 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1553,(R u110 Z2462 110),Z3424⟩⟩,⟨⟨⟨Z156,Z3784,Z156,Z156⟩,Z966,Z1854,(R u37 Z2716 37)⟩,⟨⟨Z410,Z3939,Z410,Z410⟩,(R u71 Z1158 71),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R Z571 u28 28),Z4016,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1392,Z2264,(R u110 Z3204 110)⟩,⟨⟨Z799,Z4099,Z799,Z799⟩,(R Z1603 u96 96),(R u121 Z2529 121),Z3501⟩⟩,⟨⟨⟨Z186,Z3839,Z186,Z186⟩,Z1008,(R u101 Z1898 101),(R Z2777 u56 56)⟩,⟨⟨Z456,Z3960,Z456,Z456⟩,(R Z1206 u56 56),(R u110 Z2162 110),(R u121 Z2942 121)⟩,⟨⟨Z606,(R Z4035 u96 96),Z606,Z606⟩,Z1494,(R u110 Z2362 110),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z865,Z4117,Z865,Z865⟩,(R u101 (R u65 Z1703 65) 101),Z2583,Z3574⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨Z897,Z4146,Z897,Z897⟩,Z1759,Z2646⟩,⟨⟨(R u71 Z320 71),Z3898,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z497,Z3982,Z497,Z497⟩,(R u121 Z1276 121),Z2223,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z713 7),Z4059,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1516,Z2409,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z1822,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z362 71),Z3921,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,(R u120 Z2056 120),(R u120 Z2898 120)⟩,⟨⟨Z535,Z4001,Z535,Z535⟩,(R Z1364 u28 28),(R u60 Z2240 60),(R u121 Z3138 121)⟩,⟨⟨Z764,Z4079,Z764,Z764⟩,Z1560,(R u110 Z2474 110),Z3432⟩⟩,⟨⟨⟨Z160,Z3810,Z160,Z160⟩,Z980,Z1867,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z3944,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2119,(R u121 Z2930 121)⟩,⟨⟨Z576,(R Z4021 u90 90),Z576,Z576⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2276,(R u64 Z3215 64)⟩,⟨⟨Z811,Z4103,Z811,Z811⟩,Z1614,Z2544,Z3512⟩⟩,⟨⟨⟨Z261,Z3859,Z261,Z261⟩,Z1018,Z1905,Z2784⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,Z1220,Z2179,(R u121 Z2977 121)⟩,⟨⟨Z631,Z4040,Z631,Z631⟩,Z1498,(R u110 Z2368 110),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z871,Z4121,Z871,Z871⟩,Z1724,Z2590,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z4152,Z909,Z909⟩,Z1763,Z2651⟩,⟨⟨(R u71 Z330 71),Z3905,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1088,(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z509,Z3987,Z509,Z509⟩,(R Z1282 u90 90),Z2227,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R u7 Z725 7),(R Z4065 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1520,Z2415,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,Z1839,Z2689⟩,⟨⟨(R u71 Z367 71),Z3925,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1132 7),(R u57 Z2067 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z545,Z4006,Z545,Z545⟩,Z1378,Z2250,(R u121 Z3149 121)⟩,⟨⟨Z775,Z4085,Z775,Z775⟩,Z1590,(R u57 Z2493 57),Z3439⟩⟩,⟨⟨⟨Z164,Z3820,Z164,Z164⟩,(R Z995 u28 28),(R u37 Z1873 37),(R u101 Z2746 101)⟩,⟨⟨Z444,Z3949,Z444,Z444⟩,(R u71 Z1174 71),(R (R Z2140 u46 46) u58 58),(R u121 Z2934 121)⟩,⟨⟨Z593,(R Z4025 u90 90),Z593,Z593⟩,Z1469,(R u110 (R u101 Z2311 101) 110),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z843 65),Z4107,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1627 u28 28),Z2557,Z3550⟩⟩,⟨⟨⟨Z284,Z3863,Z284,Z284⟩,Z1022,(R u101 Z1932 101),(R u120 Z2791 120)⟩,⟨⟨Z477,Z3968,Z477,Z477⟩,(R Z1229 u96 96),Z2195,Z2999⟩,⟨⟨(R Z647 u69 69),Z4044,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1502,(R u110 Z2372 110),Z3319⟩,⟨⟨Z877,Z4130,Z877,Z877⟩,Z1729,Z2594,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475757 ok2475757)
