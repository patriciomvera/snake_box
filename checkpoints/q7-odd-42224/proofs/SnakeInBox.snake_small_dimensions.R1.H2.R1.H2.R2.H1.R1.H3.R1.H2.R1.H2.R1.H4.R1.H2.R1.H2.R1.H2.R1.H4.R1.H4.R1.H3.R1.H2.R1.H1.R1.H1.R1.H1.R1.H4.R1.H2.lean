import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2475657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 14362001460) (lf 106113677893777) (lf 106113677893777)) (lf 68723570810925) (lf 9371950412022486253726)) (node (node (lf 95118293082253) (lf 3522869) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920688686960707141640) (lf 15302516836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12953526449) (lf 1908841)) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 15906480269) (lf 16040911023)) (node (node (lf 88521223397525) (lf 100065759117336) (lf 88521223397525) (lf 88521223397525)) (lf 30239992635415) (lf 5973385241) (lf 7919698008))) (node (node (node (lf 872488965) (lf 3162391) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 15101305049)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 138552827412566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13758931077) (lf 7449976939)) (node (node (lf 118209782161559) (lf 3391869) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 6936696433977169445004) (lf 10469408796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076653869361651826838) (lf 14832853147) (lf 16980599019))) (node (node (node (lf 13221601413) (lf 3490077) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 59930430971973)) (node (node (lf 82209907429036952849055752) (lf 3178833) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 1044953874766020744) (lf 68726792429645)) (node (node (lf 101715631349911) (lf 11275395112) (lf 101715631349911) (lf 101715631349911)) (lf 97318390276241) (lf 48933972369429) (lf 2007219)) (node (node (lf 10805829787) (lf 102265856147496) (lf 10805829787) (lf 10805829787)) (lf 94905178124557991190806554) (lf 68725718556749) (lf 9335178535360133824700))) (node (node (node (lf 22541129293829) (lf 3260715) (lf 22541129293829) (lf 22541129293829)) (node (lf 100616656707747) (lf 15033983072) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548590) (lf 1892455)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (lf 130303739125925) (lf 1053962173398220994) (lf 16980484301)) (node (node (lf 87421711769747) (lf 14362001415) (lf 87421711769747) (lf 87421711769747)) (lf 3691405347) (lf 135804653068487) (lf 974951)) (node (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 1826911) (lf 17114603713)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 16912449588) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 53332555800609)) (node (node (lf 774704907479523460) (lf 3473719) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716168335525) (lf 16913129596) (lf 101716168335525) (lf 101716168335525)) (lf 581699) (lf 7047258153)) (node (node (lf 85771907383428) (lf 3285391) (lf 85771907383428) (lf 85771907383428)) (lf 7449600047) (lf 778319) (lf 140203773485231)) (node (node (lf 103914386186389) (lf 13087473688) (lf 103914386186389) (lf 103914386186389)) (lf 11437512784544503578662) (lf 14564384921) (lf 852056))) (node (node (node (lf 2483134469) (lf 3326231) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 12482797626) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 6913040483)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 138553498501216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 7449960491)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416605737) (lf 15101206673) (lf 974899)) (node (node (lf 8117414155484147122316) (lf 13087506460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101717107875993) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 7231862348606289805445) (lf 3293473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284316102818) (lf 117660629778496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691372719) (lf 13134550210374361710628)) (node (node (lf 11879587985) (lf 3227987) (lf 11879587985) (lf 11879587985)) (lf 26941055131685) (lf 745539) (lf 13429788191944845590604)) (node (node (lf 6789122479188201341064) (lf 1105972) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11879686289) (lf 12544200349672429731908) (lf 2023603)) (node (node (lf 10671579287) (lf 11274936360) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 105180088500219139439820828) (lf 14093884496544902398014))) (node (node (node (lf 92918464454789) (lf 3440941) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875314855) (lf 15436636262) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 108203214782563847118798918)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (lf 97318390243469) (lf 7315497029) (lf 139104127590573)) (node (node (lf 120409073885339) (lf 15301640199) (lf 120409073885339) (lf 120409073885339)) (lf 12282388627) (lf 8191327264458147414166) (lf 8523800663)) (node (node (lf 35736342700049) (lf 123156845821996) (lf 35736342700049) (lf 35736342700049)) (lf 33539064504365) (lf 69825364451415) (lf 1843393)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 12214362166) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 12986944728738332016672)) (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 15033172052) (lf 101716168335497) (lf 101716168335497)) (lf 1630403) (lf 1908967)) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040468655) (lf 1827023) (lf 1958121)) (node (node (lf 121508719730843) (lf 117657945423896) (lf 121508719730843) (lf 121508719730843)) (lf 101717107957927) (lf 6241869907) (lf 8389615707))) (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 12482936890) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 15772459235)) (node (node (lf 2214731789) (lf 3260743) (lf 2214731789) (lf 2214731789)) (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (lf 13356277897) (lf 15906726059)) (node (node (lf 48930482233367) (lf 3408255) (lf 48930482233367) (lf 48930482233367)) (lf 11215841098488869093392) (lf 5839167571) (lf 811091)) (node (node (lf 2214846487) (lf 123155772080156) (lf 2214846487) (lf 2214846487)) (lf 105565532782744) (lf 68725987057755) (lf 2072701))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 134706081079493)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (lf 59926672416805) (lf 1679555) (lf 16980484331)) (node (node (lf 7969822190145161576584) (lf 12483354682) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953460881) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 138001260044443) (lf 139103322218701) (lf 17114718399))) (node (node (node (lf 11342520453) (lf 3244337) (lf 11342520453) (lf 11342520453)) (node (lf 6715398561535624495238) (lf 17047249022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779502624) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (lf 8707655931444491223180) (lf 14832771277) (lf 1957999)) (node (node (lf 51129505521691) (lf 16912449543) (lf 51129505521691) (lf 51129505521691)) (lf 29140480991253) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 88521357631641) (lf 139649520484396) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860061) (lf 123710025195679) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 12214501430) (lf 11476967587) (lf 11476967587)) (lf 139100905906333) (lf 123710025212065)) (node (node (lf 385055) (lf 3277119) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 17046683732) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953868503918561476612) (lf 15638241449)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 1513254010252525584) (lf 1941713)) (node (node (lf 103914386137229) (lf 138548666662936) (lf 103914386137229) (lf 103914386137229)) (lf 7010591510958326464662) (lf 6107586587) (lf 8523833403))) (node (node (node (lf 11074084997) (lf 3375389) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 126456320278586) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 15772442787)) (node (node (lf 5435957257) (lf 3260747) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 1044953874766020804) (lf 9224444023324234498218)) (node (node (lf 10330573015638421454868) (lf 10200743943) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751783081) (lf 14698602707) (lf 2023669)) (node (node (lf 4228112411) (lf 139648446742556) (lf 4228112411) (lf 4228112411)) (lf 67623924883483) (lf 68725987057749) (lf 1711436586065559612))) (node (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 1597524) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 8707908163813707907236)) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 103915728511147) (lf 1925327) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 1105999) (lf 50031738724379) (lf 50031738724379)) (lf 3959857203) (lf 65427317907479) (lf 16980549861)) (node (node (lf 35736342749213) (lf 139649252048936) (lf 35736342749213) (lf 35736342749213)) (lf 9224227824150619963546) (lf 1135030266232520908) (lf 17114833121))) (node (node (node (lf 11342651529) (lf 3391797) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 14362992726) (lf 1384489) (lf 1384489)) (lf 1441187619047604256) (lf 8781695141208057757862)) (node (node (lf 29139004465157) (lf 3424613) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 15906480325) (lf 16040943847)) (node (node (lf 85837127537679366701088780) (lf 85772107743256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1387137825643986964) (lf 6510288983) (lf 16577781975)) (node (node (lf 123705863954585) (lf 1597492) (lf 123705863954585) (lf 123705863954585)) (lf 35738221912093) (lf 140202699612375) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 15033172020) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810909) (lf 1843297)) (node (node (lf 95118293049477) (lf 3359031) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940892388331929636) (lf 15435874383) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12953526433) (lf 7047274597)) (node (node (lf 86321931657363) (lf 3178861) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 8707854109071898083468) (lf 17114718383)) (node (node (lf 88521223397517) (lf 102264782405656) (lf 88521223397517) (lf 88521223397517)) (lf 34638307581975) (lf 6510288921) (lf 966760))) (node (node (node (lf 1409359877) (lf 3211543) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 15101305041)) (node (node (lf 1695889) (lf 3506497) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369543813) (lf 7315742819)) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (lf 26941189365801) (lf 123709085556881) (lf 1007735)) (node (node (lf 8117288054694580748428) (lf 100066027552796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9076653868811560468630) (lf 14967070931) (lf 16980599003))) (node (node (node (lf 11074183301) (lf 3522845) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130181) (lf 12885549120) (lf 125905424130181) (lf 125905424130181)) (lf 106115691405487) (lf 59930430971941)) (node (node (lf 10805715085) (lf 3211601) (lf 10805715085) (lf 10805715085)) (lf 1053944579064430763) (lf 1044953874766004360) (lf 68726792429613)) (node (node (lf 101715094462601) (lf 11543085063) (lf 101715094462601) (lf 101715094462601)) (lf 11879686313) (lf 51133264076869) (lf 2056439)) (node (node (lf 10805829783) (lf 105564391079976) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 51132995575837) (lf 2089087))) (node (node (node (lf 9739988966106397196292) (lf 3309867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127004935774371) (lf 15301640259) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548574) (lf 61029942616163)) (node (node (lf 7748434236364146507923) (lf 3244383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915460059277) (lf 1679437) (lf 16980484269)) (node (node (lf 102815008792731) (lf 14362402902) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 122609976533143) (lf 974935)) (node (node (lf 35736342732817) (lf 13892943916) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026797) (lf 69825498701915) (lf 2072801)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 17046683700) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472891) (lf 53332287299617)) (node (node (lf 918820095555379332) (lf 3522871) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104447402149) (lf 17046683727) (lf 128104447402149) (lf 128104447402149)) (lf 680003) (lf 15638257893)) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (lf 11879702699) (lf 909391) (lf 140203773452463)) (node (node (lf 121506572230805) (lf 10201194520) (lf 121506572230805) (lf 121506572230805)) (lf 11437512784544503578646) (lf 15101272217) (lf 2056315))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 13087752250) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 7181475939)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 139653010145376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027664488512300269574) (lf 7181459499)) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 26941055115281) (lf 1712273) (lf 1007715)) (node (node (lf 8117414157133615890572) (lf 13892812828) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288604825) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (node (lf 1026913085091496068) (lf 123158187999296) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115691372703) (lf 13134568224772871192612)) (node (node (lf 14027071633) (lf 3342675) (lf 14027071633) (lf 14027071633)) (lf 59926672416811) (lf 876635) (lf 13429720636300764741676)) (node (node (lf 7969714099905612644488) (lf 12214255623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751733905) (lf 12544200349672429731860) (lf 2056419)) (node (node (lf 12819095707) (lf 13892911144) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 105181121517887267174711324) (lf 14093884496544365527102))) (node (node (node (lf 9731907717) (lf 3457325) (lf 9731907717) (lf 9731907717)) (node (lf 127005338427555) (lf 16912449603) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 108203214755541699262988326)) (node (node (lf 29139004465171) (lf 3375457) (lf 29139004465171) (lf 29139004465171)) (lf 130303739076749) (lf 7315628109) (lf 130307497500845)) (node (node (lf 102815008776339) (lf 15301927012) (lf 102815008776339) (lf 102815008776339)) (lf 12550824099) (lf 9076798002144061571222) (lf 8523800631)) (node (node (lf 53330676293657) (lf 125355869110316) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 69825364418591) (lf 139654889996480)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 13087719478) (lf 2886000675) (lf 2886000675)) (lf 106115557073053) (lf 12986944727638820388896)) (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 15301640276) (lf 128105521160359) (lf 128105521160359)) (lf 1728707) (lf 15638257833)) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11745452199) (lf 1958095) (lf 1958097)) (node (node (lf 88521223348365) (lf 123155503644696) (lf 88521223348365) (lf 88521223348365)) (lf 105015642841255) (lf 6241869851) (lf 8389615675))) (node (node (node (lf 78582687194285503361908741) (lf 3244315) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 29140078338053) (lf 117660227125306) (lf 29140078338053) (lf 29140078338053)) (lf 69823216705591) (lf 15369789603)) (node (node (lf 3288473613) (lf 3162443) (lf 3288473613) (lf 3288473613)) (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 14027382921) (lf 16040943843)) (node (node (lf 48929945346057) (lf 3441023) (lf 48929945346057) (lf 48929945346057)) (lf 97318524526761) (lf 6107603027) (lf 811059)) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 68725718605909) (lf 68727732019293))) (node (node (node (lf 581639) (lf 3326247) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 139650862661696) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 130307497435301)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (lf 90671650296583557193433100) (lf 1794253) (lf 15906726061)) (node (node (lf 7969822190145161560200) (lf 12885426183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7084346957107568115856) (lf 1761367) (lf 1859763)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 123709890863261) (lf 17114587327))) (node (node (node (lf 92919001391241) (lf 3260721) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 688207) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441187619047702576) (lf 135805189808295)) (node (node (lf 29138736029701) (lf 3514795) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488486540) (lf 15906513101) (lf 69826438324327)) (node (node (lf 51129237069837) (lf 16912539772) (lf 51129237069837) (lf 51129237069837)) (lf 11363464594523139899412) (lf 1777753) (lf 17114783975)) (node (node (lf 106113677910173) (lf 12214255668) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 140202833862871) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 117659958689846) (lf 12013838499) (lf 12013838499)) (lf 1135012671898730652) (lf 15101321433)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 123159664394326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953940561512599404548) (lf 15638241449)) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 15101206733) (lf 1941681)) (node (node (lf 121506572181645) (lf 139648178307096) (lf 121506572181645) (lf 121506572181645)) (lf 9076653869361651925158) (lf 14967087323) (lf 8255266875))) (node (node (node (lf 13221568645) (lf 3391773) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130211) (lf 138550948364346) (lf 125905424130211) (lf 125905424130211)) (lf 96111964126363120197550110) (lf 1876069)) (node (node (lf 3288604689) (lf 3293515) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 972891882010476680) (lf 1941613)) (node (node (lf 10330573015638421454856) (lf 10201653272) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11879702697) (lf 14430134419) (lf 2056437)) (node (node (lf 6375596059) (lf 94569274638376) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 53332555767837) (lf 14020088513050138345532))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 14362001475) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866527) (lf 9003056068993060733092)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 97318390292621) (lf 1794243) (lf 16980484325)) (node (node (lf 10404224882845128286226) (lf 1695879) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3557187619) (lf 103367511432038939215151174) (lf 16913440996)) (node (node (lf 53328528793629) (lf 11543150636) (lf 53328528793629) (lf 53328528793629)) (lf 9224218816401005428890) (lf 1135030266232520860) (lf 17114833089))) (node (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 15033172047) (lf 26940786663461) (lf 26940786663461)) (lf 1441187618913386528) (lf 9076843046387410583718)) (node (node (lf 46731190509573) (lf 3457381) (lf 46731190509573) (lf 46731190509573)) (lf 3288719403) (lf 13758931085) (lf 17114718443)) (node (node (lf 85837127663781805736280084) (lf 92369177608216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11363464594523139899412) (lf 5973401625) (lf 16577781943)) (node (node (lf 88521223381137) (lf 647220) (lf 88521223381137) (lf 88521223381137)) (lf 68723839311917) (lf 140202699579551) (lf 3293443))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 106113677861009) (lf 15301640244) (lf 106113677861009) (lf 106113677861009)) (lf 95509714816837451367415836) (lf 53332690051161)) (node (node (lf 112710479093893) (lf 3408183) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940888539839889416) (lf 15436734566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7121298999747529801888) (lf 57731273498665)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (lf 7449468971) (lf 663631) (lf 140203773485287)) (node (node (lf 121506840682651) (lf 105563317338136) (lf 121506840682651) (lf 121506840682651)) (lf 65424633159703) (lf 15101272279) (lf 966744))) (node (node (node (lf 2483101701) (lf 3227927) (lf 2483101701) (lf 2483101701)) (node (lf 29139809902627) (lf 139650191573046) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 125907840311429) (lf 7315742763)) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 14027432081) (lf 974947)) (node (node (lf 8117414157133615939732) (lf 102265050841116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719529) (lf 14967070875) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3178785) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 13893107776) (lf 125905692565637) (lf 125905692565637)) (lf 106115691405471) (lf 57731139018789)) (node (node (lf 10805715081) (lf 3244369) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 745549) (lf 59930162339885)) (node (node (lf 88520954912905) (lf 11543830572) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766673) (lf 51133264076821) (lf 2023651)) (node (node (lf 12819112095) (lf 11274838056) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 68725718556701) (lf 14093884496544902529118))) (node (node (node (lf 9740061023700435124228) (lf 3375405) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 15302418532) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 57731273482279)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (lf 130303739125901) (lf 5436448837) (lf 15906480301)) (node (node (lf 102814874558611) (lf 15033171975) (lf 102814874558611) (lf 102814874558611)) (lf 12550856883) (lf 135804116066455) (lf 974903)) (node (node (lf 53328528777233) (lf 11543412780) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026781) (lf 69825498701911) (lf 2072769)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (lf 103916399599773) (lf 12986944728738600517712)) (node (node (lf 918828891648401540) (lf 3359035) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716705222823) (lf 17047347326) (lf 101716705222823) (lf 101716705222823)) (lf 811075) (lf 15638257893)) (node (node (lf 30238247673875) (lf 3342703) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 1712335) (lf 9372022478413690945710)) (node (node (lf 103914386186381) (lf 13892780056) (lf 103914386186381) (lf 103914386186381)) (lf 11437512780695877238806) (lf 1794139) (lf 8523849851))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 12482895930) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318601250) (lf 126459138850916) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15503909063) (lf 16040960235)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 35737416605713) (lf 15101206673) (lf 1007699)) (node (node (lf 1302559) (lf 10469670940) (lf 1302559) (lf 1302559)) (lf 105565532897448) (lf 1810525) (lf 16846250171))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200686117047) (lf 130307497681093)) (node (node (lf 14027202705) (lf 3375445) (lf 14027202705) (lf 14027202705)) (lf 59926403964965) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 7969822190145161576596) (lf 12214919222) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953460905) (lf 12544182333624451366932) (lf 2056403)) (node (node (lf 14966579355) (lf 11274977320) (lf 14966579355) (lf 14966579355)) (lf 138001528610971) (lf 123709890977949) (lf 14093884494345342271550))) (node (node (node (lf 92919001325701) (lf 3522861) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875298467) (lf 16913031292) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260913) (lf 108203214782563297027211302)) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (lf 6936768500368374268044) (lf 100344827939109294114897932) (lf 139104127393965)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824083) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 53330676293649) (lf 126455380754476) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 12214460470) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 123710025212113)) (node (node (lf 647185) (lf 3178813) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 15435874388) (lf 101716705222821) (lf 101716705222821)) (lf 1859779) (lf 15638257833)) (node (node (lf 84023517546408279781031942) (lf 3424627) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226795) (lf 1712209) (lf 1958065)) (node (node (lf 121506840682645) (lf 125354526933016) (lf 121506840682645) (lf 121506840682645)) (lf 100617327796375) (lf 6376087635) (lf 8523833451))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 15772475619)) (node (node (lf 2214731785) (lf 3195211) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 14564335813) (lf 16846282987)) (node (node (lf 48930482233365) (lf 3473791) (lf 48930482233365) (lf 48930482233365)) (lf 106114751783085) (lf 5704933395) (lf 679987)) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (lf 33539064422427) (lf 68725718605853) (lf 1711436586065690716))) (node (node (node (lf 1122439) (lf 3375401) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 1695939) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 9003074085041039229124)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307602444) (lf 1925325) (lf 139104127639781)) (node (node (lf 1269787) (lf 12886007872) (lf 1269787) (lf 1269787)) (lf 1466419) (lf 48934106587159) (lf 1728691)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029098) (lf 139103322218653) (lf 9408965512754617893054))) (node (node (node (lf 10268844169) (lf 3309873) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707362447494) (lf 1695828) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1441187619047702560) (lf 9076870068535266394310)) (node (node (lf 46730922074117) (lf 3375461) (lf 46730922074117) (lf 46730922074117)) (lf 8707709974640019669132) (lf 14027432077) (lf 69826438291503)) (node (node (lf 51131384569883) (lf 17046683655) (lf 51131384569883) (lf 51131384569883)) (lf 1387141674136125476) (lf 53332287348821) (lf 17114783959)) (node (node (lf 123705863954589) (lf 12482723892) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 123710025162911) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3490065) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 1135012671898615964) (lf 15101321425)) (node (node (lf 1187975) (lf 3375425) (lf 1187975) (lf 1187975)) (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953940565910645915652) (lf 1908905)) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 1712333) (lf 1908913)) (node (node (lf 121508719730837) (lf 92369446043676) (lf 121508719730837) (lf 121508719730837)) (lf 9076653869361651925142) (lf 14832853203) (lf 8255135803))) (node (node (node (lf 10000375941) (lf 3440925) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 96114251527134608588390430) (lf 59930430972003)) (node (node (lf 5436088337) (lf 3342667) (lf 5436088337) (lf 5436088337)) (lf 129205167055019) (lf 1044949476048404616) (lf 68726792478821)) (node (node (lf 10330573015638421438472) (lf 10470088732) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12953460911) (lf 14698569875) (lf 2007267)) (node (node (lf 4228112407) (lf 11274715176) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 1711436585126035516))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 9003074083391570215076)) (node (node (lf 12013707411) (lf 3244381) (lf 12013707411) (lf 12013707411)) (lf 103915460059301) (lf 1925315) (lf 15906676941)) (node (node (lf 10404368998033204142098) (lf 688135) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187603) (lf 103367511432038939215151126) (lf 2023543)) (node (node (lf 35736342749209) (lf 100067101294636) (lf 35736342749209) (lf 35736342749209)) (lf 9224227823600260169882) (lf 1135028616763637916) (lf 2089185))) (node (node (node (lf 86321394720901) (lf 3473717) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727649128487) (lf 15034081376) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421857) (lf 9076870068535266164902)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 15906611405) (lf 16040943791)) (node (node (lf 85837127663780156267462668) (lf 94568200896536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1387141674136010772) (lf 6510288981) (lf 16577650871)) (node (node (lf 106113677893785) (lf 1695796) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 8265145767599913156766) (lf 3326211))))) (node (node (node (node (node (lf 548869) (lf 3490053) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 15435874356) (lf 123705863905425) (lf 123705863905425)) (lf 106115557187757) (lf 53332690018337)) (node (node (lf 112711552966797) (lf 3424567) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824421) (lf 16912449615) (lf 97318121824421) (lf 97318121824421)) (lf 565315) (lf 7047274537)) (node (node (lf 83572884127876) (lf 3244399) (lf 83572884127876) (lf 83572884127876)) (lf 7449468967) (lf 647239) (lf 131407411994799)) (node (node (lf 86322065875085) (lf 10201096216) (lf 86322065875085) (lf 86322065875085)) (lf 11437260579116744491030) (lf 123709622509721) (lf 7919698008))) (node (node (node (lf 4630585349) (lf 3277079) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956091) (lf 1859683)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 126458870415456) (lf 58827831877675) (lf 58827831877675)) (lf 1026932878448541828) (lf 7449960547)) (node (node (lf 118209782210711) (lf 3473789) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622121) (lf 1843409) (lf 974931)) (node (node (lf 8117414157133615939724) (lf 105563585773596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719513) (lf 14698569883) (lf 17114816747))) (node (node (node (lf 13221798021) (lf 3277089) (lf 13221798021) (lf 13221798021)) (node (lf 774711505958748292) (lf 12885590080) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117051) (lf 13134568226422340206628)) (node (node (lf 11879456905) (lf 3195219) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 876621) (lf 68726792233005)) (node (node (lf 101715094446217) (lf 425991) (lf 101715094446217) (lf 101715094446217)) (lf 12953460909) (lf 48933972254741) (lf 2023635)) (node (node (lf 14966595743) (lf 13087604776) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 68725718491165) (lf 14093884496544902529086))) (node (node (node (lf 84122371432581) (lf 3391789) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338443943) (lf 15435874371) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 61029942616103)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 103915728511141) (lf 6241755205) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 15033491552) (lf 120407060603027) (lf 120407060603027)) (lf 12282388643) (lf 9076798002144061571270) (lf 8523800679)) (node (node (lf 53330676293661) (lf 117659287601196) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 69825498701855) (lf 16980385985)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 105565330604086) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 12986944728738600517664)) (node (node (lf 918828892453707908) (lf 3391803) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 14362001492) (lf 97318121824393) (lf 97318121824393)) (lf 1614019) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (lf 12819243183) (lf 1695943) (lf 1958125)) (node (node (lf 121506572230797) (lf 10201235480) (lf 121506572230797) (lf 121506572230797)) (lf 11437512784544503480342) (lf 6376104027) (lf 8389615723))) (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902597) (lf 13893058618) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956079) (lf 15504023779)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 138553766936676) (lf 96218878664867) (lf 96218878664867)) (lf 8486466157489704943750) (lf 15906726115)) (node (node (lf 48929945346069) (lf 3383707) (lf 48929945346069) (lf 48929945346069)) (lf 35737416572945) (lf 1728595) (lf 1007667)) (node (node (lf 2214846491) (lf 117658213859356) (lf 2214846491) (lf 2214846491)) (lf 105565532897432) (lf 53332555817045) (lf 16846119099))) (node (node (node (lf 188423) (lf 3260711) (lf 188423) (lf 188423)) (node (lf 1026915284316102788) (lf 126456722931776) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117039) (lf 125909316706469)) (node (node (lf 7674638256168252833928) (lf 3391829) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055082509) (lf 1695949) (lf 15906726117)) (node (node (lf 7969822186296669536392) (lf 12482723847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11879653521) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 139103053766813) (lf 17114718431))) (node (node (node (lf 10268778629) (lf 3178801) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 17046683715) (lf 127005875364007) (lf 127005875364007)) (lf 35738356162593) (lf 127008828350631)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 837769598262853778) (lf 9076798002144061472918) (lf 7986798647)) (node (node (lf 87046200935750735069642768) (lf 138550008840236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064438813) (lf 123710025195735) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 13893025846) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 15101321437)) (node (node (lf 385031) (lf 3244351) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 16912449620) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 1908965)) (node (node (lf 87421443301523) (lf 3252619) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 1513262256791076940) (lf 1941737)) (node (node (lf 121506840682637) (lf 126454038577176) (lf 121506840682637) (lf 121506840682637)) (lf 105015642742935) (lf 6376087579) (lf 8523833435))) (node (node (node (lf 10000343173) (lf 3326235) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275589) (lf 125356808634426) (lf 55528894275589) (lf 55528894275589)) (lf 69823216705567) (lf 15504007331)) (node (node (lf 3288473609) (lf 3244363) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 139654889193596) (lf 129204227498147) (lf 129204227498147)) (lf 14564237449) (lf 16040943787)) (node (node (lf 10330320810210796666888) (lf 3539327) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879702701) (lf 102157552558725185994768402) (lf 13651140118577370775602)) (node (node (lf 2080595991) (lf 138548935098396) (lf 2080595991) (lf 2080595991)) (lf 34638576050203) (lf 53332555767885) (lf 1711436586065690684))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 688195) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866551) (lf 9003074085041039229092)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 1794255) (lf 130307900350637)) (node (node (lf 32437673631771) (lf 1597575) (lf 32437673631771) (lf 32437673631771)) (lf 3691421747) (lf 48934106488855) (lf 9224480056518695862450)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 139103053652125) (lf 2089213))) (node (node (node (lf 11342585993) (lf 3375413) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 14362001487) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779502624) (lf 9076870068535266394278)) (node (node (lf 46732801155093) (lf 3391845) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 85835946946058649289785356) (lf 17046757502) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1387141674136125460) (lf 5973401685) (lf 17114783927)) (node (node (lf 106113677910169) (lf 12885426228) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 140202833862815) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 15101321377)) (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 126458199326806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15369609413) (lf 1925227)) (node (node (lf 118208171548823) (lf 3375485) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 14027432081) (lf 1712305)) (node (node (lf 121508719730829) (lf 94568469331996) (lf 121508719730829) (lf 121508719730829)) (lf 9076626847213796245654) (lf 16846135515) (lf 17114833147))) (node (node (node (lf 11074117765) (lf 3473693) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (lf 96114251522628260181950494) (lf 57731139264549)) (node (node (lf 5436219409) (lf 3457357) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 1044953874094915720) (lf 68726792478765)) (node (node (lf 88520954929289) (lf 11274616839) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766697) (lf 51133264076883) (lf 2007251)) (node (node (lf 6375858207) (lf 100066832859176) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 68725987057693) (lf 16980484317))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196643) (lf 15033172035) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 9003074085041038983332)) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (lf 95119232770189) (lf 1925339) (lf 15906676909)) (node (node (lf 10404369013426501148690) (lf 1106004) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959873587) (lf 122610110881943) (lf 1040503)) (node (node (lf 53330676293663) (lf 102266124582956) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 1135030266232406172) (lf 2089153))) (node (node (node (lf 95117487743109) (lf 3506485) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727649128457) (lf 15301640271) (lf 57727649128457) (lf 57727649128457)) (lf 12953575585) (lf 9076870067985174806694)) (node (node (lf 46732801122309) (lf 3359079) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 14832738445) (lf 17114718439)) (node (node (lf 85837127663781805736230924) (lf 10200973336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1499191) (lf 53332287332377) (lf 7986815065)) (node (node (lf 123705863938201) (lf 688180) (lf 123705863938201) (lf 123705863938201)) (lf 33538661785629) (lf 9371954918371161129118) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2475657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x270c1bc887b10fe200c404883d11aa2e0c2e285bb17012e0e2a8817f0afa100c5c0c9d10fce275a1dac023004a02d405b80910126017c030825b07060e043168b790772094402e83b512fa26544c2833f16ff090434d829c876b008c01280b5016e0244049805f00c2096c1c183810c5a2de41dc825100ba0ed43644b7987ea2de41b98b7d9596227a364c6c916f72a4c12089e48d931b2434d829d053e0eac1a189e0876b18b41dc80910126017c030825b07020e0c12880b7016a0094011837910f221ec43f88011006202444f883d11aa0ed45bcc3f508e10ed608580af0046009c02e83b516e61a6c12089e1128a278c1d582a116ef0ce405681f702a215cc2c58b758aa216ec4f44b73949a0eac4308b5b8b7615f42a843b582aa02d402f80af01260244011802700420174002800300021b2434d829d053e0eac522895513c20ccc0568afd0aa205fc2bb83b502260aa44118b55923a217a57eca45148216b42e285bb14a2292c3ac86e90cae197c3a587510c62127c27085f10b551b2652689eb07561b22316c62d13fd1b2619f82988c5b18b4048809300be018412d838516b119a657e883a8c5b0ee4048809300be018412d83850706094408580b7016a0254011802100ba001c00280030002044c41188270fe61fe442f884f11620aa4155825d09560ed431686a90d9211c444e880d11fe19a44de8b5190722d3e340829d0686276a41cca050482276a364c9bd16b625fc5a6817f1072203447f86690d021b225a6c3ab13ed1b2615089f7067e276a1dcc05f07720ffc1fc897f04a2018402e8b548d8b024c002885f16a22d3a1dcc2510122024c02f806104b60e0c1c0800100060ee408986c5070a02dc05a8095004a008c010805d000e00145a68471113e200441d886710f205fc16a83730b261a945a784cd0fe622cc42587ef04ba240c56686c896af296400e46c98cc2154c36485bf13f227f44a48a0316ae12bc5b38b658a4e13025acc5770f092d3612880910126017c030825b07060e0400080030772044c3628385016e02d404a80250046009c010805d000e00145ac8373169a21ec43e887f116622d4401880510121fbc3f9883d10d223ec46a8903109605fc16a825d0d4a2d945b8c6290d0619225b2c55304a22d8c4c7866116c92dbe4af8a7501592d9636485bf16ca2db64e18b6b8fd227425b2cb6716ca2da6340878296cb2d941d58a4b148229144aa8527095e13025b2cb6505412d9e2b9878496cb0d345234b638a622d8a5acc06104a2017c02e8b5896b716ec5ad4b638aee15325b0c91911f12d7e515895100392d6e4bf89f7137a280c1d588c696a727445a98b5a90c32a944308b5b8b160542430ca4d04122a92362c0b7016a018402f809301220094011802100ba001400184c5098e1b141f7815f055a20d448488608d8b2d74400889f08e21b141b9887b100620f44348b5a96bb20ec4338b5b82fe13ac16a46c58d8a0b544358805107e05fc2e189fe96b325fc5aac9bd10cb1a7443248c78b1608240a846c58d8a2d522aac5770aa10ee6048809300be018412d8381016e02d404a80250046008400380050006000441188270fe61fe4418885f116a231c427825d169a2d440af8b4f07720fbc048809300be018412d8383016e02d40128023004201742aa817f107620fc4008805113e21ac23882d50d8a09445aacb5516af1a5c5024b5590ca25fa5a9c9c304122742432c9f7137a0eac1a682a08aab0244049805f00c2096c1c08385016e00940108007000613ac2e182d510ca20344888b530a6e15543c24b538e6e19943c14b51899605641564b4f916a20c404a8091000e000c0af82a709992d361ff837310f6200c41e886902fe0b5427585930d4a133212dc00500060004088825b104e24244274b4b923620825a4c09b099a204c48e88b491e323cc4784b478c1e24845a2c92311d92d0e216847496672ccc496488b9016222a5a0c92f12592cfe48c8932967b18bc3478676967717843e24b3984362cde1b4801c966b24cc443c919110d236e499891911b52cce497889c9663174c2e684e0965f202c4404b2d90f2248c4154b2b8e6e1ee44888b29925e247a593cb27124a200c43d88d106ea19142a44b278f721ef439786430c820dd42a48b25960a21fa591c5c50f712c8610380ac963f20342978b1d92221cda032c09b00ca204448d880e9637020417b481b81361ffc40d4b1984560dd258bc081019d2c562008b13846a0dd20b5c16b00392c4610e8276961f0d341d5829a961b0d3c03982a0961708c41ba4b098a621cda583cad312492c1640488d49607202c46b4b0186b20dda57dc1eb15f52bfe57c847495fb248c44f4afb88ea1ee457cc89f15ef248c4904af58ec21e0a579c76115992bc62b9878695df23d4576c92f11fd2bae1c48ae9913a2b9e497888295cb002404d87f1123a204a3fac0090fee1fd2571c87d15c3243c47d4adf86b20dd256ec35706ed229640588a495b7248c4674ad9801213343fa8917116d2b5e3778ad589be1772569c80310f52b463c987b6959f00243ff87fc959b1a0c3c14acb924621e2564c09b0662204448d886e958f1a043c34ac5881a0f2c1794ac3840607d40564ac18d2609a41504abf84320b0426ec4dd00392af62e785d709c12aee2bc858313212ae654785791521) (ReplayFast.packedGroup 6 0x97c14c4bc992aa291414f82a3061a02b45c5cb6b1496162c5c54ba98472098414c4b8f8eca1e0a5bdc35706f121865ca8175021602e405a80af004a008c013802100ba007c5c784158d3a0eac463833f058e0a8c150805910c22dec5e48ba916de15cc2c481f7151e1d8c20a8a1904d22a545ddc6830f0110561ab837910ee21ec4068803110620f41c48bbb083e10542424bc9974e099c5e44bcd803a2f2e2478491097d2f2650c8a95178f0d5c5e2c6290d060de45dfcae30c91218619f83ab054201641518241118e21845d485730b122efc05681f716d62a6c298854d11aa202443f837d07be0fac242844514692f0e3b28bc186ae0e225dfc4cf14aa143428784a7097921861d582a1118e2e9c1338b6b154e28741ab837910fa243c43086290d0623ec324450185da0bbc280808a971f0eac5c74b9f84be02b25a2c0b500be02440128023004e00840018001173e16ec2a783eb0b3214c45a24bbd9612044a5ddca9110ca2a5a5dcc44501592ede1328bab975611245dac74907412ece00e8bb184c20d9c1cc4baf861e2eb60e280ac975711241cc4ba982a207dc5d080ac974f0ce45d2c26505412e8e402887c9743143428784c0973f16ec5cec17f107a200c43d88d106f62e6e39a854e9087202c4214b95821602e405a8023004e01745ca89e10756231c5ccc9e916d627925cbc33901592e5608580b9016a008c013805d07022e4e5a68b8f13ed2e4649188f6971f231c5c6ca0316d627fa315c5730b1211c650083b78ec61e121c0c175016e02d402f8095012200940118021000e000c00083ff06fa21dc43d880d1006220c41e886902fe0b54169859309d61a9426686c511721fcc3fc8823106a0444089815f0ee20e021c1c2a30542085c126438186be0edc1c44175816e02d4030805f01260244012802304b60e0c1c081750c5611c25bcc4c1097e13bc2534b6b96b62d462dd857d0769219620185bf02fd11c603089cd0122024c02f806104b6009c01189bd004a0e044e1837910fe202446a8b5b16d50e16298854c82eb05d4048809300be018412d83810706094405b80b5004a008c010805d08e221940118025016a02dc048809300be018412d838307022de41c2802700ba2d445c4c69d17112e2e0fc8150971311e444f8801119e1e144ff857316b61e0c50186830aee149c5038a01095a13025c3c7750ad52e0e34d8a0496a301741288023004a02d405b80910126017c030825b07060e045bc838515e32d443c1486580ba00840138023004a017c03080b5016e042c12880910126096c1c18385070205d4238886515e226141bc887f101223545c1898e909f096c1c28005000600043c1868304ba213c3fc882702262e162bc878497072d6c5c0c7e913252dde34086950c9218a44cb4af180ba00840138023004a02bc02f8061016a042c0aa82510122024c12d8385003e02dc1c1838102ea11c44328af106f221dc43d887d10fe20344018805101224b441e88fb11aa18b631683ab16ee1a0434a86490c52293a5bbc62d07562dce5238b5b14961b345b94b75895a19ea5b9c58b12aa2914520863b0a4e130c5aa84a7015a13e427b81f90e42189437887dd0bc21f345294b55948218ec26184a709f21c843808acd149d18b65b4829f054218b45208a4512aa278411c82d706660b9c00e80ad148e2d542b9858b0aa216ec5254b5582a2053c0fc81c501ba292c1e985bb144e0fac0bf462d867e18b44f24af180ba0084011802500be018405a810b04a20244049825b070a02dc1c1838102ea11c4432837910f621fc4018809107a2354364c05d015e042c3648155016a017c0488023004e0084001800116e61a6c57883ab148a25544f08241053a0ccc0568afd0aa2153c0bf85770b320fac5a2c11302be2c26411891d10612bc634d829f054209044a289e316ee2782432c97f15e227fa238c85d10ca0fe423882d3113e248c433485d87fe0dcc169885d10f52196432897e90bb2464434455582a20ee62b9858b0b12280c4ff8a010b7615541dac61305532d14467417587720ed40ba82a88c572de44de42a980c2017c049862b0122096c1c080250046009c0028001055226f20bac09300c20ee41da809100be096c1c0817500be024c030862b004a008c013800500020aa44bf4175812601841dc83b50122017c12d838102ea024c030862b004a008c0138005000227fc154c37910fa201447d82a88d9b0d0c1a689e082eb024c03083b9076a18ac048805f04b60e041c2825102160094011802700ba001400086cd06f22bc40ba82a98c92192c35282ab10be1fcc425868304b905d61dc80910126017c030825b070602dc05a8023004e0014001800111ee23ec4008805113e234c23883e502ea0aa42a7885f0a621ece3f9882302251b3604980610c56024402f825b07020e140128023004e0014001800110ee21f443f880d100a202448888fb11aa192c35282ab10ba217c3f787f31206208c08985311612153c3d985c30d9918ae00280010c5218ac12e82ab16aa212a316c63b02de2784316824d002e04240a4814f041215cc5ba4af1969a276c4fb833f05421a043c385730afa05441048a028c5b278c4a2829f05321a0419c80ad03ee2bc40a843b58122024c02f806104b60e041c180b7016a00940118027004218b45bc83b5139a)) (q (ReplayFast.packedGroup 6 0x2ef64198bbd0756291a5dec599135920ce2c48b6710631d8c547459997ea05420adc17500be02440128023000600045bd837902220d64412815b0fee20ca238c471075216644f989ff02ea02dc05a805f012215644678801113e1d94001800108f21e142108577177a056a334c7650f091666334887f101223542ac88791002227c0ba80b7016a017c04880250046000c00088b108f20fdc1f0815b10621fcc411811102261d9421685530f0a2a5c54c87d9157115660ba805f0122008c013800300022d8c08988230fe620c40ae85990b26153a238cbeb0ae6162423885890ae602e405a8023004e19a443c887f1002202447688d5070a2ff430887850ab22a3a5f5cbeb0d021a545ff8af5140d2ffe5fe87830ec22a525f5c10b00ba05d4057801f17962e845f4805d17422f2c0858175015e007c5f58bfd82ea02dc05a805f012200940118003000222c41f0815b10621fcc411811102261d945ac445187e60f844ef444f889e11440564bfb8542085c1514bf988820e725fbc44117612fd60fe8a4697e709940564bf1964a15325f7c3f7133119a60ba805f01220094011800300020df41bc83e106ae19a40ad4bed87ee22c25f4c94917d226825f5c95f135a2fa60a78151020607c400e80ad04be0cec1504be787e60fdc4f74be5868609041514be38b1607fc0a84bdf964a0dea5edc3d7171b0db41b5801c96db0f6c1eb8b51862a02b25a2c23b053d23d62f9856e82eb01840ba89bd139a2d140ba806111ea2db25a2c0b9016a2d445a248f580c205d447a89bc97131d843b189d5095a273a41dc92310750e065be837c82eb017c0ba838112fd2bc635d872095df1b6c32b48ff84d20a7a1c0c8f5070105d61c0817511eb0fd405b80b5004a008c458c37d0d8a21e21c2c5730b1616245488385153519a658481108aaf19a423d421b8a4e130428780ad06762f6a0bac17500be02540488025004e001c001800104361a0434a869b140e28143b086290c9223d440688ff0cd61e042ab81130956209c48488b08977133c286850f094e12ea10dc949070205d40aa810b017202dc05a80af004a008c013805d003e086c1dc8aef0bef0ea44f9876515e22f7c1dc89fd13fe2dac5018b8d066617dc5c44bdf875227cc4fc8239003a2e2420f8421085a27d4505836d0f560f7416e83d6971b18ec4fe89f9171a0a722fbc41f085a02b42fb8a0a971b2de429384c3094e135427c87210fba0c6c338870c95e30ea44f9876507720b1c0b78a0513fe2dac5018b8d051a2bc25c6c241171a2dfa5eec4ad0ef215b25c6c6df0a4e1c8426184c1063619c424f8b1101160bc2577c151171a28144fe89f913fe2de45b584a9140607e405683330542099413389f315de281a5c6c9fd04820a8c4ff833316d602b40fc8a028d8b200444f847a8aab1e3436187b68437086c1d489f30eca276c1c089ff07f202dc05a805f012200940118021000600045ee421b821602e405a8023004e01742aa8381003e01740138023015e02d405c8bdf13b618ec1c189fd171a0a7c126821b0d8a07e45aec33b01591b161fc846b02de042c05b80b500be02bc04880250046008400180011406082c0e2839913e61d9423d889f1002219c5ae82d30f0a1b142bc87b2971b27f418680ad03f22e325f0c76515992bbe3b286830c522dc4577866a97bf0e040b7810b017202dc05a805f015e02440128023004e008402e801f000600044ed89fd140a0fe44ff8b6b1406162c0a8814f03f2042405680dd17b60c34187839913e61d945eec47b113e20044338b5d05a62d643d986c497b70a84151831b0a4e1c8432984c296731e4c3dc48f98a9e1cb43dc48658ce21f52364c8d1123220f21c0c69d00be1b244c7805f0d9226141c083a51302008c012897f16f621fc40488d5168a2e021c0c05f0d9226141c0833f003e017401080270046009405780b5021605544bf898d1276262415082a3042e09044ca8bc7015a21944c08269089623e41ef83eb13062ce45ecc39d0e860f5a432cb7b10f6200c41e87e90fca264c432899891f3017c49d80b50122009401180270042000c000899704ee2dc41bf88f911f604444018805104620f443e87f302fe0dec418859306b2057a5e3cba704ce26045e3899697af14bc29d854d0aee26425eac8d311aa201440488fb10fe2dc45bd899704d226021c0c05f0d9225fc1c0897c972b23b43084861921e249a364c10b017202d405780250046009c02e8b9510c22e2c1d48b4d141e2dec43e880511f61b2434a869b17a3293c5b88a4c8d9321843648a468bef07e42fb81d4973b08e41998b5584be0a72364c05d004e008c01280af016a042c0aa8b9510c202e40ba8b8b0752283c3b28b4d06ae2dec43b880d11060e2420f887f101223544aa8a4516b6292c36480ad03f207542fa8b6314911b2600f805d0042009c0118025015e02d40858b9510c202e45c58b4d02de0ccc364828917a20c4c526850107be2e742e28a510eb21ba4178865f09f6022a364cb95066621840138023003e017401280af016a042c05c8b8b169a0ea45078b7b10fe202446a8b5b1496162c43d8803107a1d9416386c90a4e2d525c5c69d17152f4e1308367073d2e2e5c58a4697931b341514b8b93ee25545228bc9048229345c580ad06660a845e8c26704ca293c5e38a0e979f) (ReplayFast.packedGroup 6 0x1d944638a350f0a15f451848c7882a0ea45068b7b10f2200444f87d908f210b451e486b83fe052a41fc16909c120ce3d287ab156d10562358be311620f7c1fb83e1082a259c4b989510f4a20cc2b98589076e258a419c151029e06044af857d1066029c052805b16c615344b1852f0ada1d243be877508ce0f5a20ac4150c5b15cc316883391aa202443f837910531ca43c2462d8ae620cc280c54d09771c9c3c2441587e60fdc1ef8151029e07c40818193082a2db42808ba10d3612ea280cb8d02a2053c0c08c0513de1e945a8441587c20f7c5158a2f08a200740568239055e05e619982ec82eb056c08580b9016e02d405780250046009c010805d003e05d40bc89a9127a26ac4d089a7075620a44d28b8d0a02267c41f840107be26dc3d284150c5a2354404887f16f6268c2ac8441015a2ec40b58bd8907f007c02e802700460094057810b10522694280899f135224f45c689a7075626ac05b805f012602440108005000600043d981111346208c2ac87f3015a217c0fb82ad02a221b4581862c8f67042c05b805f012602440128023004e008402e8005000600045bd887b10fe200c404886911aa0ab45de885f16c61eca280c9a9127a2e344d383ab13560cfc20385010c5a2354404887f16f6268c2ac8441015a07dc2424829934e0eac4d5893d021602bc0128023004e017441483df07d2267c19f85010c5a2354404887f16f6268c5db80ad03ee2ff2414c35900ba042c05780250046009c1bd887f1012235431685008fff20a426687ff117918b62c489ad16c626ba280c9a707562fd44d5893d02a207dc0568bb713460a5e3b28bbd04b715f43c24179803e017401080270046009405780b5016e02e4085815b02ea096c1d483ab169a283c3b2835716f60ee41b9887710f621f443f8a2707be100c1ff880d100620144048a51110624b441e88fb11aa1e940bc8501052e162c5258b5b148d0a5e14b814a8a0327845208955171a0d5c5228c1507ae0f6c20f8315071202b4128862d148e293434d824115f90a5e3d28b4d07560ea45078b7b10fe202446a8877101a24b44f08a4112aa2e343b28a45182602b419982b107aa140420f829704822dcc526425b803e017401080270046009405780b5016e02e4085815b02ea096c5c946c98d9205e220acb8d02a2053c0fb8b51015a036c221801d05760f5212dc01f00ba00840138023004a02bc05a80b70172042c0ad817504b601644aa841507fe251419f847d8d3a0a8220ac3b912a201640bb883d100621ec5bd837b129a0d54220839887730d641f5837284b7007c02e8021004e008c01280af016a02dc05c810b02b605d412d83df07d6100c1ff83b9082a29144638a7d16d629d220ac41502a2162c5cc81510b1611f419f84850bef110c5dc447d94962dac5234415882a27843f289ee882b10542c5847d171a29845b58a5888fb11f40fb80ad0562110c1ea87a515522dac54b447d841629443d28c12882b2db40a78b8d1822303c3d28a5103ee02b4158844307a50ee651388c7146a2dac518425b803e017401080270046009405780b5016e02e4085815b02ea018402f809301220014001800102ee20f441f8803100a21ec468886b16f60dec088825b06aa1cd41ac88230fe6217c1dc82ad082a05442fb847d16db1a745e545f78d3a2e8220ac5730a9a291c20a89e488fb11f43a185f716d92e2e2f287c896db27745fc89e08bef10545c5447d88fa17dc2b9854d082a291a23ec47d13ba07045f5447d96a211f42ac80ad03ee11545b689e088fb283c4ee847d16db0b4c15283dc8bef30442038b8a8773289c4638a3516b628c20bacb6d075205d44d4893d135626844d18b7b10f2200444f88b107be0fdc1f083f3136e26944cf87a5171a17dc05683b907aa0f5c15a816a982707045a845f785620f541dcc41f08f105d65b68c0b077227e44fe894902ea0f7c1fc83e507fa276c4fa8a090f4a304c0a585f7182b2e3406d801d04720ad41ea8501039630322fbc949075227cc3b28b690bed304e4fc8949171a1e944fe846b16a207043f1820a96db2db44d089ab127a26a445883df07ee0f841f989b7134a267c3d28c110ae616241db89ae98232e340a8814f16a2303e0e080db179f02b400e833304722f3a5a8c3d707b607145a84b6d981625240ba89f907ca27d45c683b9029e05445b689fe981b0ccc0564b6d87ca27d41fe8a090f4a0f7c4fe8b6b0212280c06d81f916d9302e1fa855782ee155c1be4c09820600741b582bb07aa06241ee4c0788ae0e72602c151029e07c40c98103015a007415d833304720bb2601c80d125a1f225f5c0ad0ab30994229839886e705dc1b9855795a620f20bac55702ed056e0308175137a01840ba815b10fe202446a855913990ab616982d50d4a0ab23d1c7a10f4613820bac17500be25fc0ad887f101223542ac898e97b71d945c2447192762624458847907be0fdc1f0841f1332260c3d28bda82eb05d408580b9016a01742388beb13ee26845a688c703fa280c0a885730b1227fc50085591803233c40088ed0c22184c2f285b914161f6c5044bb3935a291c53a8a5912be28640fe8bb7029202b4081844b17652ffe5fa8be3149628744f48a7d12ce07f45db833f015a2ff6225848497eb269c46389b097d705d4085805d02b621fc40488d50ab2))) (q (q (ReplayFast.packedGroup 6 0x13343cd88210ec614c42f28737087a1aac1e0482193ce286c19f8ba8870b0e145ff88d7165e2dea3ffca411492289c00e876316c60fa446a89e1101208e443f8b7b141e0984563829e855b07f40f88a45148e292451380ad16c60fa446988d513c22014404833311f621fc5bd8a0f04ca0ab45bf869517a10a5e2c4829707560df45238a4908b722045818b62852f16242c58573052e13d40a487b31041116622c845b01591ece3ff83b50f651ffe5258a7d0ffd20865238a750ffd1ece08187b30ffe295453c801d16c62354404887f16f62fdc50b47ff881217dc3f7c34d09091ece5208a45149629245288b6308221e9446788d5109e200440488ed10fe18445bd85e5141e115c52944f583fa07c45208a45148e29240568b8d16c6156446a8a0f101221fc5bd429782de0a5c2c584f5146a0ed451842978b120a5c2c5857302de13d43ceca3b146a28c451987db16c628f446785998bca20045ca44f58ae60d641bd887f101223542808bbc852f291c5248a2716c60d645ef417982de042c05c80b5015e008c013805d003e0a5c2cc83a90756283c3b28bbd0d8a007c02e8027004602bc05a80b90b320eac012816f0752283c5bd8bbd10fe202446a8b63149221dc406888306ae1d945228b6d03fe052c081801d0f3a289c0bc89e1080213d23ceca45015e01741f483ed13c229442ea8b8f0d022e7405685f50c57149c312459996da2f8c0a8859903fa291452588c713c20ed41f48a51144e2e34433429780ba02bc0858b6d02de0094011801f0c560ea41d5837d141e291443b876506ae0a5c40683b311061ecc5de89e102f2052c0ff86c584b6292a0bcc40d171a040c00e8239056a05e41e983db083e1d2c1c48251044118ae02e80af02162db405c80b50046009c00f8be302a2053c2cc81fd02062914525801d052e0ed41b5886714a10a5e0ad810b00be025404880250046009c02e80070006000414b8be30c560ea41d58a4706fa283c513887710f621fc1ab8793101a200c404888d124a23541df87b70f722d8c35285c10b661b1214bc16f021601743ce83a90756283c14b8a4a8f3b042c05c80b7016a017c05780950122009401180270042017400f8007000600040a888c70b3207f44f08a2714960d642be837b10f221ec43f880110062024476886911aa184c1698b630b6e16bc15386c58ffe044a315c10b00ba2f8c1d584f58fc6294220ac72d0f3a153c27584cc811b05d408580b7016a02bc0128023004e017400f84150c560232202c367166d0ab61998ba4811b05d400f805d004e008c01280af016a02dc085841501721b144fa8b73003e01740138023004a02bc05a80b7021605d420a89f912921b144fa8b8d055a0f7c4fe81ff17c6052c081801d011a0fec4ed8239056a05e41ed874b0f5a1ebc11084e1051a021c176417982c6061c0bc80ac811b007c02e80270046009405780b5016e042c0ba841517c60ea44f9876513f225240ff814b020600744ff86c513ea0ab41ef89fd02de017c0488003000228243d285d5109e107c23c889f1002233c47b8b630f06044c500868110421fbc44a8405058e2d3c5cc80ad02c617d40d3862509ea02325ccc25f061e0a725a7c9f9047628145bc8b71095a281a427cb8d18120f5c41cc16301591b1615683df02ea007c02e80270046009405780b5016e042c20a894913fa27e4030805f012602441f183e713b628243628a03118e0ea44f9876506be108423c889d101a220c1c4884f140a20e434d8759157b1ba432b874b0c622af43e048c782a2053c0f88103179d1b1600f805d004e008c01280af016a02dc0858175082a0ab41f189db129227e40ff8be302960ea408189f3003a1d941af8421047211e444e880d11060e243c18251169d0ab60ba801f00ba009c0118025015e02d405b810b082a0ab42c489ff14022d8c36288ce855b05d400f805d004e008c01280af016a02dc08584150172231c4fa82ad16e7280c5b98b9914112dce4fc8949171a27f44338b73075227ca433c4110f4a05440a7818116a10ab600f805d0042009c0118025015e02d405b810b02ea10544fc8949118e27d45c689fd00be024c0488005000600040ff8be302960ea44ff810308f627cc00e889f0eca200443388cf16c61e0c0898a010d02208c3f9885f055a276c2068b9d056a02b40b185f507b61d0c5c9c74d0ad5231e0ba801f00ba009c0118025015e02d405b810b082a056c05c88c714121e4c5c98be314062e664ff83b58afa16e41da855097270ea423d89f3113a0d7c210880d111a0ef2463c175003e01740138023004a02bc05a80b7021610544fe89f902de056c4638a0316e627cc1d4869d17d12dce3b28a598f0a15f44ff48c797c60ea423d89f3113a0d7c210880d111a0ef43cc87d91415105620a83a90c5a22c41fb88c712e625345bd88791002227c3b284790f0a10b44bb87d912ce15f44af48c787e60fdc1ef84150752231c52c8ba1142e2bf63408b8e94b32bf40568b6d14b22e3451189dd0f4a0ac41ed8165003a1a745ce4afd82c607c40a5810315fa288c50989dd0f4a2e3400e8b6b856a0f6a57ecb7b171e21e434088011796227c5c68479083e10b441983d694b32dec5c788790d0220045e5889f171a11e420f842d10660f541eb82bb02ca0072463c3e107ee10541d48a3b141a) (ReplayFast.packedGroup 6 0x2bc04a8091004a008c013802100ba007c0038003000226f40b589d702ee0dcc4ce8bed138607f41d389bf139a1d945bd83b510ee21fc4e8880d1012162c49688d502962d8c0818113139e007441188250fe61fdc45a88e3070a17b400283df08020fb44dd89c1171a17dc15a83d50e9a1e2c3d687af0f562f7427089d913aa138c26686f30f8900160138023011a01844de816b13ae01740858021004a02d40ad805f12f602e40bb8373133a02dc5f689c303fa27341d389bf16f621fc40488d5070a0004001809116c6044c41187f3116a217c4e783b513a2162c0a5887b100624944348877101a24444468357015e02540498007030e26ec2098004830f0b5435f86c7099900164a0801f138e040c00e876513960014163847113822e342fb82b5109e0f4c3c58163030e02b419a87b70d760bca238c793077e0ef415584330d56276439b87750be6102e297856a86e7302c20189c306e60e9c1ab89be82ef05dc4ce8be313a20ed44e641779816100c5a981770b7e20f44208803101221ec494837b02eb1cbc3dc416b811a01844de805f12f6056c08580b9016e02d405780250046009c010805d003e05d40b5899d08160e9c4df8061011a27343b287e704b6274220ac5f50159102e4de89411396271c4e183ad080a22c41f083f3138226ec3d283df07730f0405682a982c611541eb416b9282272c4e38c0b0772270c4e083a7171a17dc3d2840b137e0f541eb8357054a21740b589ba82eb05d44ce8be313a210544e181fd02a21f6c4e685730b1227644e785e516c60aa430844159282272c4e388b107c227045c6862d10cd0f0615883c082eb302c5a9817513990b4e1588838855b0ce424283190541023602f808d131e017c0468027004602d405c82ad05a626644c283b517010e1629985b30a9d0b4e02f808d0042008c01280b5055a26140ad897f05a6102c20b8983077225e2169c05f011a007c02e802700460094057810b055a25fc4c2898d12762624169838512f211c44c18359082a1a5434d8997178a265220ac989127626341c2897908e2260c20a898e88e32e342804415870a25e44c6898906b20fa44be8471074a0de44c0887d10fe1d94402880911f623545b189910d9215442cc4385931a24ec4c483eb07fe260c4be8b8d0bee1e941ea83d702d70ac415a816a85a7017c046801f0042009c0118025015e02d4156897f130a263449d898902b6155c4bc82d30d3626545bb88fb100a21f41bd835506b214044c142d3811a017c00f80210046009405a815b12fe155c4bc893b13120e141aa8b8d080a0dec4c1898110ee21ec43e887f101a200c4028809111a21a447d88d505a50e16046805f003e00840118025015e02d40ad82ad130a25fc2ab8979131a24ec4c4850113060d641bd887710f621f443f880d10062014404888d10d223ec46a84f5074a2604169c98f00be023400f805d0042009c0118025016e0ab43b28985131a26240ad80950122001c001800116c6044c4c888230fe622d436483850aa225f416a82d30d4a1f6c20a899b08660ef22a8c24115790e1602f802700462d8c4c88095004a017400f8007132a0e142b985850aa215344c985af0b6e1cb439884cd077e1a9432546c98eb216665b3838489eb017c046897f131e0174010802700460094057805f021602341568985003e02d40ad855712f2262449d898d0a02260c23884f512f914062fb87a507aa0f5c0b28163003a0aec05644f580be023401080270046009405b810b055a26140ad80950122001c001800106b20dec43b887b10fe20344018809111a21a446a82d505a62d8c35281131322208c3f988b5082a0ef420f87db133610cc4c0877d073911c649d8989067e0a8c5fd82a1048200744ca8bc717aa2d8c5eb899108e21df43bc827688e3263449d8bfb05422f1c5ea80ad16c607cc4c884850896074c13b845b895a15c20b5c16b01590ab602f808d02b602dc05a80af004a008c010805d003e0ab44bf443d916a13321c2c989132a2de45b884ad132d0ab64c6893b1312302c4bc88b107be0fdc1f083f31332260c4be8b8d0f4a0e140b182ad015a1a041588b8f13020f0622983d4870b262449d8b8d131a0f6c1eb84710562227c056880108aa21e45bd8980855b058c0b280ad173a007214bc809108105e617281a682eb2d6c2dd86c882231ddc1ce408d821602e405a8023004e01740ba808d02222d344fb8be303fa280c0a889ff0ae616245008c0116c5044608580250046009c02e811100b225541d581fd02a2257c2b9858912c61d8c5b188d5101221fc5bd894d02f225442208365073105e602c835906f60fa44a2833f158e0a82088c0250046009c0bc858902220ea41d58a0f148e292422d8b7a8223007c02e80270046009405780b50172042c0bc85890b1615cc0b78297022213d43d98148852f19a45d94111803e01740138023004a05e405780b50172042c14b816f02220f7c20083b50709044600f805d004e008c01281790ae6162c2c480af016a02e40858297055a052408187ff07be05bc3ce83e9070a044400e8a5d14da2d8c3ed88cf0b3229c2088c35902b602e405a805f012a024c04880250046009c02e80070006000428088cd119e235440688011012223448888ed10fe18443098b7b0b1e16dc0888823104a1fcc3fb88b5112e)) (q (ReplayFast.packedGroup 6 0x261443383a9141e0d5c59f87b9123e24bc441892d071a1f145ffc10b0bc215aa59fc5730b5a151431283770bc221ec59f87c497fb0d3c1ef84030802269c4f0808104821b7c17b4bf78d6e0b025fac7590486195a5f6c239056a0bb25f5c2b504412fa6380867697bf0d3c03b82a097af117c22e80ad069e07ec039814917ab0e5c15046f38e721cf43794bd18f1a1f225e7c08103f606aa3f6c91b0fda0022455c91711552f1e03c82a0978b1d8c5c24bbf80f2130a5dec7730dfe19d25dbc3a5176d2ee62b6856f0a7217fa5d9c377164b2c942a54bad8f262ea62df87b8974b0fdc52948bd917a13325d1cae908e92cb62bf80f716592e7e12883a291af18a4342880d11ae191a596c13d165a0dda5ccc35907c20dda5cac35707192e461cf839d06322eb230cc1c70b3618642ff424f8f5a093a59cc3ed16712e0603c81fd02a62fec5bdc105020600725bbc72f0e661eec430c8610c8d2dce03c84be96e316e42a54b6d895a187c33a863509c12d8e396854a96b70d5c3ff4b0187da2c025a9c5b9155521665d18858969f1eec02fc05f0a951dc63d687af09c1043e0878771071523ee1a283350159218643088fa905f1e7c3988a989017202c41748139026026a5a6c5730f112016402885896871bb444a4b3784d20e6a594c68b0cad2c86092839e96071d9451248b7916e1332571c1e108e9235e5c88856919f04842b641398afe07ac09c47a382420e72398c79f11ae1e7c5388a8d0f461b843cf8a71151a231c55187a30e961cec39889d90f121a0434488ce8e631cc434086950f0e2b1e3b08ab48e631e143a587430ec21d9455a873114492af63a5873b0d36195a4a2c12107520e72490c22306f123e6340878891ef021c0d548df81ee153246ccbbf0ab9235e2be88d38fc62aaa467cab1093e1952463c76316b122e61f18472912f237c3fcc4cd0ff222e244ac08705ed20b6479882c90f31b7c2d7865890d3128c32d480390f621f44018805124a23ec3dd872b0c8d0fa61f4886890d7103c15c82f490d30d6458c486783f22c8242fc121073e05340a8803708092176090839e909f18bc3bc84ad0d1a19ea420c76f04aa0e2241ec7650f0120e63bd877d152a15dc54f48218c8e207e39587b6901b1a1412a8282901303dc1be4801925e2362127c36508820f5a124c249001e093a3ffc40106e91fde27e86b109c11fce04d843f0f9b205c48488988eff090c14f46ab838e03240564101801204043f6891b103d16be122823d00390d462fa811f0ad501861a885af00c21aac3c246b58ec21e1206ec75f0f0901864d88681135626a42b9806101ba26bc25687790a4e12e4260861f0d6a138437c86350ce91ad624f89ad13661604344897900f2267230fc5ef0acb14e42b34561823a02b2280c42d08e5086e594888c80c326d403089af01bb15dc4d640619362149c34189b30d0e26743bf85730d0226ac4d4893d135a16044bc80790986127c25180610e7e1d4429c853b09c20074367823b0cad018634089b10a4e01e426184a3093e13044d489ab127a037403087390eb226dc4d0821b0bc217cc2b189b90c3e1e340a8814b0fd20ea407289a713460fdc21683570f920ddc496892f10ed086e293893d0ad6042c090811f13460d5c10d86250fba1fa428085ad1372269c1fb842d0f720e2c14acae7123d086e03c82070282086a06ec7450c6618c400e84e1023617bc2b540618d0226c429380790986128c24f84c1135626a449e80610aca007408d87cd0bde158427086cf0cae187c0a8814b052a037439086b50ead1f3629386250ad61f743f187e90a02075c3be89b9136e269c4d1842d13420d5c1fb8475113a2034441892d07121f2e33387c68acb08ec32b86cf09c217bc312871b03f2081c5cf829c80c326c429380790986128c24f8497098226a44d6893d0b5a018435d86db0dbe194c4db85dd133e166c2cf85a10f9600743e685650eae087c38d829c8f9b149c03c84c3094626b424b899f0f9615ac3be8775134626e43c687b51242200444f89a1021210040a581d704122d0c4d347cb823615ac3a4877d01c6268c07289a108020d5c3d9c02106ed01862d689b10a4e01e426184a3093e125c4d489ad127a195c111823b048200744d0899f02361ecc4db85dd0802166c2d080610ad603943a480e28f671f8c4d8479d8d9e1e6e31886548e6312b4379c2690cf516be1a886ab0b5e1e12355c6810eba1d7c3b087630eca26e44da89af13461bfc25686750cfa18bc13489b30d1226722dbc6ff04d219da1a8c3510b6e26c21a8c6ab0f050cf61a8833d01591aae31689b90eba1d843b18765136a26bc4d185f30f1215cc355897902421b26256856e8d5716044d6462d8ebe1e0a2dbc7890b5f15f44d64599824212b42b6455d86b20f841ba45578c52191a2a8c91d0fe114ce34a84ae8a031f8c3ee89b70f1a26e227ac78d0f6d11c61ac83ed06f62c1c3db43b5923224921c2c4ad17ba1d4433d4373839a16942ff41878a6215720bbc1f1015905ae3e687230f95056e3cc83ba81731ca439787c8812b1924049cae306e902360fe81ff14950186010837b0e5e1cd43dc854f00bf2494011c91911a1008643d887f1006202449288d511f1001e3b58433071500162c5886a8003018402f808d12f625044e589c702b6042c05c80b7016a) (ReplayFast.packedGroup 6 0x1e143948727164a0de2063c0c7144e292c2d683ed0afa1ec43c28c050f121d8c3b080f70d0229245278c311309031e3d8841512aa031c3624c678afa03720c5c2b50039031e206836517fa306c3d5845707aa0f5c1dc859f056a1fdc0c2818b031e05942ec801d09ee13c456a82d7018e012256acad505ed2c9e2568a4e8d8b294c3af86c491a32ce4492891911a20fb41ac857d0f0a20a43c4872704461a045938549149a319624b8c638dbe197a56ac03915a9318606e89f098bf100c1f689a498bb03dc1f68c0498b703f4602461996620ae43d682f3081a18620cac201032a2e0262bcc5701353166072814a98af204448d884498ab068417b81650b5d150636f82410cbd105620a854098a716043c24c0f880603f46074c51823e17d42b44c4f967224ac453888100c203f45804c4d880601822b7c0dd151915a62b487470add312e3c687b88d931de43644c49899e135c2ee4c4782c60f6415a82db16f606823e6c7cd0135205e48488169887308c3c244158fd210546214c458d760bda621cc230f0a1d7c3b287df14492e062ed841317fa2e040c281f3015a0ac41ecc3d90e9e0f4a61fc2f70d761ed2581c75f1605308e2be8581132510563f48c230f6204b43ef84149703306c2ed8c39187e13f42ec4415882a310c5c0869118612e063d887850f0615f45c04c438f0a31062be857715350ed61da8b38984715cc2c48c22987f2ff460d85db1872176427f81a1187b0b4c1794c398b42167c0d080831719167e2cf85a107ad2ff626784d70bb12cfe3b1876514352c5e2958b1695ab033c27f80810bb9129e24784a6945728ac59889a490f3015c02a893d000a24ea42fc7650d121e1a2a0c17713c215044e18a0f171e1a245268687149e1a043b28955148a29043d8887910be16742cd87850ae615dc5248779095a159a43cc5411386283c5c78689149a1a1c527862f02ee278436f86810eca255427b84f11872195411e873910f21c04138884f11072d6452448798e4219dc19b827090bf18bc36f85d909c2149c37c8721066e217c00b82710cee1ce43a1865705ae1ae242fc6df10f216bc2518657003a1cec15b86b88f67292c359c57d0cd10a0e42c82828ccb203442c83788a83283c2a08b8e8cb31eb427046198106063c5c683da8c2b046c2b54541941e1d9425d87848a5f0904317865889771a040bb89e112aa2914520857d0aee16045258a49130a01e430a8a4f0d061b34526852704821b7c5bf87210fba2cfc18d870d0d66294c5fe87b282ef16b420084bb02ee217c5208a4512aa2614529878d0ebe1ee448f892b125e229c4418911110214bc507835701ba1e0c58c83770afa15dc34089c301ca150407e8a4b149201e439b89a7000a18540858a4f0cca0e32297c1770976217c52985ad08021e343dc891f125e24b43af89850a5e270c06e87830ae615dc34086890d0e29245268a4f02422cea297c4bb02ee217c2d6898514a610043c687b9124a246446880dd075201e42d685730afa15dc5258a490a4e04843be8ad5029e14bc24b80e50a9d14be1d48079148a14bc2988a490b1204842b5861902a130ee3e487c70bc2198c39b852f0a6229242c481210ad530e627b84fd0cb12fce1ce839b023a2fca42fc7b1187210563ae875f0ec61d945638a8d14e225dc4cd8aa3144a1a4461b8589186212b40908615074e217c2b7807504de105261cc7e91872096c4c94c398f621e0c3c286810ae615f42bb87e9153630c45c0caa70d0e2e041d589d098031e346004b818bb6306c4b389d10d3a0d345c04c3783fa08242ed4c3580860422619c41f0de21f1a618c5890ef212b461885d9182716742cd8566958f1d7c5634b6d80f2054230ac58b0ef212b430f8c3109822db427086150a521c1c609856e986313dc27884b896771de4256862f0cea15bc3788b3a985f1d7c5ac4c2d820a054a224c44b089202b2615c357163123d63ba88f49853271c598899c984f231c5244b9786962e5a612c45d08be02b2611c3b70cd2286a609c11f01592f5e3348a1682ef1f740bb4bbf80e6033a56ac5730d3a2efa147c4d515a905de25d85ad0f62176c60c857d183a306c61187df130a270c0bb8669141d05de4aa8a450afa2f5c1a7833b02ee0a3a5ebc77707521a644aa8a451826117422f8bd7015a0414081807317f60072609c3a912aa304c35a8a4e851f1ddc1d4834f067602b422f811d07420e741478405020a0522611c5ad183215f43ef8401149a08d44144c2186ca10241eb4c1f8afa1e2239ec7b90e5a152232fc65f0e7a196260dc4d109b61762414c82918360dd260ec40110522c6460dc87b123224943c287230f7130663ef8a4a982f18bc33a4c158d2e19522efc0790291176e2ef84d30bb5304e3478269073610143bfc0710efd304639487271765303e6008376981718bc5de495192a202b225dc4010b0203dc25d8c0990520dda25dc5ad0b0203dc43f88f311aa12ec2a54c0590521e141bb8723180321ec1da87b8967f29141ef840107da278451386df05de0ac415c870c8f6715cc378878d12aa29142bb85811492261403c82a3053a130c1d4831b092e283c056886706ae047c59f814b01ca1eca5fec69b0cae291c39f87390a4e255452280a100ee0d3c5fe872105460a743ee86f104a2294c3c6875f01ba15cc2bb85811492)))) (q (q (q (ReplayFast.packedGroup 6 0x62c4d3852d8806171407e80c7180a15f42bb8a4b149218ac2f98a53058a270c1d480790a59062e206811708a6115405680810316069c37286d3107d00165078005134e0d5c2e287650f0a303c2be878d0c32292a002ca0f000a22d2172c40d010e0b92169c40d05a606ac0d382ed02d20594358810709c200dc27980ce92131034177889505ee0ad415c8083003a13845c681650f5e0f5a45ac98502f316043344005941e00140bc88b4908f24bc58e4179908e05e232cc40d010e0b6c041865882f329144aa817914821034623890586920cdc056417982f222d651386b3011a1d943c286b314961d940638577149218ac2f085f314a610cc5e88937125a229c4978881123e2c042a28b3882f3211c4aa8a451482031c08bc179022d1ece15a83d4822f103408b818b0f66021c04182df0cb11ece2068c3d034d062e2068081179e0bcc081810503150b9604182e50cb32e341ec83d502d21962169c40d034e0b4c1764179881a1b9436984e102d205e41ec4117881a0bdc040811688c71eb41ea4117881a0bdc177889501060ac415a82b9171a02b400e84e102c6040c08b853d01c5118603a8b16800b001450780c708c6118435987dd14951dc615b822088c70c3c4aa8a451482118c1a480ac88c710340e281cb034e021c16d8083171a1dc41ed4005941e1d94063800508c21e143e9857d14960234315400592aa29143d8800503fe07ec22c87ea800b001450787b30fba107c5078765018e294c3c685270c5617840e987c908ce24b418e892f123e1e0c3da868115e100162dc8a4b000a1f74230c46301521182002c5b9011a292c507876512aa291452080c70f0a1e0c2b985770d02292445a862b000a074c4e184670d0e1a2418c8a4f109e293245ac7d308b214a4312400580f2149c3158b170982074c2b180ad000a2e745bd4873899a1bdc45a891d120918ae2c5862a908f1acc0464177881a069c1e582ec827f21cc4848846818f05dc063813f13c10e562c080dc827f1fa44f4857d0fbe3182063c0c7072a04fa56ac5770b02264227fc77d024e0e7225dc4fd09fe0bca20dc58115a9105602b805912ee1ddc1d143958f621fa42ed413f818e16b44d3840301fa0e542d68415018e269c20187b10bb604fc202c9c3058a18621dac5f30fa904fe09f81770d9904fe06389a701fa100c2d6813f072b0e544c2413f827e270c2d68415018e269c20182c5076a294a162c78d0ebe03743dc8577123e29244978121125a30c40c7c7830d12293209fc5ad082a031c4d3840301fa2c9c0c7895514821ec462485db083626141d482c510ce081c1328bf30742101409f823f0531106e2d689a7080603f41cac58118090b162d68415018e269c20180fd164e063c4aa8a410f62312414783a909762fcc1b28367080a106c11f806d053209941ca82c5029200f417644bb882a1ec406385db18920a3c1da84ba964f1ddc3be8a5314921e34298857700bf017c3dc452d8ae615dc0a88121149112ee03980a107522b0438684ba831f2c9c06389a70b5a063c51383590f26303a1dac7b1018e1f742ed418f883e031c4d384030f62176c20a85ad08ae294c3c6875f0f72247c497892d0f8e1bc41da818f13850ed63af87830d120ed436f8a4c897714b434e80cf17fa0bac151418f8ebe1e1425d8782818f031c3f4818e986f04842b44c1b92a202b41b2805700b20e62598c57301b925465178950831f10540638a4514822cc460d86b7144e0fb43c98359031e25540bb85ad0d9a0d2419b89c3167202b448f892b125e229c496888116020dd407b8231130a293408e861918631d7c06e87830ae615dc340868714922cec5274c1b831e2c9e1878349083e255452284150b5a30940568a5308aa074c0e7878d0ebe289c59c83590f0a247c2b985770b0224bc5248985122224b43be85690f0630ec5934bfd8c461c8235bc365081a1ada5c0c3650d6f1eb415c83d4831f2e040638a4514822cc420a85ad0da6063c1ef840d033e289c1ac8b391256229c440837504460bc435b83b50c331f7452943b58ebe1e0c34085270e41063e5228a4116621b4c4aa85ad0c32063c51382b3876a21ea0c7ca4514822cc436989550c32289c1f6835916020dd407b8223130a0bdc17781ff0102063c15980ad023a185c0ea4b81818e107c5228a41166216b436987dd14a62e043c683df081a067c3dc8a27123e24ac1ac892f114e223444083bb06ea0a9411182f0970325545228a410b5a186451383590f260fb459c891f125624bc453888d11020eec1ba82a504460bba0cac97b04622652063c0c717020d1c0ca4b8180b2016c4b3857d0f0a03743ae876112ee1e244b786810dfe19f20cac415018e104c3d88bfd032a1fde2b9857d1882308c090808d074e12140a88075089106560ca84130fee03743d885ad183630dc5c04c1b890a0e9c5c0c7df164b28f462e899a905303dc60247f788261ec45fe8c1b0b5a113422482010f0a02043af8a3d07da301441480e50446068417b82ed0b421fda0cac4130b5a1ec41b284410b3e176427e819500ae01644b383990afa0d1c1d388951276088c56ac0f70d8906561a387b1082611041b2859f0bb213f42d688950446065424283a5074e308c56a80e50d892b560ca84130bb213fc27e82f3112a08642788c1b1702315456a824a8d8b) (ReplayFast.packedGroup 6 0x171462d446981b601821dac779095a19d2083c005080e041c1d384410909041e06d8005076a041c234857d0a5a1fa450e452f895a2dca296c78d06ae05dc0304469876a1e1221dc8170135106e004855110450ed639487230eca268c0bbc5c5181d041e00287df0f0a15f43f48aaa81b7036c0028177020e144c288850f131a160406e87850f122a343ae87610d0211343ea8a850e9619d2083c0050fd2041a18fc35d06b608bc3fa42e98f9a10ea083c10702ee036c00284130fee1e143af87df16a62c92083c17701b6001420980c708820ed41b28019002226240838581035602041dc87ab01ba29c20bbc0db02ee285c0bc898c85a7099c18f42ad8fe200220bbc1770fd200120bbc0db000a031c61181770cd2308c4c08a1d141a03dc2dc83ed18221e120ddc069053105de0dd82ad1426260450e82d301ee05da156cc230cd106ee20987fd0bed045e15286bb05dd036e0028413018e036c288850d022e285c1d38485089a2a3406e85730afa189453e41178eca1434288811716ce189208bc76504b629f206dc00501b6104c1d3848508c2112206dc0050fd200143ef80c7000a104c06d84850756045c15682e9143a2aac51a83570cd21e34219841b03750ade15b82ee866f1a245c742ad8fbe2c0c12d833713a1045e00287df01b6031c08b8a6118ce29c20bbc2230315036e00287e9018e00141568177089e036c20f841305d228745558a350cd20d5c3c683ed08362c040dd887b0d76246449287b688370fb40728545034a101659c815512560ef4162c8a7112506ee51a83ed143a0d5c1628b0102aa21dc0d2892f020622340dd83bb054a0bba19bc6df154a0c3e3448782855b104c0bb844f07562c0c15680ad039e01e45b38150855b0eac3c1868100f20ab2174cb0304b505de06d841f0826028404f8081179e11a40d380e502aa05dc3f082c5943a28d41ab879307da2c041de8877051b24bc44641778b7215f460283ed0cd2283206dc4130bee02045e78177034e03940818223158a036c0c587e90377287453089d1171e16bc3448aa4831716e42be86c481b71c645df40058316001406d81bb134e20fc4c280fd080617145938a4512aa0b9c6028c4f0afa15dc5138a4b14920d944338121061a0e8a0ddc0db031600144aa8a4503760a3451382c514960cdc561428d85ce03241b2840d07720c3c3a181c317220e8c14683b085cf03245d741bb8316036c064800512aa291435181f1144e02b41b2840d0772114c1868743073605041d140db800a036c4d3883f0a5a261206dc41b144e0fb43c983590376062c002895514820b1c06382c5149610144c2858101ee1e241bb87850d0221ec43f8727123223cc49288d50f6e153435d84970c82293432f82e905ce16bc0d380db035510161f68404883729040dd8a45018e10344aa818b0cb2069c1e9c16312090c3e2068365015a0ee4199830d0e860ec41cd42e58c6608820ddc2e5149606ec0c5800512aa29141e9830f018e294c23280dd03a615cc38f862487a7117c48242e583760b1451341bb831600144aa8a4508aa24120c5c1bb031626142c0800512aa291441f89a707a60b9451382c50f0a1e24525875d0ebe1d8c3b086811586294c5248a4f0be609bc38587d50e9619da172c18b130a20fc4d381bb0b0200144aa8a4506ca103417285b91496080c35842e5800a062c4c2883f134e0f4c35b840d06ca06ec2c08955148a290420d822312120b9417682b501ba294c3d583d702d205940c084e1003a13e402480c507710f4e0c58985107e269c0dd8581000a255452283d3144e0b143c28a4b0ebe080c6128a5287a7062c4c28581000a115c30c41bb8316261407b8581000a25545228a41018e20fc4d381bb076a289c3c983ed16021e243c2887b10fe1a043ae87270ec61d8448c88f31492293c49288d50f6e237c35d84970c82293432f852f0c5e19542d783b10e8204941ce43b586ca103435b82d3076a021c16f84e102d20f4a169c90905ca0b4a41fc0f70b02100c2e28c048377062c4c28581000a255452280c7107e289c162878514961d7c0dd8a52907f114c22a840d015a1ff60408177076b06ac0d3804302ca041a0ddc3b51849062e0c58a2703761a8e162808d0d4506ee0c58a2703761a8e4d385c5189d06ee0c58a27058a292c1f68005058e06ec202c7fd0d461e1459c85730aee24ac52488a70242220458080e5029a0ea420246a387da1e4c1ac8a43147e16cc2e087850a8a14fc580887710f624bc48c8911124a1cdc3c187b70d4618f4365c4cd1166246c48186ca8ffb1d743af87630ec2294c5248a4f0242161c2f98b870ad21d543a68865074506ee0c58a27058a0fb43c98359000a25545228a43147e254c063841f107e2ce448f892b125e229c446892d11020ef41dd8b0106ea055410880e501fe03b400481a30ffa020444d8c2511d2294c3af80dd17a215dc2cb81bb0bd920fe20f818b144e0b145258793000a255452280c7076a3094529875f01ba1514580862b10ee178460143b58142027c3ee8464858b16e4468418b831600141b28955148a20fc4d384030b8a03f45938c050afa15dc5258a49040e219c090845317220e8c1d4831b13860b1452987ab076920fe1b28955148a103404681fb0afa1ac61dc87ab0c330374529418b800a25545228a41018e)) (q (ReplayFast.packedGroup 6 0xf5a630c76b01fa31825aec34f16b931861fa842d121d2fe61ab842d07152fc61b28bf890332fc41bc405380a6206445b4c5f8a4e130a1a8c7550e920d4262ec72f0f8d15861d3844907360e74137856098b70afc1104c5986ce0da42474c5586c20d8c156492787ee27d2116c22d0d862b8449387b6989f1da42f287c498932c1c1ba4a718ed220045a0855b14e21f12116c6c30459311e18d8270906f0eec1de86a502bb057441b88bc987b049429d8bdc96e315fc5b84afb8b722bea61dcaab18731d743af8763158e2c0c4bb8a8d154618bc2938585109e12b413686750982187c25c86f90076123c24f801896371d9459f8b1b144130c637887c4985312b454d4c21895a2ef260aca9b154e2c6e2568c0a868b0d1458d41af884a06bc23a4c0f8f260fc459141af835e0ef2601c34700092fde193842f08e52fce3488be58ef618dc1368676855f0abc1774bdf87ce0fb44fb4897865e07a423d45c9912e1722088c44d0221122e24584870a912ca63178b2897b314e43ab445b8ef2116a5e5c1e90fe12efe0418048975f021c2814ba79512006c0088019112522ce53a88b2973f1a243c448658db62a04370801b002221924f5c6db13d52e763b289f2971b239c45b4b8b883e2e7a5c3c1e708e922e621388b896f7013c026813a91a71f5c4694611892612543ab45058a0a14243084b79864e108c2394b738fca1f5c52946e98dd21d643e04b5791c212aa20dc41b02292d4e0d981b50f912cee28585090f892cce245848d108d10de3cc85e7086d2c9e4e58b2695730f8455c4b278022006c00c8852964b2ccc23a4b1d913e11ca21bc4370f912c5e24f8c149623127c34686548f431e8436a87c096132df41ba48b3802222ca520ca4514812ae65cc842715712aee5be847290d700444354ab996fa11d2538c4a90de219d2536c42f08621fc252ac9fd14a908b6116864694d3285c00d801100322232532c79914c1236e3e288db0ab529863b48b8a90cb00644324a5d8a6a152a52ac01b0032004443d4a41803600640088880945f2cd43e34a2b913e2b2c58c4a1381ee0dda3e7c5690ada1f3c3a8867490c715a42b5805b0a7214ec00d849285571aa4004c00910c60aaa4fcc15d1612044a4e3c4ad0cea26a63a8856691730ca445c498996821f1a435c01b003221aa205c5e1081522ce00d88b292df1dac1c4495f8ee61c1433a4957954a1a244e8493d93922714572492f881a02041764147853a051c14d492d954a08a452f8a7b12ca2b92491c251071a042c148c14b0522053248ec40d1635246e0858c5892330cfc1d5848488c70ad4231801a922f29f42c1898c9207240c53e4915911e15ec43949139336160c555491195762a6c2bd8992921f0d5c45d837715962212484c7af0b55240e2bc8a7892030db41b584da91e701d429580ce8d6305a43d786b091cf0d6c1ae87f491ab058c22a83d891a30d9422b87ab07a9232e03480ce866b101c19a8345119317dc056816307b122fe1b583da91770d5c1c546798cf21d1433e48b594ea0ad415c80111167006444d48af8082022a453c2f305da1b4c36f801b0022092a38fc40d0e3d0ee620683b888e31e4c238401d92ce0072449c9731125223e49d888e911b2534446488192aa220243dc94910f5226e4af8b5690e7258c439486d92de21b2435c93d10d521964b5886490b725dc42d48539282214a299c50f0a6513864ad84e08923016c24845af80b216ba234c50f08d121364ad884c80a7141c244805289c3255c270401b80361382008c01109c1006600c84e0803b298400e489394da0072447c98900392236509801c9103290400e487b93f20072439ca5d003921b6534801c90d726a400e486594ca007242dca710039214e4e3801c909b295400e44db89b60072248c4910039124e249801c89a3134400e448f891e007224ac4950039212644d8852906f226c41b44cd91ce133204dc8e7013500264738008907f239c4244537922e14da412c9171099207648b88249033245c457443d923a10f2156c91d05591fde48d87f6902f229c42d4815914e21b239bc9190e6d1ff649187fc9023248c44740c191e60302019c8f3006513b648784ec900f243c4804737922a1cda3fec9130e6d14de46485368ff7232c29b44ed917e13b2266c8bb0999030640e80c08137206404d47f79022026a3f8c815013500ce403803280131fec00447cd8d1a2cea38fc4db18711c661d48bf287730d941dc470d8a1621ca37bcbcb16f101960268064870b1de41c246c586ca2f62358c44118411aae34e8bde8d47272c6144659945e28aa30cc6d910d5155e34185568a67124429943c186ca0f022acc3650ab1001e1af80068c031a645f245ff874a2e9a12ec05104b914de24585368a33141428c449b890e126a2f6c50b0ded12ae28485ec8933121c24c449d890e1272031c04d00c5014e02984aa8a2f141428b4115809e0452089c04f022517f628886aa80f7015403d412980ae04a2095c057025516be1898b1084eb016413a427380b209ca138c05904e109de02c82768aa3310455c454d8a2217fa296c5110c0112be28885fc88d3124425743738a261c32083c31717ed036e2888372800b001406d810708d215f403085c5189e1fa451a446998be14b40304107800a041c23487e9184511a623484030a5b) (ReplayFast.packedGroup 6 0x1e3464684f50f721b042d88b48845f0fdc5658af706fa0dd46418c8a844b08bc11287f4989f0e9c1ce4bf998ae07ba5f5c36b0c6e08e45f54b1b8ed62fe2484c6e50da62e9a460c2b90da61be435c486f82d22422244c3ab00e60522029c48900a51da63b08b1a8b331df42cc46798c72316a272c50f0a2619e20c3c5b90f1a1ee448f8b41189e15d440085310ed2179449280230a9224a44788a610612061c0de850b009e183c30680bd09ca1fdc460851888db11b443748db8ed2236a127c3a5049d014e284805283930e940e447ed890e1fb23e7c7730f9d1ece20687b296372c6c58148c98812232249ec93f1279118e1b584629723337c5c845998b1216625dac68f17692eb61f88bac98eb1d6463a4ca18d1a328215bc6d7056d06ee1a081ba894f129c5d04cd38d36334a66bc69b19ad33763bb8cdc919f1df44674aef8eb22bba62dc36b18b52c463178b10962f1b7458b434588260d12590c77d164132f63be8ce6994f1a446534ca98db632a21a8c58706a11e863ac87a093d71b8c4f5495f8c6a257a457c7ad197913ee27d88ae8a67016c299446980b611a215bc23d056d33ce3a18745062a0c7435c4cf1881a06ac0d2808302ca216a170ca8d00220b8262fc58b18bd33be10e827299db32cc0954bc185720f6a5d1cba3178120a658387bc85c32a3400d801910b50b762bf85b907ee20a203fc07f001a011c01c82dd05ae0b841eb80cf0a0606140b64b7583a6168c2a645e38e8a1ce432b434b84d21dec636433988820d941cd41bb847e06ea127c6950ef609a4256824f0cf60d2c19c8cec849f09a434a824f16e9014e2f285e300a51dfe34d877e849f1d4c3a282690d2a093a3cdc69b0f3531b63478c6c99db1d4c22484ff015933ae3aa856699d3125c32d4ce78a7604942b84c8b991a322a0e7c39f039e0e6a672c99912fe0fdc4c24ce3880208d41bd4ce180fa068239ecadb15ee1cf266fc05700b20e7a66ec26508ba0e6a66dc29b00720a8266cc23f0545334e03884a30979334635d86548253089c3fa40e181c204a2127ccd107360a8403b844883930d942208409073a0e6c132826119a60cfc1a580ad1192072412782c08deb1d9c21786f50f8d335e0388cd584860a8a638c1e70b7631c2669c40903e61212668c05500b20a82638cc710c1d129e267850d0a1e129c25c4ccf80f20a8a572c077054511be0f6846f0776084417d8ae4825307240944ccd829a00dc0a84ccb8b721ee2253c03b094d33261b384908497003400b824a998f03f4077898e998716fc5a34cc188060fd45284ba98f1a2ea2590c36916412ed631782430476124433d49ab95962bdc1ba872f0f7521ae4d5886a87332ed41cc467d8ef21a54256867c997b1e943d78ba6993f0c5418c822086df006c1b744e193ba08ac4df436f80320044270836f0c2132363c786bd0f6d0e861d5834b06721124056811d074123d66468a3b11ea1f945134c8d993e3232602c5bf080603bc2c18c04993f32f451a85bf0806327c47a8a270d021a0c51c8cc112562cbc3ef8a3d0ebe330c4c18cc58b061e12661c34d075601e41518ac10446325c5064cc18f721e343ef8a3c997f21842aa4cbd91ea1fa45134c8d8f061ca43c1872302ee28c22dac5b51919327e64f89c091531d8c3c145618ef615823f6c7ed1152126264fc689193d23d647a8af3147123d65188cbd13821a243c485730afa15dc2c08a351466260c2568b8f0f0628343af812111ea28f265eca3107ea32f44c185810f0a1a5407e875d0ec61d943af8c111466283451e85bb095a09a451a867b0b0a17cc4d44cbd8d2a32f43ae87630eca28cc50684ad0b1209a463e867a997b01e434a8a3104b628d42c587850aee28cc2568b6491ff0ea447f4c09913e2b2c6044cbb84a20a7265cc7630af61e1265bc3a9023a054265ac3a9158132ce0a981c3029d32c641287f0995f1c94187463f86ea18fc3c14cad81d60dda655c2290fe932a6345862f0eb21952370c5d70dc21f020f9c20103e5329e37c8635076932964278a3283e707cc0564ca38d0628e2650c62f109e311c1da4c0b8d16302a64fcc9d0f061e2451c87630eca1d7c2b98a33141a28f451885810afa260c51a84ad024223d264ec76119371a1c3c14c9786ae0dd2437c4290856206c3fb886f192e16c42de88bd066232663c786bf0f6d325e3fb886f0f721ef43c7879116921b1c1984c9583d611ea3e7c4ad0f9d324e2bf85b90c1d32463e38b35071d09ee1ab88a5165e222c13d8472945f1dac33d867504a21bc45178bc0991f16c4646c7910f71322e3dc87b709d616c445b427b871209ec1ba4c8988e611ec635842903da2d22643c1d1025532161be8375190703cc4734c658446319218fc37d063e0dda5a3cb470f71320601b8043053d31fe3e8831d08c931c663888ec98fb1d443a288ce98f713d42168afe98f30fec2394c7786ce1dec13683a298eb1f043a5865698e712c40a547978ad215b45dc875503a613fa3cac7950f2d156e298855a8f2f1e5c5a44b0b86ae2c2a638cadb0a9531be2f2860c98db18bc33d4aef8d322bba635c42b03be11d2493c3e7124d2cb60a8814f03f6042240cc1eb165904f639f8566804b03cc012813d10562b2c56d83790062237a013c23706f10096012802710311ece634889306d61eca634c36d02ca))) (q (q (ReplayFast.packedGroup 6 0x160453a43978a1e14442b984d6852b1c5c14a868515021a2413c850f0156144428986e3151a18e45428bbd09ca1dcc3a587510c6e1f5413883970ae222a453c46e3852a1a145f68a808d0b0a5435d850f0a261b7c36d89e315121a14522832907f61b8c546866b193a285c542877b182d1b8e2878c0b10a91a1657a87e910aa143c289862f0cea1de4481878489af30dc48144cf87ee13d214ac9cb099e0a5436f880d15010a564fe87171396136426786df1502135c37189090d760a5450b8269125d0a5626c82510f0a29743f487dd148a2a341fb8865052a13d226cc7610eca235a267c9cb0d76136426789e30d0a1c5c38d8a4513fa0fcc5768a890dde22fc57ac50f0ebe1d845468c0b150922fe128850f0a1a14443c28a5d0fba2a3427a891f15ce219450b8261117e29e465e8cd310992bb638b87d70fc62a3453e875f064e1e144c6857312dd29762b9891712df01e45d0492f959a2a1246ac32d16911c6e26c84cf0fca1bbc3ef8a8d0fd229f438b871b0a1e1434193898d075601e425e865311a9235e5428269142d23563ef8a8d0fd229f41938ccf131921961ab842d12dd1b5e3178a2e8d0b219426c84cf0dde1a6436b8a850ec21e142b98685174122fe3c2857714e9219636b8a8509ae136457988648c8f2cbc2ae40938126191a2abc55710f9215664e8a84901b2bcc54286d78d261392342c7610f0a01e453a8581131919ae2808af909e918e63428af4894f15cc25344e38ea215c21c7c5d70b9e006a175c3fb18f22be42aa405380a6344c5f5840d002a003c52e82b505d61b5c1c783cd940a1a244de438f80a6344c6888d0a80a7103400a82b505d60e3c02988d507a5014e1c7840d002a0ad41758053066a0f32029c38f081a005415a82eb09c618e4173805304722c2c17a81631a1d014e00a84e3081a0bac19b838f00a618e41738321083e270c4df890502c6068407289bd07ee11cc332cb7d15b918e615a83cc89c70e3c2068015056a0bac1ec816307a724141e64053856a103400a84e300a60f4a271c38f081a0ad417583cd8dca0bca029c38f081a0ad417580530dca0bd2029c01505ce0c8420f8279071e138c19b840d001e297415a82eb0dae088c497878b0f560f340d381a10b5a174c072863900a627dc5268a4f141e0d5c332405384f21ec446b866b140e27cc5028a0b0d7a014a335c3f702ea2c72029c7670c521a1412a880d10aa2bb45a0866b00a61f2213ac30d04e90e3e2068015001e297415a82eb003622fc0b1838f120a0bca1c7c015001e2974369801a870f0e3c3948386904321f45698ae1124a2082689cd1317d60cdc17582b5002a003c52e840d125e229c3d68321120a006c0b186e507b20bd420f82e7044606840d380e51a2e34660638a469a2f0fdc55d837c9a23103415a88d5002a24142068015001e297415a8d109a2b27343448a929a27103400a800f14ba0ad419a8d1197d60bac4534d0f89fa069a686c7330e4a0e225ffcae716822c6c5ff87c8866f00540078a5d066e34344844337881a00540078a5d056a0bac36b82f505e608e468789d7120a235419b4d0f8f4a24ba685cb8f13e5303606e8a0a866f2abc19b8a2297db1a2431643d387a60f62231c3f7141d0bae00a800f14ba103404382eb08c52fae1318bea961700545f68341181926ae64e8a068daf08f436b82f491af2c2c4d58a0513e626f446b8a0693570fdc23989ab113d2c2e4eb8a23155e235c559492f86d60ad420683d507b6072c1758015001e2974482892f114d29863c68a608daf1b5c6854639954a27445018a1d14960fdc585410f86ae043a18ecbef12fd0bae15a8015001e2974206836b010e020400d85f708b218e445f87ad03960ee42338c9f063a0bac35c492f856a00540078a5d081a0dac11c8bed125e021c00d8639117e327c0e580ac9a1b1bb436c801a914f0bcc37288a69a171bac00d4b0b88e62df45854d098e461eda683c43312dd05d65658af702ea0dda5b5c0f911cd297620681690f5e24045b540e981d22972682c44307b1155e570855699ef1f0c67b4d0395a624942aa4d0182d2069a671c35919c533fe3ef87e919ee287267ec08305ed33ee3e483090f8933e63f28a2299ef2c0c67ac25b1431339e34b8656917f1eb445f4c8b8d9e195a642c2b105d9320e3d78c5782d20f5a44bc20100fa06aa30ac53b0c290c9e2c180dc822b10ec4138114852f2ac42168a1e84970fdc642417b87ee295c539895d046205ec1178c83113e10bc21888970fe2315c4958b2f190905ee118863b07ee09e40f5812d14ae29cc4ae872f0f161e4c3c7879106ea28c443f8ad3052e22844928c95112e0c84193832913ca05ec5a486c10b7a1ef20bdc3f7083e06b421581b914320d940bd89ad081a1adc1ea83d702d222cc1258c5b8dca2252125c2b50496316c44d417b8b7e331c0bd4c5b85622dbc15c8c5b1165320e54c823107ee107c52b8a7514e62574117889f192a225c1908327065227946418ad3124a32343db87b90d761b042df85b1135a2d240d68425085628c450c83650f56103420a83d7077231a41ea8169123a0ad445a8c5b1135320e54c8231083e04b453a8a7312ba2c2c1be855d06ea28646638a310fe60d544d687ab035a105420683d7077231a41ea8169056a22d444d86e5112a316e292807e98af) (ReplayFast.packedGroup 6 0x1d8422d817b0ebe1d741ef879f11f22a545278a21122e0b741fa83f307c226d44f68a39066e115c1b28b8118d210541eb886d077205a411f8341168600423cfc74b0e761d343cf87ab1612305a47cc76508b605ec5d2846304d22f6460088f908ae302460bca5117be289a604c2dd180f0f8451d4c018026002c00a897305ba220247ccbd901ee1d94231890907be05ec393872311f229440c585b916e22f7c20082230046289c4f0892507721ed41a08081188923e62c182dd07c22f9c51d83b90f660d0411f806911f20a725ecca4707ee2a5a5ebc3e116bd2ef637f867c9773291c1f08a30974b1f5c22d4ba1944e0fac4d340e18ec6038452441c9874a072402c8338972f1d843b18a9e888f0f7c1f68401141a27743d5844717d631a44464b0b8ea609a433d8cdb0d61248637f82690cf9244e3b187d7154103863b187610eba2cfc54f8aa104d20382415c45706ca0e8a379c2690d6231b2070c79f07ea0f844d78a3308ae0d9407086f28e630994056470f8bf221ba379c41107ad038607083a288b705ec3af897716062b1c3b18aa3049e1d7c563817b025a244c5298aab15320b7455b87310d261d7458182690ec62a8c256867b0c6e1d4c3a886f30cfa03dc4bb87270e2a1c3c415845b074617840e98c7118fe15344dc84110b9e1f02415c0f702f61ca43ae810b024a04e4308882b00e22b2c490829c8d630da4664417b8ebe05ec58589d882f71ac43f4817a958709bc0564a898022006400d88728d631c9c3948ac301ee16043588a89150226c42e2840317652a06602806094bb0064008801b00391ac60bd8ac315121f7c3d8858101ee1d7c393872316062aac540818b0b722dc449783ed173e088c0118a3d1562249422086b10d6e1ed43c482e10d761a0452e4b918fb62aca544cb0b158616043af8ab715122b0c563875f0e621d8c5518b030eba2a325b9cb7315652b0e5858ac29623213c02c84ad0d1a18bc29c853b092622cc2518b1109e6196c01c84bc96e72a9c60289b496171f7c0bd4ac38ebe2a62410c365180d1bae410837482f705ec3ee8ac282f72b0c3b0876302f62a444e88581173e1e245528681182905ee3b28ac30b0605ec52389c3141e03dc5858a5114fa062c1ef890907da10041118231144e278452687ab00a60d9422b8c6907ae1e2435b888102d21a043758a4096171d7c5b9417b958605ec4e682dd0fae275a0bdc5830e462e5c5c8817b16152e465cb87630ec22b0c3948b910ec61d8456183f7122e2dac5504b978fae2b0a5c8cb91170f2e1c54a4b9183d6160c07b88190f12302413f847a970f2a3c5b5c4ad18152d465a8878896bb1a445de4b518d022ef258ec69118412c2e5cf8aae96130fdc1f08463147620cc57ac3650ead2bb65cf8a9c95871d7c4ec8ac30ebe2a642c08789173e1a0461c8ab095871d7c529812d1556244c3af876315462b1c581875d15320b7455b8731173e2ac4546cca712ee1d64654862f162e128c1708c5917b12a265cf8ab0950b015c02d856c82f70fdc16e81eb02f529f65288a7d148d2a063af8ab714fa2a6253cc05714f129f607b85b9182129e602c8398845f2aac2ea89b882f727345398a5712ba2a4c0bd823108ea08bc44f4a7586820ee252ec49f0cbd291637f8676942f06f417f8064871f0db400e40a381460e3a029c0a300a50f4e05183d2849f028c12749fd81462e5a453c0a3114d0cde05183368743028c1d0436f81460dba0e4c0a303911e5e051879683e7028c0f94561814615824f5c0a316b9004605180108033028c00c48fb814623ea431c0a310c50cd605183349193028c464401b8146006a224c0a308910b9e05182e693c7028c612445981461162227c0a3089d1c6605187189397028c60d4905814624124c6c0a3172125be0518bb8867b028c19e48678146219a4adc0a316a10ee605183b88bef028c2fb40ad814602b24a2c0a31585245e55983f7149d1bae375891688c7118c511492f93e2100455b491981b615aa25dc08705da12ec02181aa8a3f2f9c528840113c101ae03584a10a3e130a48bc4a50cbd242666089b707ee269a481cba5156d04e607b81388de71a5425686f2918330041ba46358c6a1eb446048d78b9a22fe29c886e80f7031403d48a98d22149c25c485593d61b7c4f7471b961211ea371c4270dc51c5e1b2839e8dc70f8423a456f87c6144e21084728a231df41b289448a1f07f448c450d8a62017a26cc0830351135e2e387bc894f0e9c0fe8484872f2dac1be429586be0e22138c5e518e104f610e827081572d045e840a3827a144c28682950e2e1c841cb8917094e028c522834d0155129e48b8343015722a44e540a38156028c23584d906a50e5e09e898d0dc6135c3c2413d8e2e0e5c3ee856f0a26143414a87e90e42256c28780ab014614442b98a75094e15dc53c8ba1097201bc4b785690236123c1a9871b0c66215409e865690ab1c6c2f143978e2e0e5c42a8bd689cb1a1c5c744e382320e7a1cbc4e3072e1e12271c50f0a22144c3ae87610ec62a1453c86750242138a26cc7850ec213642728a8491531e143c48af50d122a0242aca7d0afa29d23d1c77d0f4521363a28220901b0fd45c3471b848a08f4426471796d21d843488a848ddf26a433f46e38ebe1f74546468589561f1231cc23f19f915c61af8d0689af)) (q (ReplayFast.packedGroup 6 0x115c51983e104d20ea403c869511fe0a841118321157615723b4c025032a25ec134876313222ef404a4725989e1ba63aa859886f3004400d882c832b02543ef8379032a1ba43178379163a0252374c589032a15cc0128b9f13290de60ca8763004a26442c58763032a15cc576876306f22a3a324c1210d91065632481948463118c09082308c931f7404a42318f3e0fdc32441958ed21ba411881950eca1c9450f8a1d0f671a2460f4725812a1d8c3d98c290e4913fe08284fe8f6715f404a84ad18fa2d423b4c6e9032a1d9450c8095095a1c9663e8b5c8dd308c43b18a9d0aa22e7a118c2310eca1ba450e857d0f121a043b446e984620de40ca809500d704842568599187a1a3442786c912be14e402c826f04da17ec24980ad00d60042324c22f1212147c4b984570f660ee4082806709ff07ec0a54379812a1d943b1875f0e4e1ca43ae8b3f18822a6c1bc84ff154216e43f08c1d125624944f3859f965e008c1ba85490f12088c24b868118c513fe3eb809486f329241ef879f07ee0fd41f983e1154226bc4f38a330dd2115c1b28b810b3e175c544423190622dac04a4195804a1d8c4c884ff0e4a08c44ca868904f206541bc88fd0c92125c25688a889ff009411889950d12263c611878886f3009404a8729165e0dd43eb80e08463009431787631322025437f88de812b1d8c3af80250eba2c0c4cd8aa3012a20bc4ec40958ebe2c0c012899b12ee1d8c5518121046202541a8c3a7134a09bc5d542318ebe00944cd876315461624581875f004a266c53e83a70ec62a8c090897702a208c44ec8a8100e61122118c75f004a266c5818a7d074e1d8c5518121029a03940a8805d12ee1ca4590835109fe2ac4344823106f221f4402828504a22eac29144ff96061d7c012899b0ec62a8c53e8121074e2c841a8815112ee29d21a8c3a708960d4427f4b218ebe00944cd876315462c0c090875d074e12b43cb4a7d8ebe1d8c551802513362c0c3ae882f13b202562c48094905f04844bb83a904d21a4c28d8b20812b1d7c4178ab10e461ca4344823114fa240c55b809506ea2b4c49287b90f12150c54c4a7d905e1f8c3af802513361d8c5518b03024225dc3ae8aab14fa27641d4826916131a4c28d8b4294fb1d7c558868914f92b0623083b8905f1d7c012899b0ec62a8c581812112ee1d743458a8d13b220bc61d4a8d875209a428d8b08905f1d7c345876315462c0c3ae8ac1105e2a32560c75f0e4e1ca44818ab7153215f456085b91256249460e8b2f004627c41ba8c650a912c86590839f06ce216a584cb0918d92d0e3cb8b098d620e7a560c75f12061f8455b4a81875209a41cc4a7d983e2a621d0c26907420a8253ac62f0d1a213c1da8075063602b2430c8610f6d1ea63d485f90fa9285e3d58c6893531ca41f68c491671269610281f7015923e60908bf091bf1a2c1da48bf820a2efa419c5f9117d20b600c888e903307ec056471f8e3e21ba3f0c72319951f6e24f801a8e1727ac560470584d20ea430e80ad0ea619fe38582dc88c30d240fd84608c8309b433d461d99be278c38c453384c22d12237c0a10415025639287290129077e0ef846e8a4701d4056451b80da0ea41348399073e2c2c64082e7029114160368ccd029e0b9c021829888b71874390444786421c8219cc47317160a02127caf7189505ee081888081c32fbc4c24025804a03843f0876301c205ec3af897716062b1c1278aa281c3038401281398fba2b1a070c0e1004a05ec39387290eba04e45818765167e28642c08a1310fe2c1446f84970b0a1a54256861f12be12e428d8a6885bb19fc2998676827304e43ee8024827304e40bd826901c21d7c3938729156e1d8c5518a990b02284c3c4887f15a62c1449288df1a1219044278ab0839317cc2c28695095a26a433d41398ebe009430188d281c3038456380250ec21f6448b40e181c204e43b284628273038458187d900490386012817b0ebe04b43ae837f0272240c3cf80e1045e115c1b28415039108be1178bdf07ee289a117cc0714a10726484851f17b217cc3ea87050e1625140e48bdf07ee001453a8a268393147c48483df14a20f8451d83650f660ee41eb808300d20d040b480cf0a462e9a070c76314920fdc0704139804a05ec3af87d90271062e5d083f507c2269209cc7b107be180c4bb8a5307ea0fcc1f089b9045e27c451e883317d60ee410183410102069c0b4816510b608fc46586190a460b82012c17b0eba116c3b08765004a04e454a8a21154e03dc2c0818b182216e45c8418b8fb62acc5b983ed039228e209cc0250eca1d8c22d817b02722a6c50e8269089a0e941cc8057049d04e6012876519fe04e42c180250ec6116c0bd8269089a0e941cc8057174a062c07b8c110b72093c550418b8ec6141209cc0250eca1d8c22d817b0e4e1c8c3ae83df0272286407b8ba514462a040c585b916e210042238223004627740418925067e30fa09cc269089a0e9419c839900ae1f6c1278aa107da28ca012c7650ec61d8422d817b004a2a9c54d8921143900963b082dd02722a540128a4e827304e416e85830ec6116c0bd8269174a29f40128505977a2a3a09cc2dd0eca283c50c80258e4e160c3948a1310fe2b4c45088f1105a05ec13c81eb103204e423d80250a0a11d405b8a16837f06fc3f942dd8eca) (q (ReplayFast.packedGroup 6 0x227c565837d0f06088c34082a28053037c0148a510f1a27dc4b78b670f2e269c4848ba90b7e24a4478840b1492061c523440b87521df409086b101ca01e40a88a4703ae15f402f840b0c1d1e5e4b78b670c9e2e14524464f8efa1e5a014c96f07522d9c584802885bb1bc416e402981be2e844b783a916ce1df409086b10f2e1c5c072807902a2075c5d280dd0afa27fc4ae8a5714e626b454b864f0b7e2ae42378a31005217f25a1c2690ef61a3c5da88fe81bf2d9c4b780df07522c263bd8717174209a43bd83a902422c2206fc0df0eb2193c237479787521ac4081879681bf037c3be8b9081bf037c327cacd1749037e4b783a90e2e2d9c5a180df08d22efc065c07907521a6c29984c1097e128c5e68c5902320544065898c81bf0ea45b386b101be11be12d8a9281bf0ea403c812102a21c5c2fe80df08dd17f61d48079024205441ce83990eaa2de4132856b0bfa335a06fc69b075201e4090815106ca1e94288898d05ce032c66b82a30986042432780df0ead2d0e4b783a90e2e2d9c03c8bbd16861e5c5dfcbc515391e5e1d481210d621e5c5e9810509212d0e1d48079177a1a6c2998bcd020a32cc5a1471780ae016405280a714f21c5c2324bbd8232040c0a740938e5e1cac0494b9f8c621ae2207c40f13b52c4629584c08f2f04843cb496f96222e7c5538b6715221dec4b380dd188230f42568599024225bc2b481d3038e31dc249806f029601145b484be9777096c52348b9914a2cbc45c438187e608ac1c089269767319c4e64b119742319c5cf8b6702422e943c186810efa34545ee84ad194e1cfc04a8b109757319c4ff4ba58f0a15f454a4b7596ea0f5a55dc16315752e7e5cf89a9993a274245cc3f5117220be417835d195922e65fb883108ea22e423d46b18efa04843cb80c50d62053a1f2c3e513512e862a880dc973f096c5cbcc9d13991ac603786b0972315443c240c58efa04840a7814d018a26325c5cc9d138520ee2bc80dc8bcf2bdc5d4421d993a26f20bfc365043900a61fa81e7083e11542298475015a227444f80af168220ec565817f06ee0df4014872f0172239c37a85e70fe12e26303847496f31d5435888ce96e722bc4ad4b7187e623f2237c1c508de11925b5c3e507c226825a8c26505312d1623a847301760c945fc4b4393d6335a59fc10502060072596c06d020a2c840a481f101592c8603981fb029120660f88818963b2eec502473194f21cc41cc4273923e24ac14688a504e510562e2841495db1b7c48282f6958f0c4c677432f88e611d41978bf8957707c40d04a898eb21b6c3e04a7d8d0e1e2205ac0b517f109ce3cc835907c21b8c5bc81af17f2109c05d8472843b08741394a75865a11ea291c0550a45299e36d8ce6936b096c4e6421d874608741ea49a9831627d24cfc3f5133d257e2e781a4924f0fcc194847284e70e8c1ea831304e524661fe85b5193223f445e81d91227078c40d48fd865211ea46fc10510f522e61978a6c906307640f187f0905f08941cbc39706e920b6041889a8f672f9c50483fb13b511464de83f713ad0f8e22889f507c6276a3cfcbd710f51da62eb808503551ca6493822f14111c964e7818713991c1667d870d0f891ba6081810511251906081810510e5167e0818105113515963c68cc2882b03f43c681770e6a017a0efc22b03bd08c6252804883bf15745be88b883931dec1378453074506561fa837c82730da429d81251232038a04ac6370c81009604a8761004a04e45534025812a00943ef8ac6804b02545cb8761004a265c2c480950ec2077c3ae8b97004a265c3b28a21032a2a542be8a4f158e04841d4882114720f843938729039203945d987890b761a044da8103020a01e437b8b2d0d6218720efc761012a1d745cb8025132e1d945108195152a15f45278ac702420ea44108a3907c22a0c533896d0e4e1a643eb8ab30b72077c3f089a9083e2494111839d00461d4c3a08ce90a9107261d4812100f2053a0cac761012a27540ca8aad0f662a520cac0950ec200944cb8b970b121d8404a8a4f152a15f44ea8025132e2b1c5cb87650ebe1c9c394875d032a2acc11885b90fc2307449589250b3e27b20cac0950fae2b1a04ac765004a1d7404a81950aca1d743748269082a1c140e480948dd310540ca80950ec600944bd89cf024217cc2c386c8882b065404a8765004a1d7420a8565967e15944c044ff82ca038a20ac41504d21c143ae876902420ea437444158e0a13fc0ca8095004a1d744bd89d713a2048420a89c3089a1c9220ac195127e27144e48095082a107c22b89c1139a077e1fb87230e521f842be85b9123e24ac60889a9051a229407f80ed08e6077c23a4415832a009420a897a8e0b02543ef8763032a273c0128991012a29243cf80250ec626440ca89cf075202543ae8a8114f2047438280730e1513fe3b284ff0eba025459f8025130206542b2c9bf0b1212b403c86950a5e257c26084ef14d217e42b2477f824216240a844ff8ed21d74416812109fe0ea413486e98dd20e7a379c2690efe1bca27fc095105a1da40ca89d10dfe273460f86811712162463e83b4882b048463b8a81032a02543af87270eba16242cc8c3d0d921d544e688530bc217ec20a83a30afa01bc13780ad09fe267407e8c7080d71624035482d8f62244c04a479f883e) (ReplayFast.packedGroup 6 0xb2c3db46278f8611ac3134115809e0452411c2fd0602324240ec24515d9049629d81250ad51f2e3788af08f830d94154812717251b9e2eb86e68f4b073c4f582988f2b12b450d448d891a121c3258a62862f0c5c1b941398efa04e23a8c6f10e411b9e37387c08def326446a45378a6e211a371caf719321b8a376c5c514551b8e565817506ee16cc5c646e18b9e340236ac16906f11a362eb86ed0f81189e0148627131e0c9c54846278052310a30cc5831846263a305c6430f05181e58a86c3105113b66358c9911aa32220f6c4a1009100a60148aab01b7096c54c40b98f1a13b2014c1ed01b6292c01480b91439167e2e289b085bb10b45738b4110ca1f1c12882dc81732aa454887850aa2280c2b9878d085a0fdc26c8b4117a2178405c8aa709db0dbc5c744d990ee247c56e83e18a8a312a1b7c42d15ce2d043e5886481bf10b423a8b4503622d4c59a8b1a81b707b450181ed1522292c0148a1d16ce10b41ab80df146a1e641f08afd171e03742a880db136203f46308377021621dc5738b4110ca1f1c12886670b3d036e0f68a91149600a450e868d01be28d41f0807915fa03742a88577171e1e645b3842d06de2a943418aa718521de42978ca70dee28bc2508041008a189c3a88a5d163e159c2e7889d01b611d40eb81a286df292c51a8a1d01ba154426c89e9083209041b744d987c21a6c3ac816f0f320d5c216896712ca29ec09684ed192e0ddc11180e509b21b6c53385e30ea21d4c31984950236185406d80e286df1a6c3ac86db14ce31d455e85e30c62173c2eb836e89b31a6c25186db0cbd037e0f68029143a0d5c5488a4b16ce1a3406f8aa509b226c407e8c6107ea1e141bb810b0aa221dc5738865171e094434086830b3f0e1455344d983da292c0148a1d085a259453d868d025a05bc26c89e907e608d464b887715a62b9c45088bb08ea06c45a244d9882201e44b78053167e007411f80830c3201242508a5d02d2173c0d440df80f228741ab8a91149610b44b28a7b025a1a6c06f80dd0aee154426c89b101fa318423c83770216075c0ec887715a6052c57388a110ca11cc128832105fa0a744188243103a0424068811289b31d643d2841109fe2a242e785d714ba1b5431884d90cae08ec00e40df94960fd41f989b113d225bc02980df003913b643b8ad3051a22840d78b4489b318c436a8bf4893b340c58a4337838e15320f6c02903da096c50c8a47152e0cdc21bc3f713fd0cde3c6842d01ba0cdc3dc86050c122c945e84337923e24ac5a088a517122f42168c35702ed0b3e27f805310f507b6346825b0f0a01e42bc8a4717ae10b452b895d166204b44ff82d1135a07b41ef8411059e28c2168c42d025a05bc0f383f5101a2e8c44e889f04a22b9c5658b1b192e2b745c7810b01a6088c016820f01ca1a040a582ad053a208c0648113035a082a0f6c25b13fe1a343c280790af2291c5eb842d025a26b40f68a3117720b3e21b8877113a2e3c2ae86e30a261a041118607064232ec5ef41ed84b627fc3c28551148e2f5c2168a7314ae2574598868d09fe1b8408588bb110a2224573888715962274499833713ca0fcc0f68c9718d611d42398233046a0b4416786070c12182c19287c910361e54456849d09d90cde03c87b1066e226c2cf823f0106012430c84a1116605a42e784d88dc313fc3d28b75152a2e3c579868115261d6454486db0dc2173c459863115de2fd44fcc23b1135165e03c814a886f0f843cc8357085a2b9c1468b4116360ef421b87c901ae165c4fc4b1f86ae2c7c5ff4c1b817e184a60bc243047627d427f887a82d7142c284816a917f104445f4c11866632125d0c72b0f8d1a363468a91149627440148a1d14be29ec5d08aa9140609ee3c6842d04f60d5c1fb8bb3125624dc49387b909ea163c3c187c70b821a845dfc6890d952e863468c0917421d64346802913a232745df8aa69813255c3c14be787aa2f9c1ed4bff885a2ffa603c1e707fa11d2600c3cd0f052fbe251865e8a6b14c429a811297d701bc024425986ae2b9c423886504b21e525f3c1cb02d92f7e3cc8571166a1f225d9c42d04f624dc5e8496f8f4a1044081836d02ca31a41ed82b9056225bc0d081a5010e173c00c49b586da05945e080188d1b1a345dd46ef85fa0c0462e838888f30fd407e866508e907b60f6832d08f102e65a08ae7095a1b2408580b88d1b1a345c846d7860e0e22346c9b50dde2f5c3468c6717bd1a3664e842d0f0a15f44ff8a97152a1e343bc84ad0d1a1b5a377cbb300521e142be8c9d152a1bbc5efcd150f051bbe3ac8bbe81731de41c3838b04a21cbc05c87c70bc21bc43774b758d922f7406d875516e9136608284d881bf01bc06f4bd7805233da5dfc4ad0ef21a34317867514cd2ed63a48cea89ff040c27f4ba586520fe42394a2b87fa28aa584c0fd15b928ae57f8c4a80a3013c028838684f70fdc13d417b820a05ea27fc36d023613fa493c3f31456249a4b7c1c508cd257e1948c78917f05a44af46758cf619d410b8c468f2f10b42138a0c89ff14ec27f464f86b60d7408040298052193c54c46b1846a0df2327c02904b62aaa205c09f08c9037e2518245117d00a60148a03149625bc5b380dd0aa2037c32789b081bf0fd44b383a91522154407e812100f205440eb8ab9146a144420f82e708ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19642bb8a330f06329c65144518ebe23dc3ca8463083e0d9439b8c3f0ebe0d9439b87830f0a1a0c34483cd0aee27542288645139e329c35148f78f2a118c2168427083e11ac4c78995130626044cc897f19ca30b4322897d12f2174c10a47958ebe189a231c42d084e107c231899512d2298c53f8aaf1526287c51b83650a4e1cdc4e98a0502c226cc0ff862b13a6109c51b842d143e26543af862d0d021a1c55681c916b22a720e4c58b024217d425681c90a461302231c42d083e11ac61b879507be1ca405a87b307ee118c4848b8106ca07fc0298b230dd223da3cacc37085a109c20f875f0f2a30065188a190f060d9439b8d148f2b10b43ca875f084e107c61d8c43084e30044ef862d0d021a0c3448a39138209a41d48343178d300620f87c306ca1cdc60086450c5a1a0c34489d5128226ec4ce863503fe10346418ac10c562c9c3a680870b32069c0b1852c8c8b1e343af88d50b8a03f43224c018ebe300261dc75f084e107c61d8c4394760d9439b8c3f861e275a61dc75f185a1e0c4fa83cd18730d9439b47958b161d7c3c186830d1228844df878500f215dc3ca8a2a986f11ac672898f133210b44c084271306107c4bf8c2d12fa30dc4bc821500a6103404385210942223c009894582ca251261bc78d0ebe331c46a85c50c8b05dc49589250e6a2cbc011837d0a9e19143c14c2d8ebe1b0c2aa8235125624945978b61162a0df43c287330a8e192a05ac7b3058e1ca450483fd01692d5e59d843d16ae1c1205ac9db134207fc02988df0169057e4cb815f12f530a6399864a90c717bc431486d93da014c47c886c984b277402988f911192df65be8b7097bf039456e4bd5813e14b25d7c6dd0cbd2e9627a8c4b193213ac2e44b2b8d8e1afc45e431f846a2caa112c3f704960894073831e971b21b402989ec8a4314843728bae96571b0c65f4b1b8c62322a48dc91b15b92bb634d8532921b1a744f58bfa91ff07e465b48518752115422989eb10ce02b40398bd502a120be3c683f7004a22e44958937099e1ee42da87c709d61a8445b882f15a622845d286ca909318bc3458b290caa0254421c047091d20d61fb8025113e2214498850108ea2f0c05d82fd17fd0c362c5807914560ea447f830d08d11cde2c583a900f214444148aec8d4f1a5c03784a318bd19ae3c683f7004a10b41ab8c9702ee21dc5698ae7168222845e187c90f8e0c1c0da409b86ae10b43c683f7004a133c3358c7b123e249405d8ae716822f0c58d8bdf05fa026a29acb4119f508561b2840d0d6e320c1bc417d902e22941fd832912be23f45fb841f0862013459a839a82bf1dec3af862701ba15cc56a87830d22149c61e84ad194e1a2404a84b9111e187c1bc84a51329026e21d809b104e214429a825d042a1cda07dc35f15ce0a345a0857102b61f1c18386a9171a17b4424890c80571e34313860307fa1bb42e288d503b2078c48f892b124a2d04452884300461f1c3e48501060210ec04d881311ca20d448585ed09961a9c255853116560d8c62a815f01f6153c015817c98432a84090899891b70d943d1839b11b6273a60fca39194a28da5ffcbdf17f1062e0c589a097bf06c45a9872f07152e361af8799171a15c25ebc0fd07ea2b724b6c16b12da28e43cc81b50f912e8e5008649140d06d623a8473017606d237bc3250ded1b8e20086e280ff134c03f45fd8b1217f21d0c77b0741146e3bd851a8d1f1dec347461d8eee1872297c6950a5d0f9623583e489131df424446f787f61bda276c3fb09d90b7601282dc80ff027c03f4397890e0e5a3d2ccdf0f490dbe012836e8acb100c2b245fd8efa17f21d0c3a507412a360128ba28f831df43e046078802181a20ac4030829141600585048a37002c28d468f8d1e2a32596c05319e1243e012890e961700943c24af1881a2bc240ec00b1039299e0058b2c8c3b0ea430e468d8e922c2a297c5890a5d048e1b481228833106434646e188221b82154c365055126d63ac8a6687cb05bc1f248f9881a26d2379c7490de512261d388f8840b08142444bcb804a096a45dc02511752ece2c38c50824b1df409246198c0618620e4c36503911ea63ba87a890571ddc41548218eee208204ac77b0129215631d8854827b0c4c09e46e78eb21b9a076c0ed16eb0d741bb4b1f918e2802093c057024e02b21cbc397163e0dda59bc8c715411ca6235872891b709a454f40b5881a2cda026c04d016921763be885c8a171634255450794ee14c428345098a122dd2283c5070a16142446d41b5836a2fe25c9c1dd17950cbe48f892b168222941978bd0971b0eec5c4c21304b925161ec82b1128a069a5bacbb314292cde02981ab034a020c0b2887a95e3059457881a4966b09441404b318f5e31a2592c7b912562494597802306fa0ddc11187350cb6125c2a74b23915e315c5d34b1f8062239a578c5cd0ba626d64da87ad00310cbe5fb8475036a0cba320ca0114ee296c4b08161135e014c3204aef80de30b20b0c78d117224ac46a4123824605840714ae58d3a27ac57280ac938f1de44e34aed88d228aa186c69d00f2162c14f82a3061a27ac433811f02a12a260a8826510cd237e08188de88ef0fe40f1832d08ed28ae34e8b6492df161c61b48d587fa2c8a456c5b30f71152e29885770a9520a63bd8b3685971e344088af702b6) (ReplayFast.packedGroup 6 0x24ec30188a5165e11ec0ce81d717f224c405780b102be04943128c830f82174c1bc89eb015a1b3c37e8bfc855b2cbc0ce42978fea239c11387fe842b24ec2068053042a174c2908087094a2514268419d95ee13d462586c70a8a0df411986e2824b149c3be836512f2049439d873f150a057c312856b0b9a174c0c8812706f20af41ee415f8d3217842f785f50f8a27ac378845b0dba1b3c1bc41258a4e1df44bc897f0d320d940af8625024a17342e9819d06f221e431887ad16361d5c121823b0925057e34c85e10bde17d43e286f102be088c58d837902fb127c5d7415f902a2cbc16a837d0d76039422d887913d502e62138983085a26041b2843100e226643c6898b130e1d7c3ca860308d609e44bf83b1045618b434389970ef605f449589370f0a13d46258c990aee1b1c2d98b5680e326643c6875f00561e54186891f12562d0445285270d2e02e44be86df00e21f1c23986f1088d01c64cc8697061a249401185c50f1a10b44c0807112f60904631849712fe03f45cd8176817300ac4cc875f01ba1a5c3ca8527061a24ac452891f168215dc2b9816f0f1a262c49c860301721bb45e887c708e611dc0eb81d90bc21bc419083251036189439088e909fa142c2ee40b993320c344958b2f114a1e344c58987127210c4217897f02ee0654076835b04660ab43fa8813016b20c453a407184f232740af402b88a200ac23582eb00562a5c03889cd016a2a4c4ae8a73131e0a5c3ca86030ebe1f0c23589ff0f0602e450c883515962bdc64b83318c8613d205cc7830f0a1a0c54a807901710bae5ec89fe816b00ac4c782970f2a01c43f180b4817315cc1d488390e2e23fc38540b5939a05bc549875f152e1e341fe80b913ca0d0c4ff87830f0a1a043418573152a01e451584ad196a286405a8c970446190c14e84cf0ce619bc16e891e81732a5c3c68a930ebe0b1c2aa891f12562d044528bd10f8e178437882eb08ea149c34e80790642075c62f87210c5613e456b407180562fb4549402b8f2a01c40158a1f06c2274c19880b907ee281205cc9950ebe1e142b98577153a01e451584ad155a281405c84d886c31e543f1802b0ebe29fc0388a1f14c62abc13d8a0486631f8c55741ef95ce2d0445284a08057114401540e1940e12b450040b590ee2b4c5738b4111421282015c385052e01c45f680e10ebe1e5401580b503dd04fe16387b2816b04fc316868307ee0fec39489a113b602d450385cd0ba618d452a413f8ebe04fc0f7c9d70f061e1434184c8827f1d7c301806103fe04fc44e889f16822bdc5e88c4b0bc216b4315413f8ebe1e142bb87830d061e3423984750176184409f89371262222c57b8c4b09ea14fc31e87fd06c20d8c1988099104607bc0898b4b10890cc605d833110e221d4412883f04ba07bc0d88386827f02ec3e38b53060204fa308c47308ea02ec3af8555064a247c5738b4100a205ac5ff402b8c5a1a0c01583fd0c2100ae322860308e611d40f181d90056275c559858b00f228ac2568b3680571d7c3c6830d0056247c18089888c8b1d7c44f8af7061a1e144eb84c9956615cc2bb80790c922a82015c75f01ba0c342bb891f15ce2d04028816b17a210ec01588e5099212aa308c3f5141112860b580510ebe11cc23a81e303b21bbc5644385852e01c45f680e10ebe1e544df87830f0a1a0c2b985770cb22882186c78d11a903863ca898117da1f8c4c5898712721d7c301846b133200ac4bf883506ae03843c28acb15ee0f841bb402b8f1a1d7c1fe88d5123e1e0c34180fb005501c62288070832b03f40ca41c98b321cfc18640718ebe1e540388645039225ac4d981ff0eb61e0c3c286810ae615dc54e8121061a2ab464e88f713a50c363be8ca70b3230f425687550e9a14e445480950c22128400841c98c8a01c43ca846b03921b24117875f0f861e0c3c280610d021a0c34485730aee20e418689d7185a0e12186c68107521c5c2938079061a23fc2608c5f177a24340238490870b25044ea89bb139e118409084ad070a2ecc56146c98ebe1e543c1878500c21a0c34485730aee26f41d48ba3140201e4515856317c50726038875f0f2a1f0c23581c8827f0cc409f81ee83931e0c3c286810d061a242b98577107207241d487170d9107264ea89cf095a149c0e4896e8d93214446d464580e21d7c14b879502de1914557878d07fa1bb406e88d503ae15cc2bb891f12562a745a088a50efa048429387c70f9211cc3c186f10bc20c84340862b0ad61c8429c84fd0bb9191623587370d9223d411780fd0c8a2ae458581d70ae615dc5f68c2113ae23de1d48b6c8d931d7c50489f50f1a03743648c0e8e6f0d9447b83f50c8a25cc2c58bed13ae1cdc34e885091ef1d7c504878d01ba2354364c5730aee247c5a087c90f0617843418ba280e31d7c3ca89950f061e1434086830d1215cc56a899712f630f42568527098222a404a805500e2123a351c0130016223a32cca1b00f219262568a2a88c707243244297852e11463f18794852f10b4213841f0f2a1d7c47b8c010f2a118c216875f0f86114414b8a2313e60fdc32280dd134615dc2e685d3143629a43c18ca70d062882228c75f11ee1e54213841f08a228dc06e85730aee2a743c185110242149c34089d3193a2ab40e486c888a31d7c3ca8463084e11444fa88f501ba)) (q (ReplayFast.packedGroup 6 0xa7410a825111160e2206fc5770f1a09e43af84d90f062b9c1b7886501f6094460f40b18f1a1d7c4a58a0d13ba0d0c10a89f3114a0b141ac847308ea06bc0ad817701760bec5fc409b8f2a01c40158099016a037405c85770d3201e462f849f0b1628ac353805104f21f0c23580b1013612b406f8125061a247c0f7892a824b01c403082cf13b5037e3c6875f05a213643c1806116820dbc5e8886d0bc2235a058c58b00f228ac02d869918be127c04c86a713ba286c36f8241068605b4256829d063216bc13b846705e2014c04f808a80a301440588a3b0f3225c4543802b00e21e54301858b00f202645158a2301ba15dc55084ad156628243af878306de21dc44e8b0901bd02c60288a0900a21d7c3ca80710b1601e45158125144603742bb8aa1095a2acc015869918be125c4b88a6b150e02d43c180b101fa2c2423c887710fe078c0ec836f160a1cac396854f0b860962058c79500e2162c03c8a2b00a2049451180dd0aee2a84256802b0d32317c24f88af0d4e25cc4b88a87016a180c4db81ff09fe2f3411d80b1113a227c5738acb123622ea058c36b00f21f0c2358473168a0c840d6829d04be16bc23380ad07ba0f540c688f280a31e5405a81250c06037405c805105aa0a3c4a387950c0602d43af812501ba01c405c805105aa0a3c015869900f2317c24f8573145615dc165816f061a1bb40ec891f1256075c0f18b41114a02c216ec5dd11ca142a165c6030ebe1e0c4fa80e106be0b7449b8931114a0b2c23942dd8f1a1d7c5e887c70dea199c57581b485ab1e54301812501ba02e44a58a11141a27cc3c6875f033a0d6444f893102ee0ab623a8b5316890496038802b0f2a02661d486990b161a9c03c8a2b11fe14cc02d89eb179a0a8408c8a8880a31e543af807100561a6405a81250c06037405c80990aee01e462f849f055a0b540b7805085ab1e54301807100561a6409280dd01720ab414783b30ae601e4515809b0d4e1f0c235806103fe13fc60b894710f60dac3198c9f08ce06b42fa8b450c56227c2d6824e855b1e54301807100561a6409280dd0ae601e45158c5f0a4e1d7c05c85770f1a252c5088a1b095a28844f9819d113e24c42398bd10f8e1bd419086f1036a1c842e280fd0ca2193459240b98f1a1d7c59d8a15168213644fd40998f2a180c05a80710ebe00ac34c812501ba15dc2b9878d00f2317c515849f0952016c05c809b095a0a3c04c806100a30c3437681d9123e24ac0eb81e315ce2d04452805101632f4423985e1064a18ac40d85dd11d2142a04cc69900f2317c24f86a70a4e0ecc0ff84ff182e281c43d80b10c5617bc2fa8099003627ac49b89350d9e19e4390888b100e09443788d0d0cd90a3e3c6875f05a20d5c26c8b3315ce014441a819d9596067204dc5770f1a09e401587950c0611a44b086610c5e2804335809b09b20b7411186bb0bc502e603c869918be125c2bb878d0ebe252c4f980b91346171418680fd02ee249439a80230a9d049661c858b00f2214402d8a2a816b00ac34c80710f2a107c213842d024a02d41478a0d13be0ea436f824114f218041568c6300da3162147c79500e2109c2168125016a107c01587c305aa25344ee816d8686090436f86990b16149c03c8abd0e4228ac5bf831b0ce2219c13b837308d216bc00b836b00a6137c14783dd0c5617d40b642d5883e30e2156c3a914f21a6412086010bc601cc38c4125883e288c61c8a3a816b109c0928a2d016a27d2092c78d085a107c0388125016a27cc20f8511032303742bb8a00824b28542888a770aee141a05ac78d0f2a01c4213842d032210bc09285c5061a03f40bb892b124a1cd44528b2f0046153c1cb80b514d9064620f894b1872253a092c42d084e107c038875f00561e5406e8577024a02e44d18511135d04965068a33075229e42fe40b983fe15cc3c686990a4e1a9c03c8c5f1456127c02d8c391422286c27f888d0162189404c8937055a24c2058c36b0b9a006c3d682bf07aa06441ee40998d3217842f785f50f8a006c4f586f10d9e1c82038c79500e21f8c18e407188a21d7c01587950f0a15cc56a807112f632744cb8779095a329c30f88a9093e0de2038c02b00e225f436f87950ebe262c4c3899901621e142938ad50ae61e0c340878d0c7609041a18c63042a1c8424f88a50de211d43e381d712622bdc27a8c4b0b5a16cc2e086250d9617bc34f837880e31d7c3ca860300e2262c4c38939133202c43c285770f1a02e44bd832f12be327427a8c4b1932227436385b3099a2d045ab890b0f8e02642f640b98f2a1d7c4c589871272266405887850a4e1e0c340893b017206b44f58215024a25fa10ac78d125624dc27a87cb0f8d04963c6875f114a2cbc23a819d12622d4a05cc7950ebe180c038898b1272266405887850a4e2b542bb857312f200ac5a288a5024902c603889791332262c4c389390ebe00ac3ca841f084e10b42188983130208544be80b912f625fc06e85730aee2b542938125165e02c4076832d14da057e14b80ff81fe08cc1be41258d321e3449d898b130e180c495893709ea312c64c815f0d761b1c2d685b3087a189447081f5095627ac3a887c481631e543af8939130e262c4cc8427086210bc015807112f2107c4c1842d130208544be80b912f625fc06e852715aa15cc34c83650f1a) (ReplayFast.packedGroup 6 0xf7c235812d0f66252402980490762037c1b283c108ae234415486b7139631a4641890510f62954292807f18b5012603287b30b020f7c0c68049032b0d940b6418d8b02115c0b641898352030c0d2404980a6252463483d519060f5c43d82b1057229540b18083015a0d0431c84f309f2232c0c0804880d314e42fc856a809301a411f804881eb16940d040959616282a01dc6910a4e16142568c3d1152130404a803b091d019603280f482ff168c29641798ec22c72032c7d700ca05e203bc077097905e60b08a0880cb1f74032813a82db1e14334802513e504ee0b08a02822b115c1cd40fb95fe1eda032c58100ca2bec391878480cb019407ac395012101960b0806481d328d42108a1c817f1a1c3c340b5936e174c554406580ca1f5c5044065872a0194048c161141501960b087b101221eac394878b0fba037c1bf89fb140627d4211842503d616e42bf87b9125223c43098925004603a4495880b04b603ec5e28727017e017c08a80f5016a019409d416b839a1694257409182c21f7450185b90afe07ac06f8777083e02441f3879304b62d1c3b085e1140e1bfc3ea40918fba280c4a389fb1292037c1bf87b1083e27d4048836507be0ff43d988d107ae26845c083b900a605a40b28a55069221ec29286e500fe24720b0c581161504960558ad881bf16040bc8b0b13e502d649588a5101611ec09d827f0f1102460f58581072a03ec17f80b50122037c3f0878481f7160464a8785113e2bdc3f040b58b7207ac2c083950fe610fc44c80b5113e23b460d8c9481c3170405c40df8afe24ac494880b11e22dec0df8c9281731b1c3de40b595ee02ac56d87b90f7a1cf4245878f09d21fe2055c7911159026e12f822081330c1c3e340978f5a2f02028c1a9034a021c0408b7280971e543f1875f0f0a012c2bb8aa100a2012c4eb897300e200ac3ca858b0d2e32745598779095a329c0e48ca10c3e1f6c454404b8f1a01443af807100561e542c585270d2e026c04c80dd0aee012c186891f12562d044528bd10f8e11cc2f086f106421c8436f89bb13ce32744e389ec80971e5403880dd0aee00ac34b852700a2012c4de80ab06fe3274500858b140e038404b884e815700ac34b80710f2a28044f9858b129202e204bcca117661304135852280971e543af8071013203742bb809b00561a9c34b858b00a2180c07d816101be02d40558c4b123e24ac1978b41114a012c04b894b12c232740e4896c81571e5403880dd0aee00ac34b858b0c76018464e81ff015628cc5068c1f147201640e440b58f2a01c404c80dd00a200ac353809b01f605842bb8125016905863c6875f06fe0d5c26c8509166609ea092c79500e2026c01586a70d2e149c0288061024a0584650805313b905862c5846281f71d7c30189c9127e26744dd80dd03fe15dc4e780fb13820d640558c4b123e24ac1468b41114a056c5e8847305f606d2055c75f0b5a15143158b990bc202ac43b40fb89fe014c429409980561a5c02880710f2a10b404c80dd0aee03ea04cc42d013600ac34b878d00a201c43ca809901ba1714186817701fa15dc49589250e6a037c59780230a9e065424b84870446318c4dd894302c102662168427083e026c038879500561a9c34b858b00a203742bb809902d61e5c5198b7902421df41d180590392327451c416b885a1a9c34b858b016a01840928779109e12b402c861f1152072424f8c24824b018464e84ff171902d64f389af0c8207fc0298af110e502664df80991381026e015869700a201c43ca8603013603742bb816b02da037409289c9016905ae293878d0c061d7c0b7830d0dda076448f892b03ae078c5a088a502d62f443e3847312be17843788301064224fc3158721087613f416e416d8ebe26f44af889d113e2d0457b8bd1189601842f085ad03fe18aa092c95f0702227c2a2824e816b03743c6875f127e27140ce889f12620ab204dc0710f2a00ac353858b00a2180c2138431085e026c3cb89c1129e28a451689f502c203742bb819d193a28cc41c812116f202d204dc42d00561a5c3ca807100a203742bb809b01f727cc2c589bd1292280405cc1c91355026e3ca807100a200ac34b842d01ba15dc06f80b90135037e2c589591392285453b81c9193a2a0a05cc42f08621e34186817701fa24ac1ad835d114a2cbc1be822b046624f40f18a74813703742bb842f086210b4163805100561e54301809b09c2252c50889bf14360674194889f10ae32745b88a21009a2cd4427409b81ba15dc2178431083e00ac34b805100e21e543018365013208ac04d81210efa02d45658af707c20df205ac22b0652227c42b8b71009a0ce204dc22b065215dc217843100e200ac3ca860312c2296c0ce8c9d113e215c41c8a9f16e218bc5fc804d015e0ce41408057023a09445f480ac81330d9435386970b1625044ce89cf03fe04843be81c909fe0e8c4298633042e026436e86cf10c62c9a04cc3650efa04841d18ac70cae197c39d873f02fe0f74467818918e50146038802b0f2a02d4028809b10aa27bc1a186990ebe162c293807901322dfc3908a2b1446282412886f10ce212a44328ab31112221c4038933174219b2058c8510a21026e02880b50ebe00ac34c80710c761e54301852700f2026406e80b9013602c406f869913b627d4120834306be))) (q (q (ReplayFast.packedGroup 6 0x12a1d1c6610b5d09de330827686e719dc02541718cf6012a053c6ff00950296317804a813b1984234405b8cc20dca02cc68b0095015e3678b9e80ab0d5c58982350aad009e343883c802b1c4c3ea401381e6009a005c47700ae1d9400a800b0026226c3c186810ae6016c02a857d16ca259a02bc94d014e02741d980570eee029402c846514f225dc00a801300161dec025877d01ba32741d1891480b325244a6817100ae1df44b18059129a015c3be84a482e3253402b877b00961df43ae80150016004c1d283a71282245405f4059894e2c2a02bc1711292253402c80150016015c009889b09160e7c3aa84770ae62a142bb8962891700541d381610d4505c604e83b3002a002c009888102e21e7c2454171802a002c009885b1102253402d84c912ce226c024893b12922c2c2bb817112c5132600a800b0026226c2be8476894f015402b85730af205441048966894b009400a8013001624543c244a197da20ba1d1c3a9128105c62f9896e813b253405380a5013a25440b883a28917019444d43a380ae016400a801300160d941d184411102029c052809d09161a8c0248b6e8917015c02c882b12ee0d941d184410ebe00a43af805b00aa1e0c3c286810ae62d920b8c94d00ae0164052809d014e25444158977002a002c009877d02e21104440848b12e6252405380a5013a0fdc0328b6e89170054009800b12c61f8c00e857908ef2c2c4a44171814a02740538951129a1df44b1817100ae016441589770af603720b8ca790ef6012c3ae893b0752326c4a0404b82e22a9c02587e9149d11460768450863308d418c43c1991a16d456e8c9701f203ac1e082290b8e2b62025ca07091611ac48b8477025a05c4553804b152911de23b8a94891705c43f18aa6890f03bc012860b06f911de23b899688f301e4090877f176e2692004c799001111de0b08a0688c707f41d580790b12054a22dc23f1821114614b83b0887b01e41d582a28303060419c43bf86b20fb41ba4331804a0cc43c1438988121104253430380da33520dac261036909f60f983390562060c179425d86b20efa112cac9044a1fc20b8c1711529084e3c885b10f6905ce0f383f508f505c65e58a068097012c3ee8ab481831e4c1f3842106be1d943c18785087e24ac3dc87b709d600044428ae7102222741de83bb08ea164c352860902e21722000c79307ce1d943c1843f12561edc3dc84eb0f0a10841af838b0712111c44e88a3051a0ef41dd81b701ae164c18182130d4a20dc56c843d169207240b881731096230c000825d04fa145c060444788420d7c3b2838907161e4c1f387b70f7213ac289847505fa09f405d8131036218245648bf90b6a1bda21fc42106be1d94452888b058a144c23a8389077606bc17e80bb04fa32c45c4421b877a086c3db43e18f1a0d5c3b28add10ee2b4c4928c8d0f6e312c3c186c10c7a0f842e44435881a0ce40d3406580ca012a1b1c6cf0dba0042125c78d189614d448f419d833a092a01dc03b13ed0b5608f814a807700ec525817b961615f4523403b804a00ec6298a4681cf039c5ba403b94a20b8c4c2803b045605ea092c0ed024905ee4c28603011a0b544f08a4d148e1a2c3178955000a1c541da8c268077294468c8603011a05ec1678687007505ee21a822e80772944301808d1a321f74529878d0c5617840128a3f0076289c1b1835910ee2b4c4608b41124a1f1427a86a1087d00ee301808d1a321f74529878d0c5617840128a3f02f6278401d887715a62d044928c4b09ea326421fc4eb0e0a16cc523403b8076291a21ac51f02f7014c0bd840d00a606ac0d2808302ca22021fcc0790d2a0a7a1f0c591108d0f063de80b1804a182a01dc7b10a3e2784012895516b6202450789850f061e1434085730aee292401d80b1138500ee4aa8c9d0076293a1d8cc9901c202ac45b4397804a14e42b3861f0bf200a21cac69b17dd0aae349868d1051084629d811b0ad9056e53084030bce24c2089c38d071206f4089400985d600b40ad83bd0f8e1aa410880d50011001e175802d0866001c2b8815b0f8e034c10782aa870f1e0c1c2c0250ec628021c0c2cf1415024e37580930e6621821bcc40109390dbe111823517910d8e513822f15bd0b661eb82d907b90d86400855a86bb22ac462433190ee247c198837480e301c44c741158eee04520d9c1b300990a0e115835704aa0a0c3ff434985720cd41794339881a07cc1588d04865f00944bf43198d8615544958925165e2d846148374861b0ea44c983a915e62f144cb892113210c1e3bb839b0d56278a182c2bf07a90bfe34082ce85d710d41dd83050f8d0b8e012830e85bb1dcc52242d5993a293a167c0250f050b2e1ee82e307ad0ab63bb86930b6d04e62b9813912210aa6676814e851f099c33f427f8d2e2c4213dc207134a00a2048c091026204d44874091812211d40978664835b06b4119824a84bf10a41928c7884b301243ee8a91049f27fc0f7c583161507ae2c1866883c71bec45941c988422eb457c8c06837f2ce45838b00836b08ec14d41ad91ce0ddc0738296812311d457488ba80930e540248090833b08dc655418d9796276a024c7d70091037e06f899f13b5037e1fc83f31341012603280490f561ca2024c06508d601244848a0900ca0ff44d0404980ca1ca40b083b300ca) (ReplayFast.packedGroup 6 0x18c06589d1021b1a1c16740638d2a2c2a02ac2bf09b9005613483a5069a1aac22482aa80072c2c00189d100c61a644f48055083e0dfc3138401004a15cc5488551184601e400a8133098604c408681131362150c5848ad3124a312c55587130f5104c603c86990986147452e86cf0c62197c3cd81310476090c39c8029003a0eac08d8615066e0542099c0790d320dfc0128627092e128c24f811314ba1b3c3188131155600a4219878d069a0eac51a82d117f626c427f801c8263107c3ba86fb0f4e1f5435c85fb0fbe1904525872101d214ac15e80ac82270dfc3138025021a26c458480fd021f1714010410d80f204341a683ab08c62fec59f410d8a72292c014870f01d10056548841f004a189c3d880c70bb611ac07480290f561dd408685d90b361ea403480150e061c5408f84c3015a19a425188f3071e067c641410d89ee13c4261406393d201540128aa50f0a189c20086c3046a0d5c58a8ad3124a228443e8ae114f6297c4b28c990f6e1274303872b0f222aac32584e70a861f7c45e85c9149610ac21486f7122611ea001c2790006009e4ab82ce800700943c289e900aa2a4417f80030c4e10046158ad3124a21dc5a0802514be15dc60a8aab0f1a10e464c80e101562d5a001c627080230ac43e880510ee2b9c1158357004a29ec4b2868704aa009c1418285071a0cac19181bd02661fdc21d880f104e2a442bb80630006044a04cc633092901561ab837f0c4e27a420080250d220e2c5e1825104a6026402a8aa50262088c1198699021a292c087847306420a6c14e8079075d043e313840114f6297c4b2889f15962bdc228410d8c4e00941ab838b1786026402a8aa504ae09440858a7b14be25941a6869905360a741d58993021e043454d8acf0fbe2aac33586bb1656178c32f858d096e127c2588a5d0ada1cfc58d41318c4e27a401283570d220e2c5e1825301320154552825114f6297c4b28b5b15a62284492813114961a8c3c2405588021b0c02a46a38d320d34097869598462a42097c3ab178d026612883570c4e10040128a5f08d21a54555809915a61ffc1bb8785044604bc4c98b0f005102663c68025124a24cc04c86928d2b0d5c3138a7b14be259416e8aa5162a2b4c450892502623062129c691178609441ab862713d210040128a5f13a230ac420825310ee2b4c5a089250d262aac60482dd80b2029416e4693880200943c68bd10f8e326462584f50b1e13ac3864691910a2b2c57b869081ef03dc54846918c4e27a41ab87ff0466189c2008a7b14be2594228c451152104c6200802508e611d412f8785193202ec0d8813110362d142da88bd1656135a100c9b10c4e17dc100846b14061a3e0028a908d1b0cd431b82db02c610d2345c3ed15a10dee401837a8c4f189c501467f895a08422b0c683014e158233ec683059d19ee2a88b0a8a230d5c1ac8a1d146a115c28846798bee0f5a33bc3ff0d6119d62448a348c4f2aa431387e5149519ce08e8398871f0dac1c74627804a2aa431388d287f30ea413483f88ce30474056466f87d60dea1cdcc3307350aee2018ba881370dac15d809a8cdb005c15a805317cd19ae3b5840109ea247c4958ae7165e22ec56e812f0f09002e0058c0288f3002c23c41818016060213ec00b04f910d6005843484f7002c13d434980160d2219cc00b067119a60058818860f002c18346658016210a028c00b00a11986005890c8cb3002c57245e78016179a065c00b019519460058ac08c9b002c38f4649801626922d7c00b0b5d0d4600583508743002c1d04591801616421e9c00b07a5191600589fc83e7002c0f9464380163162290c00b0a41190600589ea8c7b002c4804637801623ea247c00b091d1256005849489b7002c26d463580162f3226ec00b09b9124e0058492866b002c19a44d180161342317c00b1191001600580048893002c22442e780160b9a315c00b13c511660058458889f002c227461f8016241219ec00b06791846005895a8773002c1dc45f7801617da056c00b0159106e0058abe87a32de409083a7199906162b98b0a80ff002c20684f109fa020c0b1818511f612ec17b8ac505620f441e7807f0159013e027841a8c1733fc507460988d617f4447875f0f861f8c01445fd90f6009409685fd0f0901de34e852b00ed17f6447858111350c5e2e280fd08060c5c1bd887f15a62c144928b630f750c5e3978735169d0a3e330831680970a3c02543f987f2012a155c2ab00950ab6156804a85bb0b7402545f9996a012a2f3c84900951776414804a86970d2c02545c79686012a2e1c675009501ae035804a8b6f2cf402545b18de6012a2d7c70b0095168e540804a86a30d44025459996ba012a297c52f0095146e28d804a87430e8402545918d1e012a13ac66104e915fe31a804a8ae3166402545618cfa012a2adca2f00950ed61da804a8aaf1f3c025454f9942012a29dcca7009514d6605804a8a4b29c402545218ac2012a28bcb290095142e5f9804a8a132f9402542d385a6012a283c7cd009513e6427804a89c32f74025426b84d6012a137c26f0095099e133804a89b319c4025426384c6012a136c26d009512b6256804a899b1c0402544c98df2012a253c7070095129631b804a84d309a4025448b8ee6012a23bc779009511a634a804a88cb1dec02543b38d22)) (q (ReplayFast.packedGroup 6 0x1b1200ec10f00ba292c001833f00c6192423f82b1003a1334169401d80ba292c1d5802500061e0c3418aa500f21802003c05d1496001c51a801d011a280a00ec00300a6104c0f9833902ca060c22d801c811b189c0608002800f280c04689930c4e0fb41ac800711222b4c09c400780060174525833f022e03dc23f800681ef0d6431383ed011a264c07b868b12562cbc09cca13152103de046899301ee045c1ac862707da1e4c001805d1496104c19f81bf0b5a04e424281a5074a055450e83bd08661f7c5554139800601745258413067e1aec31c808d02de07cc241814d154a04e400e8239055d053612082ef06261a6c14d41398c4e00944c98a7b14be1f7c555878518a60f8409c8a1c822f0d6431383ed0f26000c02e8a4b082605bc19f8a7b14be039458081bf15a6249434586bb09d618e4087819305ee0bcc11c8241054a007455283bb04ba034435e81b90b260572087c62700060174060ca4b067e1a3a046c00300ba292c209816f067e189c046850f1406107c1008a350f260fb41ac800701ca2cfc580823910ee2b4c14689250776045c345400786b2189c1f68793083e000c20982c714be25940608081089e11245558a1d000e16b40d281550396086c1de80ad0d76224418a8ad305de088c1df400786b20fb43c98025167206fc460891f15ce0a345a0800681830d641f68793035606842d68404814f062430881a480bb280c0018343018201744c9846b0c4e009401480a704821a6463186df092e2a4425181850752287408789b100a603a400e410f87ee03f40878bd681d3103448e8459142d029e012846b00ba264c0148aa501d20ea450e80a705122e3c2b08b90814f01744c98aa501d20ea450e8627004a11ac01483f700060d0c0608a7b14be2594053841f08b20b3c0a6825108c22f0c4d8888515962bdc1e040a780ba264c01280030686029c3c1814d8d0201e414e40a780ba264c55280e9075228741ab86270182009423580290f560fdc12882930cfa122c05387d5029a2c2c1bb857310ee2b9c1c6810b0aae15420a6caa512ca297c313802500ba264c07483a9143a19f413383f7000629ec072814d110a2b2c57b83c10f0a26c42b9866908c20a440e880ac829b0394313802500ba264c55282510cfa099c1ab83f717860e340de842901a6053464b802d125a02bc05681c716ce248a0a6c251178610a40128357071a06f431383f700ba264c235827900060b1c53d896515a622843c285731246075c33481c708f6082c0578ac881d307dc012846b00ba264c01480c1000608e411f801d01d228745c786830f0a15cc245867f0aa103a608c8820818301744c9816b0c4e1ec40a68a350f261ca40018a7b14be25940fb87850f060ea45018a1d01821a0c552834300f22a445bf825101d222145658af7160215143dc40c18f2610fc00080c1125622143dc8acb0a8a2c020fbc05d1326000c1a1818481d328d450e80e90529061634e8cce82d70094501414d8c4e28d402e899308d6000c53d8a5f12ca088c11c823f048200745018aa5004a00a41df887715a62b9c45089250f06017c3418a1d091609a4186813386d2138a02fc785088e1e0a02ec0491521000e0018a02804f1a6c434400393d2189c0128401000628740318027155600a43c683a702660174552816b0aaa067c49584650b462cbc5f88449146a08140728ce280bb27a40018a1d00c6009c5558025005204cc1d3846b0c4e1e34200805f03ee112c02e89d1176201e423c8cb704a6052454d85731362039454885c50a1901760318003143a00940138029074e27a4555813300be112c1cc825103ee189c200822b15220954190818502a2053402e80e5050221641be405f93d2000c03180270d2e2874555802500520e9c02f822d13a20cf454882558266189c3c6802504aa26c41c48a3507d22c2c43b857318822d0464e850684ab189c20a85c501fa31040df867484a7023459f814880bf27a40018063004e28745558025005204cc1d386270f1a100400b825313a22edc23c80ad1536154454882050a62039459f859f00bd094e64e8003143a0da40318027004a00a409983a706a2148403a877f0cf508b632281b519ae00720cfc4010d0618a418f411388d2044a0b5caa50c4e10044e88957029f32bc1164133824219ea089c0790741009e0318003143a044c013811d009a04cc0a789570aa21e220a7c119023a029c285801d00de0ecc16e84a304de02b42958185098501361d480790b5d009e0898003143a1ddc031804d004e0ea4134839f0ea60ab2026c11300c604b40018a1d13d2189c53d8a5f12ca16444e882dd04a21f7c525804d146a1eac22b81130c4e27a40018a1d00c616444e882dd0266029c29a814f0722259452f8a7b025a09443ef8a4b0f62013451a818504de016428487770faa05ac1eb83dd083a0b043348b3f0d9e052c03a84b306a61c82026c329045610041ac83e9124e21f45698423084a20144508925050223f4345804d0d8e24620a7c4a915361ddc0128821073a28d43a783e90faa21dc2f08a910aa20d82099c4ad0b1231f42cc411380c6000c50e81130b1204843bb8627059e1a1c4e883a900f214445e98821029e2a4451a8b3f0f2605dc4d8411393d2189c0c2813102262a92098c4010d8608d43418092822702740018a1d0eee) (ReplayFast.packedGroup 6 0x1d7c0d98721042a1334452847512be075c4f281bf015a27fc2308337135906ce1908473113a2d043e387c90d42178418c870d00060b1c17c820706a50036523868704f2345434080390152071c08b8a97086e1e3452b875f0f861a7c29d84c90d9e2a3c3908321036616b410c898f0402002427a84eb001a11cc44e8b410f8e1f242f085e900061c340fc820705f202b2006c427001a28c210cc7c3074106ce52380390152045c54b84370f86312c06e80090af601c2055cbc5151d02a652380a913fe1a1c13c8d15014a00e458b80aa82ff1eb43d788b2815703745e28573151e14ec2568477072e22ca01cc687148e1f0c39c873f13fe00e405480dd178a15cc54784ad09c20e5c2b3811f04a502a63e18089874201c201cca4704f234544ff8759152e1ce434380a50d02257452b87c30742263c01c81f902d6081c4d680ad06f61334216837304de2862004c2790d021a1c68a83a5014a08040e3878d162e27fc4958b2f123e2d04146868704f234540528a4712ba295c340875f066e00244d6816b001a22cc10587af037e000c0bf85e10f9210b450c846515e9003605284c916361e7436787ad0d7215fc00680758432199201cc3a704f21a04343820107021d7c0e38a5712ba04ec52387b117b201d44d683a5151e02943c683a10e7600e404485ad0416312c459892b04e602a426486cf0d72229451885eb0e420af445a8bf706420d4c23d80af066902261c0875f0d0e08040e38a5712ba291c3d88bd900ea1a043c683a104f2000c2f080a90112312a054c73b0e7226b44ae86870d021d7c48f892b04e62d04452881714621f2467d87c5085a1bc450c83730ca209444f2822b065223f40d98280811308040e380030e761d044d687b117b2295c3c684f50d7613ac0448937058a02a41c4831313ca1a7c23088b3037e02b430f84cd0e4102a62c68593116614b426486b90152027c0e981cd0e420a941a9825d05b228c2044c6bb0bc21cec39c8a4714ae1f243e2842d084e1bc43508a1914620dcc39087050ca209bc2c68bd506a501d63c68337125624dc27a85b5189613ac2d680030bc21f14350870480731cec3a0895d14ae071c100827909a61b7424f865f098600e403a80ab135a0cdc1bd892b083e109c6258a310b5a000c281852d0112073416540ab89a61cec3a081930006140c29680870152074c0e680ab001a106c1ee43d187ee28021d3c2790d021a1c1d28381185e28041d383c187ee01921d3c13b14910e96135829584020a521c0c3a11336036c1e083d7074a0e04340868704021e1454c857715460a5609084f9095a15a41378294841304841d3820902a20f4403a84490f450f5e558868907010f0664e80db0742266c58182790f0a1e0c3448ab104d60ec65518577153109ae1d98201038e14ec23b84ad055613e42a784c1093e09ac00d8523182607e40df40db874a036a1d7c5a504a50e861d080dd01290e960128a0a874315cc2c185810af60e8454c8a8f0c5a32743408477095a071c29d82ab093e22cc29c821b0acd0e862c0827915323454316439f893222ac17941df8fea091a055c3e300ca27fc51889cd03be279202fc0ab00bd08960558224800302ac0004125815604921c8c0ab076106ce05581b2871f02ac595438d81562b621c4c0ab17490dee05584a086c302ac5c9435181562b2219fc0ab09d90cf60558b44866f02ac45c42e981560ba2139c0ab04e50cd60558bf8865702ac2364323815620da18fc0ab14d90c6605586ca862702ac2e4430d815622f217fc0ab10350bce05588b6848f02ac3f8400d801a005c12342eb84d216da16ec75f0f0d0b5e663806080131d7c4ff895d14ae28c44e68359177215742138b9903be0022169ca410032006c0088608858302042fb41bf837e000a157c5a70b521d5a155c4ad040612e214ac589038602b429181f7098102ae05589fa8527130425f84ef0021002e235800a8523100418c41c58f320baa02ec1c500b90a262c4867e850b0e9c23c427b814209ea141c6990a8100a63f2802884af180c3f542558c061762129c6030a9908b630184ae800718940014207840e000a0fac1f5000507e60fc8002843717bc001420b8b9a000a104c209000508162c380028407161400142018b16000a0ffc623000507de2948002838f149c00141c38bea000a0dfc5f1000506f62f980028373185c00141938ba6000a0c4c5d1000505de3ee800282d707fc001415d8406000a0aac5d50005053630d800282771fa400141398c42000a08bc7e30005043e3ec800280531f5c3f1802881ef1f9c00140c188ee12b40b840ab804a02ac001825b14e502ae3ee8a8b01561fa452140ab94e601941fb87e3150d00a600180250052023630c8784800f0b5c19a4003952202340018a4b0f2a2aac5018025000e0b3c340895716b23052001ca03004a1f7c001408d800e26a2001c0ab011a26c454880030c4e2aac014879503fa002a055c0ab152102365018a91011a02ae09d8992811b189c201808d143a2c24569892501fa171400389d100060b1c53d8a5f05a2008416787bd01561e3c2748bbe811b03f431380250b8a001c4e888c7037e2a6c51a84890f063274014806b12ad018e5bb837a803b0d0419980ac800f001c4d88627003a28d43c98a0306b205dc548401d803a280a02ec1c30382)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc1d4805308aa032c0564115875204b45b589a113ea208422a80ad00e60452062c3a900da03140a281b5047e056c53380ad16d611544fa41b587520f8c06f855914cd051605081bb14ce037a062c3a902421aac315409f813e1624062412193fe019450540c58752027c3be812117a6076c06288cf0422124a062c1db013e0ea410b885d04d2081c3be8121018a05140da8bd30922092c30a41db813e0ea410b885d04d2081c0628145036a0b9c02181db0545092e3be87610fa60cda10bc1b5013e04841d483930a0a2de2103c09f024223da0e2c09f0efa04841d48205038a2de4103898d03f1081e039820702a1071604f8205036a1df409083a9199a14141038393131906d604f877d02420ea43d18755036a08145bc856b199a070c1038730836b027c09085a315e6027c1d487a30e821d4c2c48b79004e05665028bcb152504560b783f501be282c300802a8197268446f8b20813f06d43bb804714920ea404f8a9d0196125c0e2801706ce09840ac81151466085c31486830f4a088c46c8a00842f07141b38261036a0ea43bb81cf0099071606581b50eee0ea40e2813302b2199414f871d053107ce163824c838b071413441e588d2076e3b08b688197032c3408386838b280404f867d1539032e0da83a9019618741838077013a09a2065c079013e2a740da8753055a027425f86831699027e0da83a900f21a6c18c8533013a027c03b861d0ea61d041b4802710e5027e0da877700f20c6404e80cb07521a6c29984a30c8612d4439861d19ba046404f834f073a19640e0c65304b9033666b80cd19a506d60238a49154628040bc8a4907ee00a45504187996e16ba0bcc065151d0566036807302b221ca0adc33316a105661b3861c822701b466c411184ca02b2068c3a906ce098411d82e5036a0c2c3208343023a073c1cc873908aa2c6c161404780f20ea402382db0c8a11f2023c1c102260994130804702320474090866505bd011e1328649008e0ea4160815101a204440abcbcb02750446088857302f2044a088c26111be110422681c1048227d44d089db07de04ec0ab82851401034616083a902b2044406841598382099432483a9050e121402180e50516098411187530e820da41b281a7186a21ec5af841303e611c4668838281a30704132864907520a1c24283df008e1e8c0688a0103f2055e50581870fca2822068c3a904ca19240238bcb03f1011e1d4869d0bfe192410b8047113603441b4811913fe0b040a8811101ca040c4d6815702b60e620abca990ae6257408987610382088c20f8449088202bc518835904c61e641f58877051a2d041de815902ae04ec53287c7038a1e043318537048d056e0e082870ae60ea4088822302260dfc3d18485151e0f7c09d8a9901ca25743b0846b0bca1f9454b815b175216fc2b2892b049607940ed8b2f04c60ba2023c69d0bfe0704089804700860b0408e812105bf02b404e8076842f07041d4821717f6191416dc44b0ce50b061d48bb70c920522131c3590cdd07e603c820102a107ce20b86e883830ea41a68184834f0114321419b840e07e405640ed95ee03b41c84183865a0c941234181894a098c06040bd8eb200aa049c3ab0fdd00ee01d89a6807b069401e81a6804f090c013407f8c1e02f430640378d86024a003c7b107da100c4978a3d1372101c029800709aa137c47c885b01061b4c1a44007880e001c346807f030200dc17087af02d210d404080830c7a19e201bc053010e069c0b2816310b6010c25d803705ee0ac427980cf015901fe0038407165a0ce40e081f3030605a415883d305c1001e203807f0672001c27e82e10b3a166c0cd864d058206820cdc07f067211ac0cd837a800f01fc19c840708d6001c1a285f707ba0f6416d837a800f11ac1d0807f080e0f6416f800680ff05a403f82e0800f101c003827d08d60dea03fc05302ca01fc42d43dd80a6225417b82ef01060ae442d8b3105c1024e11a809287af00945ca43cb9616160454c43a789b21c821d0c05314a617dc040844303e6111431b840706f60f2c0b2816910b612ec170437b94a610d450583a105c2175c1bd43a18dc20dee55b80c715310d4e34e81c709850cde3bf812104f626320afc2230309048e08c81031642048c0564031806200bc1be40ed81da057a194c1050206216a18cc5910232171a17cc11d029105760ae80ac85d710841af8793113a227c1468af707760bac3dc8b8f0d4a13ac341831885d70fc42da42a5948e0f9c21382a485b30ff457142cb8ebe2f42162c579151d0abe5c28a8e812310b404842a58f1a1d7c523895d123e24ac5a088a50f8e11d4239878316a602ec180800906a104e609c8152850308d45ad4273838e130202ac41f086628c42048c8318d20f5402a88b284bb1f4439041bf992e21f45698ae1124a207c32541b3880616fc46040a988ca0baa053c053034a06ac0b2882c811313ac350831880eb15ec5474039801218b2006c7af02d2029a004ca470f86022434382791a2a029401c8b17001a22cc52386810152045c54b84370f86002427a86bb0cae19540d9841f085a109c50c8a3108ca0d943d782af0eae0f7429e807483671a0434382791a2a029401c8b170152071c08b8a97148e10dc3e18009189616b427a84eb0d76080400688b30b1a1e34344895d14ae) (ReplayFast.packedGroup 6 0x2ac454c80250f0a15cc03c8353093e125c180806102d6071c2bb8aa306fe29bc4ba80e506522b7411d863310ee2b4c0108ae7114224942d6805f000628f40e1821b01361904056846705c2033c0cc81148603036c09d8a5305e22adc5058025012a1e142b9800701fa2f5c2e2802100f2125c1a942fb81b6282c012869d00ba1e0c3c28683095a0ec217bc4a30a5d0bd611d8b5481ab2bdc06a42f181b6234a0e2c589017b11dc05e416d8afa05b204ac2f1133602540e242f1838a0e044ec8a25141600945c2809e838b0714175c2eb133507161c089d9144a07144638a9880c7100c2e280fd00c50bbe1d589bc85db139c24c839f115623742e583fb1931022627a878d0f8e0b2c2c78088844b07741124247866a06b412340bd88d201e405e82890c690b6e2348269161a012a13ec401031a0fb41ef800b03fa09f44c1827304e21b5416d427d83fa09f44c140958b060252175c3cb14150ac61588101190600620d6c3fb03590ba64cc8049152d0b9e49c894b12a6011c49f4019803600620c0c6991635006600c80110bfa223a051c1810145044e08980a2814f029c05142df8cda028a00ec01d014503a607480a284fb09f4051400b8016028a16dc33901450b3660880a285070a0c051405180a2028a04bc09701450b1e31c80a28587207405142c191f2028a15cc2c70a3d0ade23080a280a7014c05142b5856e028a159c91d0145001600280a2820f0b1c08342b18d6e028a156cbcf01450aae44a80a2854f180405142a38772028a14fcb7f01450a66163838281030204051408f858e023a14bc2b90145020e04180a285170ad4051428785ea028a142c2f10145021e04380a284930b1c124427b85de028a139c6d3014509c637280a2847f08fc0514245848a028a136c341014509961a180a28203103405140d586ea089c11983770f260eec1de82a7059a03543dd8101052e16cc2e082f284c70ac4051425d95e6287a126c57d1431092e17680a28483027c4e78489138108f650781c1813e270a003c7b1000e240a0a8c1c112fd03660a880d902a508e608b832f04b6263a0d7c071130900061af842107ce1e4c00084750a2602ec10b83bb035e0bec1a842178eca22441468887123e017a108c3b3076907de1a781f70e41082636f80a280d72a7450d885f139d008e3c48c0d0f0a1d843b2838513e627fc024897f00d6008c1e640b5841602d2103c029140107d61e8817883670d5c0d941db847a028a0e9c2b3077d062612080a2816b074c0c480b483a72e9c0aa886a839b16c42ee40a98152119413485b10735072e63c832d07f6326419e82ff0b6a0e3c26b830c82431d944fb83fb13fe048412d81768173097c19f85bd017107062c089fe83771eac22c87d4836f16e43da41b5832629520d3c04912fd06361a380a28317101c05141818c3e229a0b3c5750a9105760e383b30555056e0fa815c828b0c9c4bf41338fca291a097c2cf13fd048e5478bdb143104563d6836b0609037e133812e8147028c06f89e0814704544f880a300ca279208ac177031a2792051c0a30f65035e21486d6819700a420740018eca10841af889d15ce0e2c44f8af7051a1e4c1f38001077a1edc3dc81b701ae0bac2c984eb0645028e05189dd022e1d940654111809200aa071c8bf020a18f206fc0a313ba27943b2825b027503363b28b6702a5032e12d89e4819307341d740a38192279406585730b0215f405140cb93b6032c01489ee819727844ed89e507ee019458589f10afa05da064cb0b13b50316184830108e5030613684a50766030205ec4690301028e2bb897d0412279a03bc5310aea1794292404d8d3a0172025c26908ca027c2a983a90c3a18ac3a98399009619c2011c04d025a00ac505802302ed013631d8077023204745c1804c80ef027c2a98591013a18ec0118b8300bb01e41008272809b0ea432080d1060621ea011c023013e01745028763023a2b34026405d823a046404f8553075201e434d83190a66027443d8243019a044414f4023875201dc5d8839904ca008c4d0866911be02f2011c09f00ee168c3b683a91762017401180bd014603243bb839d06d221ec66b80c48047039402e807313fe16ec04f85750a62079c03b85a30eda154c04e83a90a9631c401185e511de282c30987830eee1454340839d034e12f202ec09f13fe15d4298805d01ca032c3bb82711415032e04f80770b461db41d48bb101960e7202ec3a900ee027c2d1876d176202f402e81210c3a032e3a9874106d221ec01380c5959a281205ec3a90bbd028e039827b0291017604f85a30eda0ea41ef83e51042017413d873080ef01dc051826104ca0ea405e89a10cd2237c2ef40bd82de045203bc0a3024209a4132809f0c56117c3b68553013a0ea43c186810d06281403b86590a5619040e040a3814603141d480cb10f602f409940cb87522f4c05ec7770241028e06283a9025a028c1f180df1042156422a8123141602b443d807315da00aa051c047075204b4051845308ba0c541f287291416062c05e80cb10f6237c1b481330e8e1d0c071841902ce0b4c36c8cf281970d9c5e982391099028e02383a9025a04540658729024621ec1b38bd304721d143a387430ee2028c0a287770815051631580ad1416072c0e980bd083216ac52a4123875204cc3a381228197)) (q (ReplayFast.packedGroup 6 0x27fc070825a807b0d9400380e1020a01ac01a80270022007c06d8355007a2a5c12d803f82de02d201ec5ad0802031c460822b139900463aa886f03520214008402780d6018c0dc803d0d76041403580db006a007c013800700fa018c1b2874106aa00fc200837909ea24ac5978375044604ec1d68181149900fe031801f01c500f603e806300ce041403580db006a007c01380070e9e1d041aa87530d720f141e7803d034200fc020865d0192038e09d89f681930de40638a9280fb018c00f806f82762942031c06706ca041403580db006a009c00380e109be13543a783550ea6095412b8409034a0f3c35c86cf00de282454b8063155d01be12d89ff06f22a4a033c36b01b6041c082806b006a007c013836500de102403381310c5e032407189f280cf102426f84d5020a019c03e889704aa07fc09c8481019d038e253831109ca0bbc24240c986ca01ac01a801f020a009c037840919fe024c264813b09ca02865e589cc80df27dc5288a4704ae031c3898b0b0ae6000a013c74f0e9205ac37d87d4803f04b400f8027005602f2013c01f00de082c0c9801108d60d9406d802702421d041aa80bd08d60ae4032819704860602037c7410eaa00d403581050ea604b443781a9010a00fc020801100de1b3c32e406f8eaa21bc0d48085002201f43a4802b000e1bec0dd4027803e01ac082812d0822038c3b48155021e00443d08156803f007c1b28027000e03840148a58804f1f5c00fc46b006a036c035810506ca1d3c3a4874106aa1d4c0b7812d0242009c003816b0faa1c4438980250f0a007c2b9857d049a03d403784a30985009e23582b9005601940138196806b0d94095846b01b6028409080c9003e05bc07e803501ea2f2c0bb40f588d60ae41aa8a9714ae2a4c11a8b150d86181c0df8ad3124a05dc10982ec806b0d9406d80a1025611ac09080c901fa01ac082836d0e821d4c01a80f481fb28645858bcb0aee06f450d40f581fa03d40d540fd878e068c07ac59b06c6128c3a0875315fa195201ac035007e01040a4865b0d320eb2064c0a106ca04ac23580db02420ae403581050e820d543a9812d000e03241e3802b00ca065c121869900da03f40c0865b002201042cd81a28193001c23582b9020a04b40158065032e090c34c806d01fa060432d8011008203d2050c12b08d601ac082836d06ca1d4c096841101c61da400880a102920eb436887d7000e00ac34c8bf4814301ac071810508221da40088067006a06ac0d08abb02aa032405080ac82570534095813a8263102409885f6825704ac2be8194825727fc1b2836d020a01ac0a6817b08120dac095803503421f7c064412b8e921d4c5858573029607440958563139a32741d98171188e08420bdc3ab00da05220a6c06b06da0d944fb81cb02f601b4082814d029607440958563009907665e589f6829305240a941cb86ca01ac082836d075a01bc57781498292157c64341b984022bba0d4c1ab078e068a0b5c459078604c61e48ce0824b26f427289f2822b27dc68c8a5081c300943b589f2814313541e785a10e9e1d243a9870901421ae43df825481b70404041810500d606ac0d085a1079e2aec051c01d0145028605081b901b5007600e823f049501ae334806b022a0384035866902d607f41b281a9024a04c450f86b3152504c61b2813117c2288a098c36502620482092c4cd024906a63a98741004e01aa07ec085046103860b581fd01c227dc5e5813281c31d040358753004e03f2035c06b0396038407ec7d701f90386035841106ca03840b581050e9e1d043a986e70022173c0b481a9007e010432d8681059e05b44ff41cb80d607f40e0c02913ed01ae0fe816f007605ac0f881fd03ae0d941aa806b0382040404182c2838304fc09081c1137e1acc4e641c196fa2c620cbca19139a10b4493412193e60484504406b81fa07c40fd80e10cd204143a48703037601ac0cb859b01fe004412484f717d501ae07e836503fa0eb40b5810506da0704419806f055215cc5e2806a838319a40f880e1020a004404280ff049201bc0f640ff8202098c05140fd825a055a070c1fb02d607c40fe80e101fa03fc26f87490ea6095c0dd82110459061e0128b9c82af00ac00341258e921d4c133846906e504560808083022900ee01d89c281ff19a415e874f0ea6038436886b881fb03f400387d70cd20af40b580e10e9e1d4c35c81fd06ca03fa08ac23f059903fe26f827306c6097407f8af3155d03fe3b78121026211ba07ec669057a1d3c3a980e10d72137c0b581fd025a1d9c1b1802b1775038637e866881b71c240dd40bd82ee001a04dc3fd110a2b9c57b889d04be11d416c81d9039502562c480790d3a14ec23b84ad017a0e5c1494063846a18ec003811100520254030815714a21e3436182d100c60c5c50786890aee070204ac0290c76001c08882e302ae095c52882b9138605ac0cf855512562cbc1408a0f0752080403c818680bb03f433b402182d60182003c2eb000e0e044ec400785f62ac450582f1156e001c06d809506ae009453789750d321e142b98a990aee0c04551806100f201740e3835302d6127c25180210296047c2b1811b0c82000c42d82f50416083411d80ad05c20a7415b869f124622145658af701fe0384092402194160bc455b800701b604ec529809505f6) (ReplayFast.packedGroup 6 0xb450c803d009e00e4035889f08ea11cc0ee835080d71e343af8acb15ee1ee40448937114a11d411284728073257452b8033086e00244ff8219139a18ec316802d143200f402782650312082400c8699025a1e343af841f086200e417f835100c223a465c81e108f6227444f81c716822bdc39085b50de21a12027c95d14ae00cc21b800913fe08644e686990f1a1d7c035841f084e10c418f8a3105fe06b443b8ad31682249426787b90f0a1aec1c7858f00ea16d43e281c700c21bc439081f7009d01ae4ff8033086e002452b895d0136227c03580928137257452b8033086e00244ff8219139a1a643af847508e60b640ee824706422cbc0e3821480d71afc363878d113a227c5a08acb15ee0b2c0d687b90b1e0bca01ec9ff006610dc004863b0f1a1d7c52b895d03d200f423a80fb113a227c5a08acb15ee1f1c16587b90d42163c2758089035a0bca01eca19006610dc0048219139a04b420f8427146200f4030806b04120624132803880d701840198437001207a40578a5713fe08644e686990f1a1d7c196847b01ba227444f807516822bdc0e384cf0f720e2435d858f0f8a1bc4390804f86761904093815b02c6070c0ea403d806610dc00481e9015e257452b89ff043227343e1816f00d603742bd80c9038e00f4196847b1162227c119822715962bdc0ba80e7099e16d464c84eb071900f634c820903120994141872109f60a1414b828e80730d94158810105550026038812f0f8600244e689ff0c7600cc52b895d005a286404f83a90aa600e420f81cd013a20ec026403980661e343e18009139a257452b863b0d0227fc0168a19007222941d4809f01a211cc23a832103ae0c0c44d8119107607e201cc09f0aa60ea43af8937178a02a404e804c805b1e343af842d0f0a00b44958937099e1ee43e382cb09d60224350858f0072181404d831280731e343af842d0f8e0d5c5e180d70cce1a4a016c42d114a2cbc445850108ea2b7464b88bb178602ec069802d03620bf410781de80672a5c01489fe803300cc54980190027004c4ff4033803211ac518879907ce0a943dc84270ebe295c31d8089126e229459784750f0a04d45cc89fe803311ac518879907ce0a943dc84270ebe295c4ae8071005618ec0448937114a222c02f8039143227341d48079054d004e009804914ad004e1fb802508d607bc585857b00261aec36186c10d7a071c3c186810d121a0c00c892b126e00f40bb8265000e1e3410a8c4b006610c42c78b568067071c0bb87211862001a00cc0250f061a0c340804903de2c2c009895d0162071c35e86c10d861aec1fb812d114a2cbc073819d06fa157424382f301ca04d4030858d08f60c8439084c9099a00640ad8193014d004e0f780130f1a02f2009c04915e62c2c2bd895d07ee1edc49588a5165e039c0ce803302ee241c003804f018a17b42658012809f0fdc3db892b165e00cc073819d124a2d8440588a5123e2d044948af3004a1f1c3e2842f0026165402780b280670094399863e80270fdc59780e7004a01240198375002608a456787fb0166001c3c2858302ed02ce012878d108e0cc2019c3f7114a0d8423d8475165e039c405890711c62bcc01280490e5e1edc48f892512522d045b087850b0605dc0038431063e12ac05b80b30f8a17b42638032809f241c07380250092131426580db0f8e10bc218831f06c211ec05b80b30067013c11b80f3006200ca027c35706b61fb4027864b06e204da06dc0c50bd9029e5188101014d03264e68a8f143212b41a540639526319c09d8062816b0504479407b825a09f46264055864e2662004c0b5000e1d7c34380090d020154523825b003f1d7c13c8117038e0454064801f095a080c1d2815d0982127c251807b1482086c001401f8ebe007a064ca470a76220a060c5810829015609d80550182031e3f28a9680ab001c05a875f0d0e1a0412d80548183319c0034055800e1e34052827913fe031c00780c114322f6c5478477095a13e42ad85c3027a087c20f8433146205f40bf805507aa01840c5822b03650306060883b151d031e0038279018e28643af80dd011a15e40488a8e818f0dfc5ed854f151d02d63448009149a04ec00386890ebe11ba049caf7099d002600380930ebe11ac5ac80088127001c344846b00c6001c04980b50d0e11ac13c8009009201c43af825b04d502d63af846b001205e41e88aa104b6045a049c007012602d40fa8aa0816b081c049c0070d1211ac04980b50d0e11ac0048049012208e205ac063000d024e003868908d6018c003868708d600240328049063a024623284ad01820a242b884930e7e14e41b185e6810b0fdc048407d8c820a7203ac58100e901ae07880ef13fd019e0a880dc80c729340888a92807b270c02489cc806b2b2c0764027870a007e5248b59148d00461b5836d002221ec00f889b004e001c01a803d0782220201ec01f027500d626884dd09b6224c07b82d2804f0dac1b68011003e226c0138b0b10f5009e24885730aee21cc0de8bb4803f0db41b5801111360dac008836d179621ea008c027003e00441b2818704b604ca013c1170023007c01a806b020a009c008803d0262045201ec035007a041403580270022007c3ef8114807b04140358035004e004400f8365022a1024049803d00c6082c0da4063800e))) (q (q (ReplayFast.packedGroup 6 0x1004059855512562cbc11a81af1012004a015c06301661e3406a8235080215544958b2f16b604b406b846b05ce018c3618235080202cc2aa892516c212344958b2f052203741be80310a8e00aa06bc063080202cc2aa892b165e08d414880dd06fa151c00940d588021a240a740d3816601bc03184010aaa0c9c11a892b165e2d6c0cf80d501a625ec00a898081ab02cc19381af01a702cc03184010aaa249419386c3046a2d84246892b165e2d6c3af829104b603740188bc5049a00ac04f893e80df01bc068c063019f2fb4059406f80de022e08b808a80df01bc059805581921f9402a40c9816602ee19381ae80df02cc00080bb022e01ba05dc0bb0166000404a80c90fca182c3598a96812b02cc00089c3012a283c05cc3a908ca11a41fc8079017207cc2d7811d0a3502565ed8094819718b405940c9808e1f944eb408f80f211a40478152818b08d401285bf170a181c0e9824106ae33d2059c0070165030e4e680471431023e6598645011d02ee5798062817309841b381cf0cc1020e1b68082816f162416a4095812a2922059c0b3016b002405e40b3817a02c60ec8012815f027c2a9802681530ecc1b9406380c6056405e40a78d5e1ab41da402986d600a2051c57918dd026e1b6836b10f5025e02389d705c62abc5e280911541024e17b81c4811f037c324408d80320034504408b817a04ec0008a50803f007c4e1408987fa0062043c75f011901ce14580730051016608b8a50803f021c012818f00b2007c16740879796004a027c25b002500a6025828b0052013c1ed403d8ada074401e4083807e025a040c53102cd01ce3a5822080bf017c0298880803f1a1c00f80bc80d705bc0844061834a0182034c19300c10196105806080bf0414030405b8332018202bc1fd00c1014e081806080a3021c030404f82d2018201fc16500c100f63e1825280731f0c02d40078fbe001a01ac401006900de048826a805b016414a402986d60b7a011c69901a10076121839480030444000401980ca0002009c001148d003600680118012045a006c3f500c20fdc1f983df08d608bc02980190dd20044011800d005200740098050803b014c0b28163112602b40418263003900a602986e9010201cc15681fb04da0684067816909e22e9a009c009007d0036011801908d608bc1fa806107ee0fcc1ef800d002600fa006c01100a61ba400682ad00a22e9c0b1808701fe02b2011c46b045e0fd4030801900220fdc1f9805307be135426f8297012e0b040b188930106028a00cc3f705d1004e5e58000801300042be8009004a008a004c25b000311ac4ae8a57006e1d8401e802d1432002451884e506be10844ff8bb900522a5c66281c900020224009889d113e0a3456580d480271e4c210835f042e15bc02f83bb12560b2432340098072004c004800700d62734027801904120994029810101d20b1c44d4019802627fc01c8029009e00b450c8a9700d627342358bd9007a00dc3b08009000e295c4ae81eb0156263c00884ff0112015c5b3801880af004c03589cd0d3205f200cc0190eea1a643d58a1900ae0e8c14e829b00da050c44d8069057e006a02bc69900ae094414e82e500da226a044c88515ce2bdc44e8c8f0171015e3ba8bc307ae107c085805700d2078a027c9ff007a07bc4c780ab0072004c27f806b139a090c4fc4039805a28644ff83570012001c3d5803d006e1d8452b895d00c2079c1fa8c9d139a013c49587850f062f142b986190d022a3c01c80190112088c64b871b15a60cb4450880d06561f5c54b408980f20024003877500c20fd401e81e7005a286401b801302fa061414e825107462a3420f80570e061bec04482771166003c034808f0169015e3d48057116502263ba87030df602b4459811f00d1006619d834f0e2a006201cc03d005a286401b8761009e1e1430c895d14ae27fc03081e7193a273403c87830d0215cc49583f5002606241048265053e05f41ca825107462a3413d82850196022c54b80af01860cac01c847a809f257452b8037007a00b450c89ff00c232744e683f5002622945978173101a31ac56e8c97064210a416b80eb01f2088c027835104120a0c057807909f60a7c042c3a30509013e0948182805b00b40274075931e30144ff406b993a00da027cb97006d012e0808060807b002405e403986ae009444e889f15ce2b2c5ef8922806f00240038037015605da01bc0130012001c2a98b868027004c549803d1a2a00e454b83fb006e27fa01eca9315e627fc0168a1900260024003803904b2263c5498a970d860fec3b2846b046a06fc24b8785012a01e42b980ab06a500e600487d7000d00b60048007005a027c01c402d876e0024003803d013e00b41d482da807b0024003803984b2263a016c5530af615e404e804d131d004e0098d15025d00ae1be864f06e900663ba80ad0bf606ea009ca9315e6004c4c78009000e01e4234801914320ea4134804b04da0a8200cc7650012001c235817713fe0254157401380262a5c1278116801300cc004802b0027004c5494009803200cc21b80090ebe33140164019806610dc00489ff043227343c6875f085e1e14042857b1432032437a89371262229457b847305b2133c190832500c21aec00c818905662af4151402d92ba295c0198437001227fc10c863b0c5a) (ReplayFast.packedGroup 6 0x2b4c0358b41124a00840e38201017a000c3c680cb01ba312c2f0853f0f8a198c423400f80aa001402c80cf04ca027c0a38045074601ac13d805b050900060098005000e003c08b80090afa000453e89c28003001c019801d000222040458094802b00140098015022d003e00780250012006609f8019017900960028007004a00ac5c5800700aa07941d48023110201b4060833b0c82066c17c4025800e003c0908025001200d600680bc803701541008079003618d2012c007001e04845288a0f006a00944e140358026001c5e5800f03ca00a4440808b017a0014003801300aa09e4507835712a628fc3b080431616009c01a80210ae601e405b8885124601f200dc05500da080400d402980aa01b458585730037019c1a9400f800a001c0098761001e00ec00d8117001215f401b401b80b200ac0208039017a001c063800d00e20064016828b00520f7c3d787ad050e014400d4039807a0014007803b007101060038005001e2e2c01dc05503ca099404f83a90046044c247400f800e003c008c11700120702007c011007602cc00280c7001e0164018808d001a01c4044809b0516012c039827504f500ee008803b007b016403780488077001401cc853021a21ea008c00500aa001c02c81e504ca027c015803b091e071c39080bd007201e41008011009a034c00d809d0336023c0a583df0ac6006408a80028073001402a84df007201e4069403b80aa0014067806d0082021414e402b8056004e0038012806f02fc4e14031800a2e2c003c7e50276001c0238a08803f043400240078062001c0028c9d014226f2003c01f000e0eac13c8c6713fe030c0d9834d02bd00c600f802b007900be10e8004804b1394002401f827601740158005193a007c1bf80c2803f27340378057075601e41a68a1901822fec44d8053019900562be86b48023033c0f282710061002e0928005800a045c00280250016004401b80150012007a008c01113ed00960058005002227dc0028239004a314c009400b8fca001601b8055000a0054005802f016a007a017c0b513ed002e01b8055002a00140058069005b282404489f6801700dc02a8015000a002c006803a802b01e4062400b8026013c0168b1e800b001c09d802f00aa00dc00a800b000a011e5e58a96800b029401b80050c9202441ff80470b7e1c9403a82c51839002e05280050122025c324800b0155005601b8055002a2822017c007005e04ec6338a96805f04ec017805500ae00dc03180758b7215f4023807b0122002c60e872480c700dc04880aa805f04ec02a8037002b27fc2dc857d0f1a0ecc23280a5012228042f28077119a23ac48f80810a96028c03f81b709d200bc28c835d0029015602a80bd00bb032400380558ebe017402a801280bb021c09d404980ce034402e403d80ea2a5a01bc03d022e00dc01e80bc806f012401e8063006e01a6006801e806f004c049803703210196032806914a9024e0d389f680e31ca400c4049807a02f401e8063009200340388093004d0036006801880e3004c0b081ae8093004c23489f70242012403880cf00b201e40e3804d04ca0e9c14e4063827600f601e8009016100c6018805c807b00f4003404f8ebe013a01ec0ad015200f43af825b0f061a040538063116500f6054808708ee024c2c484ad01321cfc01e40a9810e02b429c80a8815b319c09140a9814a16241d983b5095a02e4270831b023e148c05480ac813311dc05283b3095a170c05d400181320002049c09300010246048800081a70bd400040d1848a0002067c1890001031e0ed80008047008c000402d805a000201bc0370001031618c800081830c0c00040a5814a000205dc517000102e627c8000815309fc000401d803a000204fc283000102564da8000811f0ad4000408b84760002037c6970001019e2518000802b005424d40638dba000202ec65f00010166104800080671b6c0004031893e000200ac63b000302cc00a83270001005600a898f01a200c4000401580560006000813b00250016232826f099a02a2000c063019e02cc0458001027627dc4e180330ebe005436680050042015662981ae806704ec01980b30002004c06889f700b2010e3c682d1118e08f2019c0b30002004c0d789f701820162018c02b0026273401880c313fe2f6c5478013075600540c680b30002018c34e80790b12044c1b78bfb113606cc02b80d8805715f40154031806200ca01ec03d0acd00c605980010062275c3f289c280631acc00a80b300021b342be80550062011c67c40318166018c50780790bf21a0c16e402b81ba02ca00ac0b3002a00ac03380b3022e02e2015c02b002a00c409d80b300c60ffc2aa892b165e017400940318116005605980150062051403180b30ebe027c06e862d15e60c3c2b98681079a0bbc021403180620056015801500dd010e1a6808f00f210f40218298802b018c11a80b3057624ac5978b5b0f1a0354602819f01ba093404a80bb002a25ea04acbcb018a004a037c0b300aa01bc5e580c680df02cc3af878300c61a0c34480948057034c059806f0056019c3d880b3017318b40318683079a02e409d812081a700ac5d580b2813f02cc3d8875f024203743c1857902a2027c1e6406f805600c6059800114121f944fb402b8166018c037878d01aa034c015813b00c6)) (q (ReplayFast.packedGroup 2 0xe0038055015e05b40094001800e004400180090032000c0048035000200ec01740018006002400c8003001200d4000800b03ca003a001c00713ee000c002c01f1385000e02a800300560794011801a800700c40038055002600144fb8a0f06ae00ac5288115000203943b081e5001e0ae456e802910ee) (q (ReplayFast.packedGroup 1 0x34038802d009600fc041802100a601940304003800e27dc002800714a2000c00080bd0026001c02a827913ee005c02180270042017c102811b0b2d) (ReplayFast.packedGroup 0 0x150006002400c80010006002405e800700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475657 : (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) p2475657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h90 h100 h106 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z798,(R Z4026 u90 90),Z798,Z798⟩,Z1518,Z2434⟩,⟨⟨Z287,Z3570,Z287,Z287⟩,⟨(R Z991 u28 28),Z4121,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u128 Z1650 128),Z2647⟩,⟨⟨Z462,Z3789,Z462,Z462⟩,(R u7 Z1139 7),(R u101 Z1941 101),(R u120 Z2839 120)⟩,⟨⟨Z679,Z3943,Z679,Z679⟩,Z1355,(R u60 Z2239 60),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z4045,Z859,Z859⟩,Z1554,(R u128 Z2473 128)⟩,⟨⟨(R u71 Z321 71),Z3616,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1021,Z4145,Z1021,Z1021⟩,(R u100 Z1751 100),(R u37 Z2703 37)⟩,⟨⟨Z529,Z3874,Z529,Z529⟩,Z1182,(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨⟨Z699,(R Z3962 u90 90),Z699,Z699⟩,Z1392,(R u101 Z2311 101),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4066,Z903,Z903⟩,Z1580,Z2553⟩,⟨⟨Z360,Z3689,Z360,Z360⟩,(R Z1072 u69 69),(R u100 Z1869 100),Z2770⟩,⟨⟨Z578,Z3900,Z578,Z578⟩,Z1220,Z2121,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z733 71),Z3983,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1473,Z2346,Z3209⟩⟩,⟨⟨⟨Z153,Z3522,Z153,Z153⟩,⟨Z945,Z4090,Z945,Z945⟩,Z1601,Z2594⟩,⟨⟨(R u65 Z424 65),Z3752,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1109,(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120)⟩,⟨⟨Z626,Z3923,Z626,Z626⟩,(R u57 Z1250 57),Z2213,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z770,Z4002,Z770,Z770⟩,Z1501,Z2382,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z803,(R Z4032 u90 90),Z803,Z803⟩,Z1529,Z2448⟩,⟨⟨(R Z294 u69 69),Z3577,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z998,Z4129,Z998,Z998⟩,(R u37 (R u1 Z1672 1) 37),(R u60 Z2662 60)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3823,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨⟨Z684,Z3947,Z684,Z684⟩,(R Z1363 u28 28),(R u100 Z2258 100),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z4051,Z873,Z873⟩,Z1558,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z330 71),Z3632,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1044 u5 5),Z4151,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1765,(R u37 Z2716 37)⟩,⟨⟨Z541,Z3878,Z541,Z541⟩,Z1193,(R u100 Z2055 100),(R u57 Z2922 57)⟩,⟨⟨Z703,Z3967,Z703,Z703⟩,Z1428,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z87,Z3473,Z87,Z87⟩,⟨(R Z912 u90 90),Z4071,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1584,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3701,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1077,(R u37 Z1882 37),(R Z2774 u56 56)⟩,⟨⟨Z593,(R Z3904 u90 90),Z593,Z593⟩,(R u120 Z1224 120),(R Z2138 u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z742 71),Z3988,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1485,Z2351,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z179,Z3530,Z179,Z179⟩,⟨Z952,Z4094,Z952,Z952⟩,Z1605,Z2615⟩,⟨⟨Z444,Z3757,Z444,Z444⟩,Z1114,(R u37 Z1911 37),Z2797⟩,⟨⟨Z635,Z3927,Z635,Z635⟩,(R u121 Z1277 121),Z2218,(R u57 Z3011 57)⟩,⟨⟨Z775,Z4010,Z775,Z775⟩,Z1505,Z2394,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4036,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1536,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z304 7),Z3593,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1004,(R Z4133 u106 106),Z1004,Z1004⟩,(R u101 (R u65 Z1698 65) 101),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z514,Z3833,Z514,Z514⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z688,Z3952,Z688,Z688⟩,Z1369,(R u37 Z2281 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z879,(R Z4056 u106 106),Z879,Z879⟩,Z1563,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z336 7),Z3647,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1051,Z4157,Z1051,Z1051⟩,(R u100 Z1848 100),(R u101 Z2736 101)⟩,⟨⟨Z553,Z3882,Z553,Z553⟩,(R Z1205 u56 56),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z710 7),Z3973,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1446 u90 90) u124 124),Z2332,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z4077,Z917,Z917⟩,Z1589,Z2584⟩,⟨⟨Z387,Z3710,Z387,Z387⟩,Z1089,(R u101 Z1890 101),(R u120 Z2781 120)⟩,⟨⟨Z597,Z3908,Z597,Z597⟩,(R u120 Z1228 120),(R Z2143 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z749 71),Z3992,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1493,Z2369,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3547,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z964,Z4102,Z964,Z964⟩,(R Z1627 u28 28),Z2639⟩,⟨⟨Z453,Z3762,Z453,Z453⟩,Z1125,(R u101 Z1933 101),Z2806⟩,⟨⟨Z656,Z3935,Z656,Z656⟩,Z1296,Z2222,(R u57 Z3015 57)⟩,⟨⟨Z785,Z4016,Z785,Z785⟩,Z1510,Z2412,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4041 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1546,Z2465⟩,⟨⟨(R u7 Z314 7),Z3610,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1017,(R Z4139 u106 106),Z1017,Z1017⟩,(R Z1734 u36 36),(R u120 Z2686 120)⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,(R u71 Z1172 71),(R (R Z2034 u36 36) u56 56),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z695,Z3958,Z695,Z695⟩,Z1388,(R u37 Z2294 37),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z891,Z4060,Z891,Z891⟩,Z1572,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z341 7),Z3666,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,(R u100 Z1865 100),Z2748⟩,⟨⟨(R Z569 u28 28),Z3895,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1213,(R u121 Z2102 121),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z719 7),Z3979,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1467,Z2341,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z4086 u106 106),Z935,Z935⟩,Z1594,Z2590⟩,⟨⟨(R u65 Z415 65),Z3716,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1104,(R u101 Z1896 101),Z2788⟩,⟨⟨Z609,Z3919,Z609,Z609⟩,(R u57 Z1242 57),Z2189,(R u121 Z2977 121)⟩,⟨⟨Z761,Z3998,Z761,Z761⟩,Z1497,(R Z2376 u106 106),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3564,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z970,Z4117,Z970,Z970⟩,(R (R Z1631 u28 28) u64 64),Z2643⟩,⟨⟨Z457,Z3778,Z457,Z457⟩,Z1129,(R u101 Z1937 101),(R u120 Z2833 120)⟩,⟨⟨Z674,Z3939,Z674,Z674⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2229 60),(R u121 Z3039 121)⟩,⟨⟨Z791,(R Z4021 u90 90),Z791,Z791⟩,Z1514,Z2420,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R Z4027 u90 90),Z799,Z799⟩,Z1519,Z2435⟩,⟨⟨Z290,Z3572,Z290,Z290⟩,⟨(R Z992 u28 28),Z4122,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u128 Z1651 128),(R u60 Z2649 60)⟩,⟨⟨Z467,Z3810,Z467,Z467⟩,(R u7 Z1141 7),Z1957,(R u120 Z2841 120)⟩,⟨⟨Z680,Z3944,Z680,Z680⟩,Z1358,(R u60 Z2242 60),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4048,Z864,Z864⟩,Z1555,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z322 71),Z3618,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1022,Z4146,Z1022,Z1022⟩,(R u100 Z1754 100),(R u37 Z2706 37)⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,Z1183,Z2052,(R u57 Z2919 57)⟩,⟨⟨Z700,Z3963,Z700,Z700⟩,Z1393,(R u101 Z2313 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,Z4068,Z906,Z906⟩,Z1581,Z2554⟩,⟨⟨(R u71 Z362 71),Z3690,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1073 u69 69),(R u100 Z1870 100),Z2771⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R u120 Z1221 120),Z2128,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z736 71),Z3984,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1474,Z2347,Z3211⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3524,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z947,Z4091,Z947,Z947⟩,Z1602,Z2595⟩,⟨⟨Z436,Z3753,Z436,Z436⟩,Z1110,Z1905,(R u120 Z2794 120)⟩,⟨⟨Z628,Z3924,Z628,Z628⟩,(R u57 Z1251 57),Z2214,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z772,Z4007,Z772,Z772⟩,Z1502,Z2385,(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R Z4033 u90 90),Z808,Z808⟩,Z1530,Z2453⟩,⟨⟨(R Z295 u69 69),Z3579,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120)⟩,⟨⟨Z493,Z3824,Z493,Z493⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨⟨Z685,Z3949,Z685,Z685⟩,(R Z1364 u28 28),(R u100 Z2267 100),Z3105⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z875,Z4052,Z875,Z875⟩,Z1559,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z332 71),Z3635,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1046 u5 5),Z4152,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z1787 u36 36),(R u37 Z2719 37)⟩,⟨⟨Z545,Z3879,Z545,Z545⟩,Z1194,(R u120 (R u100 Z2056 100) 120),(R u57 Z2923 57)⟩,⟨⟨Z704,Z3970,Z704,Z704⟩,Z1437,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,⟨(R Z914 u90 90),Z4072,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1585,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3706,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1080,(R u37 Z1885 37),(R Z2776 u56 56)⟩,⟨⟨Z594,Z3905,Z594,Z594⟩,Z1225,(R Z2140 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z745 71),Z3989,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1487,Z2354,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3531,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z956,Z4099,Z956,Z956⟩,Z1606,Z2618⟩,⟨⟨Z446,Z3758,Z446,Z446⟩,Z1121,(R u37 Z1913 37),Z2798⟩,⟨⟨Z637,Z3928,Z637,Z637⟩,(R u121 Z1279 121),Z2219,(R u57 Z3012 57)⟩,⟨⟨Z777,Z4011,Z777,Z777⟩,Z1506,Z2401,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4037,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1540,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z305 7),Z3596,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1005,(R Z4134 u106 106),Z1005,Z1005⟩,(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120)⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z689,Z3953,Z689,Z689⟩,Z1378,(R u37 Z2285 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z61,Z3445,Z61,Z61⟩,⟨Z881,Z4057,Z881,Z881⟩,Z1566,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z337 7),Z3661,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1053,Z4160,Z1053,Z1053⟩,(R u100 Z1851 100),(R u101 Z2738 101)⟩,⟨⟨Z555,Z3883,Z555,Z555⟩,Z1209,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z713 7),Z3974,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,Z2335,Z3166⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3506,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,Z4078,Z922,Z922⟩,Z1590,Z2586⟩,⟨⟨(R u1 Z389 1),Z3712,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1097,(R u101 Z1891 101),(R u120 Z2783 120)⟩,⟨⟨Z598,Z3909,Z598,Z598⟩,Z1229,Z2170,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z751 71),Z3993,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1494,Z2370,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z184,Z3548,Z184,Z184⟩,⟨Z966,(R Z4114 u106 106),Z966,Z966⟩,(R (R Z1628 u28 28) u64 64),Z2640⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,Z1126,(R u101 Z1934 101),Z2817⟩,⟨⟨Z661,Z3936,Z661,Z661⟩,(R Z1309 u28 28),Z2223,(R u121 Z3036 121)⟩,⟨⟨Z787,(R Z4017 u90 90),Z787,Z787⟩,Z1511,Z2414,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4042,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1549 u90 90),(R u128 Z2467 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3613,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1018,Z4140,Z1018,Z1018⟩,(R Z1735 u36 36),(R u100 Z2689 100)⟩,⟨⟨Z523,Z3866,Z523,Z523⟩,(R u71 Z1174 71),(R u100 Z2048 100),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z696,Z3959,Z696,Z696⟩,Z1389,(R u101 Z2304 101),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,Z4063,Z894,Z894⟩,Z1574,Z2541⟩,⟨⟨(R u7 Z342 7),Z3668,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R u100 Z1866 100),Z2753⟩,⟨⟨(R Z571 u28 28),Z3896,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u121 Z2931 121)⟩,⟨⟨(R u7 Z720 7),Z3980,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1469,Z2342,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3515,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,Z4087,Z938,Z938⟩,Z1595,Z2591⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1105,(R u101 Z1898 101),(R u120 Z2790 120)⟩,⟨⟨(R Z620 u5 5),Z3920,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1244 57),Z2191,(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨⟨Z762,(R Z3999 u90 90),Z762,Z762⟩,Z1498,(R Z2378 u106 106),(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z188,Z3566,Z188,Z188⟩,⟨Z971,Z4118,Z971,Z971⟩,(R (R Z1632 u28 28) u64 64),Z2644⟩,⟨⟨Z458,Z3780,Z458,Z458⟩,(R u7 Z1132 7),(R u101 Z1938 101),(R u120 Z2834 120)⟩,⟨⟨Z675,Z3940,Z675,Z675⟩,(R Z1313 u58 58),(R u60 Z2233 60),(R u121 Z3040 121)⟩,⟨⟨Z795,(R Z4023 u90 90),Z795,Z795⟩,Z1515,Z2427,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z801,(R Z4028 u90 90),Z801,Z801⟩,Z1525,Z2436⟩,⟨⟨Z291,Z3574,Z291,Z291⟩,⟨(R Z994 u28 28),Z4123,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1653,Z2651⟩,⟨⟨Z477,Z3820,Z477,Z477⟩,(R u7 Z1145 7),(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1361,(R u100 Z2254 100),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3425,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z866,Z4049,Z866,Z866⟩,Z1556,Z2483⟩,⟨⟨(R u71 Z327 71),Z3619,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z4147,Z1023,Z1023⟩,Z1757,(R u37 Z2710 37)⟩,⟨⟨Z535,Z3876,Z535,Z535⟩,Z1184,(R u120 Z2053 120),(R u57 Z2920 57)⟩,⟨⟨Z701,Z3964,Z701,Z701⟩,Z1425,(R u101 Z2317 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z4069,Z909,Z909⟩,Z1582,Z2557⟩,⟨⟨(R u71 Z365 71),Z3691,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u37 Z1875 37),Z2772⟩,⟨⟨Z583,Z3902,Z583,Z583⟩,Z1222,Z2130,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z739 71),Z3985,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1478,Z2348,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3527,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z948,Z4092,Z948,Z948⟩,Z1603,Z2598⟩,⟨⟨Z440,Z3754,Z440,Z440⟩,Z1112,(R u37 Z1906 37),(R u120 Z2795 120)⟩,⟨⟨Z631,Z3925,Z631,Z631⟩,(R u121 Z1274 121),Z2216,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z773,(R Z4008 u106 106),Z773,Z773⟩,Z1503,Z2388,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4034,Z811,Z811⟩,Z1534,(R Z2456 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3589,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100)⟩,⟨⟨Z496,Z3825,Z496,Z496⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨⟨Z686,Z3950,Z686,Z686⟩,(R Z1365 u28 28),Z2276,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,Z4054,Z877,Z877⟩,Z1560,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3641,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1049 u5 5),Z4153,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u100 Z1799 100),(R u101 Z2729 101)⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,Z1196,(R u120 Z2057 120),(R u57 Z2924 57)⟩,⟨⟨Z705,(R Z3971 u106 106),Z705,Z705⟩,(R (R Z1442 u90 90) u124 124),Z2329,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),Z4073,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1586,Z2573⟩,⟨⟨(R u71 Z370 71),Z3707,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1083,(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56)⟩,⟨⟨Z595,Z3906,Z595,Z595⟩,(R u120 Z1226 120),(R Z2141 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z746 71),(R Z3990 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1489,Z2359,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z181,Z3534,Z181,Z181⟩,⟨Z958,Z4100,Z958,Z958⟩,Z1608,Z2620⟩,⟨⟨Z450,Z3759,Z450,Z450⟩,Z1123,Z1931,Z2799⟩,⟨⟨(R Z647 u69 69),Z3929,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1280 121),Z2220,(R u57 Z3013 57)⟩,⟨⟨Z778,Z4012,Z778,Z778⟩,Z1507,Z2404,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4039,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1541,Z2463⟩,⟨⟨(R u7 Z306 7),Z3598,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1007,(R Z4135 u106 106),Z1007,Z1007⟩,(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100)⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,(R u71 Z1169 71),Z2011,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z691,Z3954,Z691,Z691⟩,Z1381,(R u37 Z2287 37),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z4058,Z882,Z882⟩,Z1568,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z339 7),Z3663,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,Z4161,Z1054,Z1054⟩,(R u100 Z1855 100),(R u101 Z2740 101)⟩,⟨⟨Z559,Z3884,Z559,Z559⟩,Z1210,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z714 7),Z3975,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1455,Z2339,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3508,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1591,Z2588⟩,⟨⟨(R u1 Z392 1),Z3713,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1102,(R u101 Z1892 101),Z2784⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,Z1235,Z2174,(R u121 Z2944 121)⟩,⟨⟨Z754,Z3994,Z754,Z754⟩,Z1495,Z2371,Z3263⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3550,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z968,(R Z4115 u106 106),Z968,Z968⟩,(R (R Z1629 u28 28) u64 64),Z2641⟩,⟨⟨Z455,Z3775,Z455,Z455⟩,Z1127,(R u101 Z1935 101),Z2824⟩,⟨⟨Z662,Z3937,Z662,Z662⟩,(R (R Z1310 u28 28) u58 58),Z2224,(R u121 Z3037 121)⟩,⟨⟨Z788,(R Z4018 u90 90),Z788,Z788⟩,Z1512,Z2415,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3397,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4043,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1552 u90 90),(R u128 Z2469 128)⟩,⟨⟨(R u71 Z319 71),Z3614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1019,Z4141,Z1019,Z1019⟩,(R Z1736 u36 36),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z525,Z3868,Z525,Z525⟩,(R u71 Z1175 71),(R u120 (R u100 Z2049 100) 120),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z697,Z3960,Z697,Z697⟩,Z1390,(R u101 Z2307 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4064,Z897,Z897⟩,Z1578,Z2542⟩,⟨⟨(R u7 Z343 7),Z3670,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1064,(R u100 Z1867 100),Z2758⟩,⟨⟨(R Z572 u28 28),Z3898,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z722 7),(R Z3981 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1470,Z2343,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z940,Z4088,Z940,Z940⟩,Z1597,Z2592⟩,⟨⟨(R u65 Z421 65),Z3745,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1107,(R u101 Z1899 101),(R u120 Z2791 120)⟩,⟨⟨(R Z621 u5 5),(R Z3921 u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1245 57),Z2193,Z2999⟩,⟨⟨Z764,Z4000,Z764,Z764⟩,Z1499,(R Z2380 u106 106),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨Z284,Z3568,Z284,Z284⟩,⟨Z977,Z4119,Z977,Z977⟩,Z1635,Z2645⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,(R u7 Z1135 7),(R u101 Z1939 101),(R u120 Z2836 120)⟩,⟨⟨Z677,Z3941,Z677,Z677⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2235 60),(R u121 Z3041 121)⟩,⟨⟨Z796,(R Z4024 u90 90),Z796,Z796⟩,Z1516,Z2430,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3336,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,(R Z4029 u90 90),Z802,Z802⟩,Z1528,Z2442⟩,⟨⟨Z293,Z3575,Z293,Z293⟩,⟨Z997,Z4128,Z997,Z997⟩,(R u37 (R u1 Z1666 1) 37),(R u60 Z2656 60)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3821,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),Z2845⟩,⟨⟨Z683,Z3946,Z683,Z683⟩,(R Z1362 u28 28),Z2256,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z4050,Z869,Z869⟩,Z1557,Z2488⟩,⟨⟨(R u71 Z328 71),Z3620,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1032,Z4148,Z1032,Z1032⟩,(R Z1763 u106 106),(R u37 Z2712 37)⟩,⟨⟨Z538,Z3877,Z538,Z538⟩,Z1187,(R u120 (R u100 Z2054 100) 120),(R u57 Z2921 57)⟩,⟨⟨Z702,Z3965,Z702,Z702⟩,Z1426,(R u101 Z2320 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z911 u90 90),(R Z4070 u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,Z1583,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z366 71),Z3699,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u37 Z1876 37),Z2773⟩,⟨⟨Z586,(R Z3903 u90 90),Z586,Z586⟩,(R u120 Z1223 120),Z2132,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z740 71),Z3986,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1479,Z2349,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z178,Z3528,Z178,Z178⟩,⟨Z950,Z4093,Z950,Z950⟩,Z1604,Z2601⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,Z1113,(R u37 Z1910 37),Z2796⟩,⟨⟨Z632,Z3926,Z632,Z632⟩,(R u121 Z1276 121),Z2217,(R u57 Z3010 57)⟩,⟨⟨Z774,Z4009,Z774,Z774⟩,Z1504,Z2392,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4035,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1535,(R Z2458 u64 64)⟩,⟨⟨(R Z298 u69 69),Z3591,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,(R Z4132 u106 106),Z1002,Z1002⟩,(R u101 (R u65 Z1692 65) 101),Z2677⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z687,(R Z3951 u106 106),Z687,Z687⟩,(R Z1366 u28 28),(R u37 Z2278 37),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z878,Z4055,Z878,Z878⟩,Z1562,(R u121 Z2516 121)⟩,⟨⟨Z334,Z3645,Z334,Z334⟩,⟨Z1050,Z4156,Z1050,Z1050⟩,Z1817,(R u101 Z2732 101)⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,Z1199,Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z707 7),Z3972,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1443 u90 90) u124 124),Z2330,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z916 u90 90),Z4074,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1588,Z2577⟩,⟨⟨Z386,Z3708,Z386,Z386⟩,Z1088,(R u101 Z1889 101),(R u120 Z2780 120)⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,(R u120 Z1227 120),(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z748 71),Z3991,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1490,Z2365,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3545,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z961,Z4101,Z961,Z961⟩,Z1614,Z2636⟩,⟨⟨Z452,Z3760,Z452,Z452⟩,Z1124,(R u101 Z1932 101),Z2804⟩,⟨⟨Z652,Z3930,Z652,Z652⟩,(R Z1282 u90 90),Z2221,(R u57 Z3014 57)⟩,⟨⟨Z780,Z4015,Z780,Z780⟩,Z1508,Z2409,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4040,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1542,(R u128 Z2464 128)⟩,⟨⟨(R u7 Z312 7),Z3609,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1011,(R Z4138 u106 106),Z1011,Z1011⟩,Z1712,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z520,Z3854,Z520,Z520⟩,(R u71 Z1171 71),(R (R Z2032 u36 36) u56 56),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z693,Z3955,Z693,Z693⟩,Z1384,(R u37 Z2291 37),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3449,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z884,Z4059,Z884,Z884⟩,Z1569,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z340 7),Z3665,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,Z4167,Z1056,Z1056⟩,(R u100 Z1859 100),(R u101 Z2742 101)⟩,⟨⟨(R Z567 u28 28),Z3886,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u120 Z1212 120),Z2086,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z716 7),Z3978,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1461,Z2340,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z4085 u106 106),Z932,Z932⟩,Z1592,Z2589⟩,⟨⟨(R u1 Z398 1),Z3715,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u101 Z1895 101),Z2786⟩,⟨⟨Z602,Z3914,Z602,Z602⟩,(R u57 Z1239 57),Z2179,(R u121 Z2945 121)⟩,⟨⟨Z758,Z3997,Z758,Z758⟩,Z1496,Z2375,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3563,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z969,Z4116,Z969,Z969⟩,(R Z1630 u64 64),Z2642⟩,⟨⟨Z456,Z3776,Z456,Z456⟩,Z1128,(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z673,Z3938,Z673,Z673⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2226 60),(R u121 Z3038 121)⟩,⟨⟨Z790,(R Z4019 u90 90),Z790,Z790⟩,Z1513,Z2418,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨(R u65 Z851 65),Z4044,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1553,(R u128 Z2471 128)⟩,⟨⟨(R u71 Z320 71),Z3615,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1020,Z4142,Z1020,Z1020⟩,(R u100 Z1750 100),Z2700⟩,⟨⟨Z526,Z3873,Z526,Z526⟩,Z1177,(R u100 Z2050 100),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z698,Z3961,Z698,Z698⟩,Z1391,(R u101 Z2310 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z902,Z4065,Z902,Z902⟩,Z1579,Z2545⟩,⟨⟨(R u7 Z344 7),Z3675,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,(R u100 Z1868 100),Z2762⟩,⟨⟨Z577,Z3899,Z577,Z577⟩,Z1219,Z2118,(R u121 Z2933 121)⟩,⟨⟨(R u7 Z725 7),Z3982,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1472,Z2345,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z152,Z3519,Z152,Z152⟩,⟨Z944,Z4089,Z944,Z944⟩,Z1598,Z2593⟩,⟨⟨(R u65 Z422 65),Z3746,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1108,(R u101 Z1901 101),(R u120 Z2792 120)⟩,⟨⟨(R Z625 u5 5),(R Z3922 u106 106),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1248 57),Z2203,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,Z1500,(R Z2381 u106 106),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z285,Z3569,Z285,Z285⟩,⟨Z989,Z4120,Z989,Z989⟩,(R u128 Z1642 128),Z2646⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,(R u7 Z1137 7),(R u101 Z1940 101),(R u120 Z2837 120)⟩,⟨⟨Z678,(R Z3942 u90 90),Z678,Z678⟩,Z1341,Z2236,(R u60 Z3060 60)⟩,⟨⟨Z797,(R (R Z4025 u90 90) u106 106),Z797,Z797⟩,Z1517,Z2432,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475657 ok2475657)
