import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2375985 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 117661971955796) (lf 141839281831940) (lf 141839281831940)) (lf 99517145063557) (lf 48933166964745) (lf 1684412239320891446)) (node (lf 11879456905) (lf 8707709976289488437388) (lf 121510599237781) (lf 3424537)) (node (lf 963870386419859607) (lf 1396180759362191382) (lf 6376087579) (lf 3490133)) (node (lf 1302679) (lf 139100906021045) (lf 13134550210374361710628) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 138553766936676) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 8560262142083443753096) (lf 8389615709)) (node (lf 15944596496403) (lf 106114751766673) (lf 972895731106496662) (lf 3457321)) (node (lf 119309428007061) (lf 136901614297241) (lf 105181121531399715726917660) (lf 3391845)) (node (lf 106113677910169) (lf 9298010295745849426076) (lf 1908841) (lf 138549740404776))) (node (node (lf 92918464454789) (lf 10920940892388331929608) (lf 15906611405) (lf 3162371)) (node (lf 117108257235091) (lf 12148170899) (lf 66526426865737) (lf 3408183)) (node (lf 120407060603027) (lf 11584825526706189451290) (lf 139103053652125) (lf 3506553)) (node (lf 2886000675) (lf 12953526449) (lf 1941613) (lf 116560312827956))) (node (node (lf 95118293082253) (lf 102815948431523) (lf 14430150867) (lf 3178765)) (node (lf 17044108140563) (lf 103915996995733) (lf 136903762043033) (lf 3211591)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 123709890896033) (lf 105563317338136)) (node (lf 55528894275619) (lf 125908377215173) (lf 974931) (lf 1523770)))) (node (node (node (node (lf 10872832132) (lf 136353669906516) (lf 10872832132) (lf 10872832132)) (lf 125906229502117) (lf 99135754491495030974873608) (lf 1693419988264484952)) (node (lf 14027202705) (lf 1450033) (lf 972894631594852500) (lf 3195163)) (node (lf 18143619751945) (lf 12416639127) (lf 14698569883) (lf 3490135)) (node (lf 53328528793625) (lf 106115557138605) (lf 130307766132933) (lf 136349911810076))) (node (node (lf 13221666949) (lf 100066833784994) (lf 1786060) (lf 16980476124)) (node (lf 46732801122323) (lf 1466419) (lf 53332287348821) (lf 3391789)) (node (lf 7969822186296669536392) (lf 101716973658265) (lf 139103053766869) (lf 3539301)) (node (lf 106113677893785) (lf 1581239) (lf 66527500509225) (lf 105564659515436))) (node (node (lf 110512261177481) (lf 6789194545579406164104) (lf 53331750363153) (lf 3252619)) (node (lf 99516339658901) (lf 12550824099) (lf 53332287234073) (lf 3391803)) (node (lf 981886983952621714) (lf 12685107355) (lf 53332690001951) (lf 3391869)) (node (lf 11476967587) (lf 1613893) (lf 68726792429645) (lf 138550545711156))) (node (node (lf 148437157003280) (lf 1417261) (lf 14430134419) (lf 3211535)) (node (lf 47830836387863) (lf 103915996881045) (lf 136903762026697) (lf 3490121)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 123709555343520) (lf 123155503644696)) (node (lf 55528894308389) (lf 117111747289221) (lf 1007667) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 1753174) (lf 4630585349) (lf 4630585349)) (lf 8412490009117514285188) (lf 119310502125765) (lf 16711876792)) (node (lf 10134659219) (lf 35737416605737) (lf 48934106488855) (lf 3178785)) (node (lf 10330573015638421438472) (lf 828762948696850582) (lf 68725718605909) (lf 3244381)) (node (lf 53330676293661) (lf 139101174472877) (lf 8707908163813707907236) (lf 105564391079976))) (node (node (lf 22541666164741) (lf 26940786663433) (lf 7315496973) (lf 139104060407996)) (node (lf 29138736029701) (lf 3557187603) (lf 66526963769431) (lf 3309873)) (node (lf 32437673631771) (lf 136902151184553) (lf 139103322218709) (lf 3539315)) (node (lf 123708011454621) (lf 1499295) (lf 16712016073) (lf 123156845821996))) (node (node (lf 900812294652559497) (lf 8560118009301034123400) (lf 123709085524113) (lf 3391749)) (node (lf 117110136316053) (lf 11363464594523139899412) (lf 119311441764553) (lf 3408193)) (node (lf 85837127663781805736230924) (lf 35738222026797) (lf 6510338141) (lf 3383707)) (node (lf 12013854883) (lf 55530236715013) (lf 139104127590605) (lf 116560447045686))) (node (node (lf 1140957193) (lf 130304007577771) (lf 46734814781461) (lf 3326223)) (node (lf 10256777031044749778962) (lf 846776247694688404) (lf 123709622395033) (lf 3260747)) (node (lf 2080595991) (lf 68723570810925) (lf 1876195) (lf 138548666662936)) (node (lf 95119098552483) (lf 1026932878649892996) (lf 13651140118577370775602) (lf 136352327729216)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1835104) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239321546787) (lf 8560262142083443769540) (lf 8389615675)) (node (lf 10403111059) (lf 11215841098488869093392) (lf 103367511432038389123694614) (lf 3227943)) (node (lf 119307280507029) (lf 106115288719529) (lf 53332555767837) (lf 3318163)) (node (lf 87046201075363972919820304) (lf 139100905971869) (lf 15638225095) (lf 123156577386536))) (node (node (lf 40133852274697) (lf 57727649128457) (lf 14027432077) (lf 8120967233)) (node (lf 46731190509573) (lf 3959840803) (lf 66526426882073) (lf 3473717)) (node (lf 50031738740763) (lf 9150418326558640242840) (lf 139103322218653) (lf 3408249)) (node (lf 123708011454609) (lf 1441187618913386528) (lf 136904835899561) (lf 100067638165556))) (node (node (lf 42334217674757) (lf 32438613270563) (lf 5839167571) (lf 3482023)) (node (lf 117110136283269) (lf 11363464594523139899412) (lf 136904298930391) (lf 3547567)) (node (lf 103914654638229) (lf 33539064504349) (lf 6510223393) (lf 85772107743256)) (node (lf 1351717) (lf 11953940561512800755716) (lf 130307430383788) (lf 1490998))) (node (node (lf 5436088337) (lf 130304812884133) (lf 12544182333624451366932) (lf 3227927)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3375445)) (node (lf 10805829783) (lf 106115557187741) (lf 59930162520101) (lf 102265050841116)) (node (lf 125905692565667) (lf 21878194247) (lf 15168323762) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 123159530176596) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 44535120437257) (lf 2039929)) (node (lf 14026940553) (lf 3288719403) (lf 121510330671253) (lf 3473689)) (node (lf 963870386419851410) (lf 12416639155) (lf 104576584825608357357961242) (lf 3539285)) (node (lf 1318945) (lf 103916399599773) (lf 13134568224772871192612) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 2031736) (lf 11074117765) (lf 11074117765)) (lf 11342766243) (lf 876635) (lf 8389501021)) (node (lf 29138736029715) (lf 106114751733905) (lf 118761685827734) (lf 3522857)) (node (lf 6789122479188201341064) (lf 106115288703145) (lf 123709890978005) (lf 3424613)) (node (lf 123705863954585) (lf 12953542839) (lf 66527500738633) (lf 98967589650476))) (node (node (lf 92919001325701) (lf 10920940892388331913224) (lf 15906480269) (lf 3187075)) (node (lf 99516339626131) (lf 12550856883) (lf 48933972287513) (lf 3506487)) (node (lf 120409073885339) (lf 11585104750433446281258) (lf 8265136760400524181660) (lf 3539321)) (node (lf 6644129827) (lf 106115557171377) (lf 68726792478821) (lf 117659824472116))) (node (node (lf 112711552966797) (lf 11544125602) (lf 14698586323) (lf 3244301)) (node (lf 30238247673875) (lf 99517816152213) (lf 123709622493385) (lf 3227975)) (node (lf 8117288054694580748428) (lf 35738221977645) (lf 123709823844560) (lf 109961363914776)) (node (lf 29140078370853) (lf 117111478853765) (lf 974899) (lf 138550948364346)))) (node (node (node (node (lf 1089541) (lf 138552693194836) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 99135754527527676485877768) (lf 136904835801273)) (node (lf 7674638256168252833928) (lf 26941189365801) (lf 990909030104334484) (lf 3244315)) (node (lf 10330573015638421454868) (lf 12282388647) (lf 120960977617050) (lf 3539287)) (node (lf 18143888220177) (lf 106115557138589) (lf 130307497435301) (lf 138548935098396))) (node (node (lf 13221798021) (lf 1384489) (lf 6241755205) (lf 16980476092)) (node (lf 15944596496389) (lf 3691421747) (lf 48934106603593) (lf 3457325)) (node (lf 7969822190145161576584) (lf 136901614280873) (lf 121510733455517) (lf 3285391)) (node (lf 123705863938201) (lf 1581215) (lf 16712016101) (lf 109962706092076))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 1513262256791060496) (lf 3285391)) (node (lf 117108525703317) (lf 12550824083) (lf 66526963769369) (lf 3522875)) (node (lf 1286173) (lf 846779546229620890) (lf 1576312652513886238) (lf 3416479)) (node (lf 12013838499) (lf 46734412161093) (lf 68726792429613) (lf 102266795671606))) (node (node (lf 1302673) (lf 90673421238059478307651620) (lf 14698569875) (lf 3244303)) (node (lf 47832447000599) (lf 846777897163571364) (lf 119311307448473) (lf 3162443)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 1013430876934635680) (lf 125354526933016)) (node (lf 55528088969221) (lf 125907840311429) (lf 811091) (lf 123158187999296)))) (node (node (node (node (lf 4630618117) (lf 136353804124246) (lf 4630618117) (lf 4630618117)) (lf 8412526037914533249156) (lf 119311039013063) (lf 136904768684216)) (node (lf 10403094675) (lf 26941055115281) (lf 103367511432038939215151174) (lf 3277089)) (node (lf 88520954929301) (lf 101717107974313) (lf 51133398294557) (lf 3277149)) (node (lf 35736342700049) (lf 139101174472861) (lf 1044961022799544484) (lf 109962437656616))) (node (node (lf 40133852209157) (lf 57727649128487) (lf 14027432133) (lf 8389599329)) (node (lf 46730922074117) (lf 3959873587) (lf 53332287348761) (lf 3375413)) (node (lf 32437539397651) (lf 136902151184537) (lf 123709890928797) (lf 3228023)) (node (lf 106113677861009) (lf 105565600006302) (lf 16712016041) (lf 125355869110316))) (node (node (lf 1155085) (lf 8560118009301034107016) (lf 123159329734856) (lf 3416479)) (node (lf 99516339626117) (lf 1387141674136125476) (lf 136903762043093) (lf 3440961)) (node (lf 88521223397525) (lf 35738222026781) (lf 53332690051105) (lf 3244417)) (node (lf 12013887651) (lf 55531042086981) (lf 139104127590573) (lf 117659958689846))) (node (node (lf 2214731785) (lf 130303739125925) (lf 51132995510293) (lf 3358995)) (node (lf 10256777044239291965458) (lf 846777897163456660) (lf 136904298930329) (lf 3293515)) (node (lf 6375596059) (lf 68723570810909) (lf 15369789603) (lf 92369446043676)) (node (lf 99517145063587) (lf 1026937276696404100) (lf 1859795) (lf 138551351017536)))) (node (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 7969930299079227113608) (lf 8255266875)) (node (lf 12013723795) (lf 11215908654132681342992) (lf 119311441748167) (lf 3375401)) (node (lf 119307280507017) (lf 136902151184567) (lf 68725987057693) (lf 3342687)) (node (lf 87046201075363972919787536) (lf 139100905906333) (lf 1908935) (lf 125355600674856))) (node (node (lf 40134926016521) (lf 10920688686960707141640) (lf 14832738501) (lf 211114555015264)) (node (lf 46732801187861) (lf 12282405043) (lf 53332287332425) (lf 3506485)) (node (lf 10404368998033204142098) (lf 9150449853405433495704) (lf 139103053717709) (lf 3424633)) (node (lf 8265006124671624773784) (lf 12953559225) (lf 128108474212521) (lf 102266661453876))) (node (node (lf 42334217805837) (lf 58827831877675) (lf 6107603027) (lf 3514795)) (node (lf 6641530511650192507012) (lf 1387141674136010772) (lf 123709622509721) (lf 3178821)) (node (lf 121506840682645) (lf 68723570860085) (lf 106389051217826615441096736) (lf 92369177608216)) (node (lf 24741763391523) (lf 117111747322053) (lf 138554371571884) (lf 136351656640566))) (node (node (lf 9731940489) (lf 6936768500368374268044) (lf 12544200348022960848916) (lf 3277079)) (node (lf 118209782145171) (lf 1396180759362289702) (lf 1794139) (lf 3391829)) (node (lf 1319071) (lf 139101174472891) (lf 59930430971973) (lf 105563585773596)) (node (lf 125906229436579) (lf 14430052551) (lf 8121147479) (lf 1638472))))) (node (node (node (node (node (lf 1335429) (lf 125358553464916) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 57729259970569) (lf 8121147497)) (node (lf 11879587985) (lf 3288719399) (lf 990910679573217476) (lf 3490073)) (node (lf 1253401) (lf 101717107957927) (lf 14832853203) (lf 3359063)) (node (lf 18144022470681) (lf 139100906021037) (lf 13134568226422339960868) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 2064508) (lf 13221601413) (lf 13221601413)) (lf 12282306727) (lf 181426532859980) (lf 14020088513050138345532)) (node (lf 46730922074131) (lf 105564995944592) (lf 118211594469526) (lf 3195179)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 139103322218715) (lf 3457381)) (node (lf 123708011454623) (lf 12953542815) (lf 66527500738601) (lf 100067101294636))) (node (node (lf 92919001391241) (lf 101716168335525) (lf 8707854109071898083468) (lf 3195139)) (node (lf 117108525670547) (lf 12282388643) (lf 66526426865689) (lf 3522871)) (node (lf 837756402579759250) (lf 11585104750433446281242) (lf 9298167940976811344028) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 106115557171361) (lf 59930565189677) (lf 125356405981236))) (node (node (lf 918828892453707908) (lf 12483657899) (lf 14295916691) (lf 3326221)) (node (lf 47830433718291) (lf 103916265447589) (lf 136904298930389) (lf 3342663)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 123709823844512) (lf 116558433779736)) (node (lf 24741763391493) (lf 125907571875973) (lf 1007715) (lf 109964048269376)))) (node (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (lf 125906229436549) (lf 99135754527527676485861384) (lf 16712007896)) (node (lf 1812127763) (lf 35737416622125) (lf 990910679573102740) (lf 3277083)) (node (lf 10330573011789929414664) (lf 12282388631) (lf 1810525) (lf 3359067)) (node (lf 35736342732825) (lf 139101174472885) (lf 1062977070778040516) (lf 94569274638376))) (node (node (lf 7231862348606289805445) (lf 22542605918217) (lf 7315497029) (lf 16980345020)) (node (lf 29139004497941) (lf 3959857203) (lf 66526426882133) (lf 3522861)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 139103053766813) (lf 3482023)) (node (lf 106113677893777) (lf 1532087) (lf 15638241481) (lf 116559775957036))) (node (node (lf 900803498022609028) (lf 8560081976655523119240) (lf 123709085556937) (lf 3326211)) (node (lf 99516071190661) (lf 6863008549520194945170) (lf 66526426767385) (lf 3350935)) (node (lf 51129505521677) (lf 1548349) (lf 1576312102422495262) (lf 3441021)) (node (lf 15235063971) (lf 55531042054213) (lf 59930162339885) (lf 105565330604086))) (node (node (lf 1294480) (lf 90673421238057828838834188) (lf 981902380739747986) (lf 3260687)) (node (lf 47832446984211) (lf 846777897163571348) (lf 136903762026649) (lf 3195211)) (node (lf 2214846487) (lf 68723839311901) (lf 7181475939) (lf 1245208)) (node (lf 55528894341157) (lf 125908377182341) (lf 811059) (lf 125357211287616)))) (node (node (node (node (lf 4630683653) (lf 138552827412566) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 128107132035271) (lf 136904768684216)) (node (lf 12013707411) (lf 35737416605713) (lf 103367511432038939215151126) (lf 3293473)) (node (lf 84122774184073) (lf 101717107974297) (lf 53332555767885) (lf 3162463)) (node (lf 53328528744465) (lf 103915996946589) (lf 1062975421309026468) (lf 116559507521576))) (node (node (lf 40134925950981) (lf 57727112241161) (lf 14832771277) (lf 8389599297)) (node (lf 46732801155093) (lf 3691405347) (lf 66526426882121) (lf 3391797)) (node (lf 50029725442067) (lf 136901614182553) (lf 139103322218701) (lf 3252619)) (node (lf 123705863905425) (lf 1581121) (lf 15638012073) (lf 1409068))) (node (node (lf 24740957921293) (lf 1400875) (lf 114912656949392) (lf 3449251)) (node (lf 117108525670533) (lf 1387141674136125460) (lf 119311441764505) (lf 3506497)) (node (lf 103914654638235) (lf 68723839311931) (lf 6510321697) (lf 3277185)) (node (lf 15235113123) (lf 55531042021381) (lf 130307497500845) (lf 123157516910646))) (node (node (lf 3288473609) (lf 130303739125901) (lf 12544200349672429731908) (lf 3490067)) (node (lf 87421443301523) (lf 1499191) (lf 136903761928345) (lf 3342667)) (node (lf 6375596055) (lf 68723570745373) (lf 1859747) (lf 94568469331996)) (node (lf 125905424130211) (lf 1630279) (lf 1859763) (lf 116561655005256)))) (node (node (node (node (lf 11074084997) (lf 1867876) (lf 11074084997) (lf 11074084997)) (lf 30239724199971) (lf 8560262138234951729288) (lf 8255135803)) (node (lf 12013756563) (lf 106114751766697) (lf 118761685926086) (lf 3408169)) (node (lf 88520954912905) (lf 101717107875993) (lf 68725718556749) (lf 3408225)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1859783) (lf 1376296))) (node (node (lf 40134926082057) (lf 10920940892388331929636) (lf 15906480325) (lf 211114554818624)) (node (lf 46732801122309) (lf 12550840499) (lf 66526963769429) (lf 3522869)) (node (lf 120407194837147) (lf 9150449853405299277976) (lf 121510330736797) (lf 3449251)) (node (lf 8265006124671490523280) (lf 12953559217) (lf 136904835670185) (lf 105565196386356))) (node (node (lf 9887797112474236461060) (lf 58827831894059) (lf 5704933395) (lf 3547567)) (node (lf 7822122132367603810436) (lf 101716973740181) (lf 136903762043081) (lf 3227973)) (node (lf 121508719730837) (lf 33539064438813) (lf 123709890961617) (lf 98966247473176)) (node (lf 55528088969251) (lf 125907840344261) (lf 1007735) (lf 138550679928886))) (node (node (lf 14026940557) (lf 8707709976289488486540) (lf 12544200349672429617172) (lf 3375385)) (node (lf 819742003801809042) (lf 1396180759362289686) (lf 6376104027) (lf 3424597)) (node (lf 10671579287) (lf 103916399665325) (lf 13134568226422340206660) (lf 109961632350236)) (node (lf 99517413531813) (lf 14362935495) (lf 8121147447) (lf 136352864600136))))) (node (node (node (node (node (lf 1335443) (lf 1736788) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 99135164195684672269221896) (lf 8121147481)) (node (lf 14027071633) (lf 3154468903) (lf 990910679573217428) (lf 3522841)) (node (lf 18143619768341) (lf 12416639143) (lf 14832853147) (lf 3408215)) (node (lf 35736342749209) (lf 139100906021021) (lf 130307497681093) (lf 1277980))) (node (node (node (lf 11074183301) (lf 138555109113976) (lf 11074183301) (lf 11074183301)) (lf 12282290339) (lf 1794253) (lf 139104127525053)) (node (lf 29139004465171) (lf 105564995911824) (lf 1777753) (lf 3309867)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 123709890977949) (lf 3506533)) (node (lf 88521223381137) (lf 1581243) (lf 57731139051561) (lf 102266124582956))) (node (node (lf 110511187435657) (lf 97318121808009) (lf 1712209) (lf 3227907)) (node (lf 117110136283283) (lf 12282388627) (lf 66526963769417) (lf 3359035)) (node (lf 981871590655615122) (lf 94905178115550791936065562) (lf 9298167940976408625308) (lf 3219847)) (node (lf 11208532131) (lf 869298094524989600) (lf 68726792478765) (lf 1474612))) (node (node (lf 385055) (lf 12483649698) (lf 14698602707) (lf 3162383)) (node (lf 30238650343447) (lf 103916265447573) (lf 123709622493337) (lf 3408201)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 123709823778976) (lf 117657945423896)) (node (lf 55528357437477) (lf 125908377247941) (lf 1007699) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 114912455614661) (lf 16712007864)) (node (lf 82814444134824463330082835) (lf 35737416622121) (lf 1761367) (lf 3490077)) (node (lf 10330573015638421454856) (lf 12282290327) (lf 53332555817045) (lf 3490139)) (node (lf 53328528777241) (lf 106115557073053) (lf 1062977070778040484) (lf 100066832859176))) (node (node (lf 1122313) (lf 57727112241189) (lf 5167947789) (lf 139104060407996)) (node (lf 46731190542357) (lf 3557187619) (lf 48934106603545) (lf 3244337)) (node (lf 1269787) (lf 106115288604825) (lf 123709890928845) (lf 3359091)) (node (lf 123705863938193) (lf 1532063) (lf 15638241449) (lf 117659287601196))) (node (node (lf 900812294652502148) (lf 8560118005452542083208) (lf 123709085556881) (lf 3350935)) (node (lf 117108257235077) (lf 1482805) (lf 123709622509781) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 1843297) (lf 3473789)) (node (lf 11476983971) (lf 46734143692805) (lf 68726792233005) (lf 109963377180726))) (node (node (lf 1187857) (lf 90673421238059478307602444) (lf 1744981) (lf 3293455)) (node (lf 47832447049751) (lf 828761849185206420) (lf 136904298930377) (lf 3244363)) (node (lf 6375612447) (lf 33538661785629) (lf 6778806307) (lf 136349643374616)) (node (lf 55528894275589) (lf 954875284611965060) (lf 679987) (lf 1572928)))) (node (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 119310502125705) (lf 8389615707)) (node (lf 14161191059) (lf 35737416572945) (lf 103367511405016791359471638) (lf 3359011)) (node (lf 101715094462613) (lf 136901614297269) (lf 68725987057749) (lf 3211615)) (node (lf 53330676293657) (lf 139100905971885) (lf 1908963) (lf 117659019165736))) (node (node (lf 22541666230281) (lf 57727112224777) (lf 15906513101) (lf 8389402689)) (node (lf 29139004465157) (lf 3691405331) (lf 48934106505241) (lf 3424565)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 123709890863261) (lf 3375481)) (node (lf 123708011454617) (lf 4362477601) (lf 136904835899593) (lf 138550008840236))) (node (node (lf 24740957888517) (lf 32438747504683) (lf 1728595) (lf 3457285)) (node (lf 117110136348821) (lf 1387137825643986964) (lf 123709622509769) (lf 3522881)) (node (lf 103914386186389) (lf 33539064504365) (lf 6510288929) (lf 3309953)) (node (lf 8338730055520019054755) (lf 11953868503918762827780) (lf 139104127393965) (lf 125356540198966))) (node (node (lf 3288604689) (lf 130304812916909) (lf 12544200349672429731860) (lf 3211543)) (node (lf 100615582834835) (lf 65424633159703) (lf 9150593986187843240136) (lf 3178833)) (node (lf 10805829787) (lf 106115557187765) (lf 1876069) (lf 100066027552796)) (node (lf 99517413499043) (lf 21878079559) (lf 1728691) (lf 117661166649416)))) (node (node (node (node (lf 13221568645) (lf 136354743648356) (lf 13221568645) (lf 13221568645)) (lf 1324087980348203042) (lf 8560262142083443769480) (lf 2072701)) (node (lf 1220629) (lf 97318390276241) (lf 118761685926038) (lf 3424553)) (node (lf 119307817394325) (lf 136901614297257) (lf 68725718556701) (lf 3514795)) (node (lf 123705863954589) (lf 9298023808194401632412) (lf 127558517047462) (lf 136350717116456))) (node (node (lf 9740205152083120300036) (lf 10920940888539839889416) (lf 13758931085) (lf 211114286383168)) (node (lf 99516071190675) (lf 12148170915) (lf 53332287332377) (lf 3359031)) (node (lf 102814874558611) (lf 1531963) (lf 139103053717661) (lf 3473785)) (node (lf 1335331) (lf 12953559201) (lf 7181459499) (lf 109963242962996))) (node (node (lf 86321394720901) (lf 10994736874783114616866) (lf 5839151123) (lf 3178761)) (node (lf 1237015) (lf 103915996995749) (lf 119311441666201) (lf 3342661)) (node (lf 121508719730829) (lf 68723570860077) (lf 123709890961569) (lf 100065759117336)) (node (lf 55528357404707) (lf 112713432342661) (lf 974947) (lf 105565599039546))) (node (node (lf 10805715081) (lf 8707709974640019669132) (lf 119311307530437) (lf 3408153)) (node (lf 963857191877664914) (lf 11437512780695877238806) (lf 6241869851) (lf 3473749)) (node (lf 1302683) (lf 103916399665309) (lf 13134568226422340206628) (lf 116558702215196)) (node (lf 125905692598437) (lf 1646665) (lf 7986667575) (lf 138551887888456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9a414c3e10909 0x98a415c4b10996 0x67c036482d8392 0x1d2c35a482f835e) (w 0x1ce2419c7391063 0x195435b48358e96 0x20e61c6862a906f 0x1bba41dc5310c51)) (q (w 0x421286470e6a 0x20fe03583b2907b 0x210629285350851 0xe72421c74b0df5) (w 0x10a2422c3a9075a 0x212629488478a76 0xb5236bc65d0dad 0x1cb4392484b8556))) (q (q (w 0x15fc427c6b9109b 0x1926324864690a3 0x1d1c33448538002 0x215600080690c8a) (w 0x215e39d873d0da5 0x1b3c42cc7510d7d 0x216e195860e8d9f 0x183a42ec46b0bf1)) (q (w 0x216439b485f862e 0x218e276861090c3 0x1d2c3a448658642 0x9f40e482668e93) (w 0xab416a41c98502 0x6d427985688503 0x21a632d870090cf 0x189416a88370e99)))) (q (q (q (w 0x13843fb486b855a 0x21be0f482d290db 0x1af4304865d0e85 0x6940dc806c90e3) (w 0xdc40f682d290e7 0x21de0f182d290eb 0x193e034864f0ce1 0x197a338c0d705e1)) (q (w 0x1a401f86670e8a 0x1cbe39785f090f3 0x1fda43dc1b500d9 0x1194243487d895a) (w 0x21a435d487f8182 0x220e3a5867e9103 0x221e08688858d6a 0x1af2444c4610939))) (q (q (w 0x222e16a86bd8cba 0x10a2446c4b90fed 0x224629b888f8a4e 0x17e2449c5c10c55) (w 0x1cf439d489588c6 0x1b1632e86c48e77 0x225e16080c705d9 0x121a44cc5ab0c1d)) (q (w 0x14fc316489b8a62 0x227e424862c913b 0x164a450c5730bf1 0x3fa451c5f308fe) (w 0x176a452c3110302 0x1d1c37648a78882 0x22a603484250cd2 0x22ae35f87510cf9))))) (q (q (q (q (w 0x7342fc48ad8216 0x22c6240862c915f 0x1a6a459c4d30c21 0x22de17f88b590b2) (w 0x184245cc5ab0c19 0x80c12748bb862e 0x204a45ec5bb0652 0x18b245fc4f509be)) (q (w 0x16dc30a48c1871a 0x1c8e39e87228c2b 0x1ce2461c0c10011 0x231e23c88c59086) (w 0xee2352c7470d49 0x30409448c986ca 0x20c436848cb89d6 0xd9446482d1119b))) (q (q (w 0x23262e9862a85a3 0x233e3da829d0fdd 0xa740fe83230491 0x234e05f82ec91a3) (w 0x1d2c35448d58582 0x1a263a386888d53 0x12f423e46778cee 0xfec2cf48d78a32)) (q (w 0xdcc28f862491b3 0x2376286862e91b7 0x11e230ac4f50c29 0x230c24448df88b2) (w 0x18aa461c5f30ae6 0x121a470c5d30722 0xafc17548e388c6 0x239e0f982ea91cb)))) (q (q (q (w 0x1c82474c74b0e41 0x1cb43554835906a 0x23ae32c86b88d57 0x23b611082c50621) (w 0x1bfa477c17b00d9 0x1b237fc7250e5a 0xaac17d43a5874a 0x23ce427858091e3)) (q (w 0xaac16b48f585ae 0x23e61f0859291ef 0x23ee14e81fd04a5 0x12823a7c72d0e9d) (w 0x196439f44a187f6 0x20942e9862891fb 0x24061cb82ea91ff 0x240e21e843b0c51))) (q (q (w 0x1704482c50d0c51 0x242646682da920f 0x163a485c1f71201 0xbc2486c2090ba6) (w 0x24461cb890f83ee 0xb62489c5710b19 0x220423c49159102 0x9440e38252922f)) (q (w 0x246e1d5806c9233 0x24761b1834f0f4d 0x18b248fc6391031 0x248e29f89218726) (w 0x18b2492c3990c59 0xe1c31649278a72 0x18b2495c53f1253 0x9841a5492d8a1a)))))) (q (q (q (q (q (w 0x24c63198818925f 0xbba1d7c3af00d9 0x196c34749338406 0x1a3e37684248cb7) (w 0x1632376c5730b1d 0xc8c47d493587c2 0x24de199861091f7 0x1d3437ec73d0df9)) (q (w 0x24ee42782d29273 0x1ac0de493d8b02 0x17cc2cf41bb8376 0xb4a0dec3fb0942) (w 0x128249fc2ad069e 0x10924a0c46101f2 0x2222321c6430dd6 0x33c24446eb87f6))) (q (q (w 0x251623184849287 0x164a4a3c4670939 0x17e24a4c20507da 0x16b42c9494b88c2) (w 0x122a4a6c57107c2 0xaf4175494f88c6 0x1104214495186ee 0x25561b882d292a7)) (q (w 0xb6a4abc7510e09 0x13942464959816a 0x14a44a7495b8a62 0x257641982d2929f) (w 0x7b40f485b30f19 0x18224afc5a10b0a 0x167a4b0c5fd098e 0x258e2b883fb0b5a)))) (q (q (q (w 0x21ea4b2c0f90621 0x7c1f741a38346 0x93c2c78593087a 0xd5c1568876803f) (w 0x259e27088b890f7 0x25a631285e50afd 0x195432c874d0e4a 0x164a32ac6b70d72)) (q (w 0x1c7c342496b87ca 0x25b60be81488d0b 0xbea0e7c1cf04cd 0x192c378496f8436) (w 0x2d423c464b884a 0x25c62d7858e8de3 0x25ce19084f30c21 0x130c4bac03d0221))) (q (q (w 0x16de2db860c92ef 0x18424bcc18f12e9 0x25f6199897b89c2 0x237a4bfc3cd08f9) (w 0x12ec4bf4981879a 0x16042f5847892ff 0x2ec28c897e9307 0x25b604c896c930b)) (q (w 0x261e25f81970215 0x1a722a9c5530215 0x1bea4c4c58511d2 0x1cb434148839106) (w 0x1c844c146838d42 0x1bbc21247218df6 0x160437f84789317 0x1ce430485df0bc2))))) (q (q (q (q (w 0x25e2329c7210ca6 0x10fc2ca46ff815e 0x263610482f08e43 0x263e101832305d5) (w 0x11da34fc73d0d3d 0x17ec22c8609118a 0x264639b8608918b 0x1a8232cc6590d41)) (q (w 0x18c13f48fd91fa 0x26562d8860c9327 0x522438c87105a9 0x35c17640938126) (w 0x25764ae8608932f 0x4424ccc33310c5 0x19a4034499b910a 0x197632e86868cd3))) (q (q (w 0x25e2340c73d0d01 0x1d3c39246878992 0x1d3e150806c8e4b 0x25e607585ff05f9) (w 0x1842452c2211149 0x24e423b499d89b2 0x23ac35049398c4a 0x23ae06f84a48d43)) (q (w 0xb5c4cfc5ef08ed 0x268e10b83109343 0x23da140c35b0501 0x38c42a49a583d2) (w 0xaac4aa49a781ce 0x26a62f3847692ab 0xacc1dc86cf12f1 0x26ae28b84768d9f)))) (q (q (q (w 0x15fa20ec04b0839 0x17a42f686250e4a 0x26b60ec82488e4b 0xbca4d7c0b50221) (w 0x17dc24449b18716 0x112420549b385de 0x26d6294850a8893 0x26de056835905a9)) (q (w 0xb524dcc2ab05fd 0xb524ddc2ad069e 0xbc24dec111110a 0x26f24dfc2bd06fa) (w 0x10924e0c4bf016a 0x2b44de46f58dea 0x271619182f29387 0x271e16a888108ed))) (q (q (w 0x43a4e4c4d9093d 0x27364bc89cb9156 0x1fc00d811d0099 0x273e19582f2823b) (w 0x18b4315850512a5 0x27462ba85f892a7 0x4324e9c0e30219 0x1cd436e49d581d6)) (q (w 0x1d14320800093af 0x1840d3816a8c83 0x276613081d6834f 0x276e0f8826104f5) (w 0x127a4eec4c10ca5 0xf2421049df81be 0x1c044d7847d005e 0x1aec3a5871f0cfe))))))) (q (q (q (q (q (q (w 0x15a40c180b50d6a 0x1f841d187d8935f 0xdc416a82810556 0x168426b89ae8747) (w 0x1c0423b85e10c12 0x131405a86bb0e3e 0x26be35a874b0e72 0xbec3f081c10685)) (q (w 0x4340b680f3074e 0xf3c2028001137a 0x4324f0c0b5098a 0x1fec00884d713be) (w 0x19e436e89e107b2 0x109437787350c8e 0x171c05a84c51022 0x182431285cb0b9e))) (q (q (w 0x179c22c845d08b6 0x11dc22b85ef0bc2 0x1ce43a6870108fa 0x1c7c35f86c70cfe) (w 0x1aec3a8874b0e7a 0xe8c35986b50d6e 0x2d426283710a1a 0x178c2f089c68747)) (q (w 0x1fbc1d188188c8f 0x109c2a243a38c66 0x172c40e45458a8e 0x1b7622c84968a8f) (w 0x246c377c0450115 0xf1c1d383a102be 0x187c16781b7065e 0x2786151891a82bf)))) (q (q (q (w 0x24c413487ef02be 0x246a0afc3a30eda 0x5741d049e388a2 0x1141e3812d074e) (w 0x1584197891b0546 0x9a430f82cf0aba 0xe8c0af876d0fde 0xec4036415d9262)) (q (w 0x15761d487ee82bf 0x21da2b0c2a300d9 0x78c3cd49e58556 0x13044ae49e783da) (w 0x278c2b449e98b52 0x27a43fd84f113d7 0xdc40f1876d036e 0x1f643ce82ab0bfa))) (q (q (w 0x24c40ae855d0fde 0x604036415d8746 0x6a40db85448747 0x27b607b812293d3) (w 0x11da4f7c02300c9 0x15c42c849f188b2 0x11c42c0459183fe 0x27a44f549f38bd6)) (q (w 0x11bc25384c50eda 0x26bc1b982d493eb 0x6c43b68787016a 0x143426b89eb036e) (w 0x26be31988190556 0x4341fa802f083d 0x1d2c382867f092e 0x168437c86fb0ea2))))) (q (q (q (q (w 0x2d407588c508ee 0x15a220fc4590bfa 0x143420f876d13d2 0x26bc408881913ea) (w 0x107e30f846f0c66 0x1afe3a886bf12f1 0x1db405a84770df2 0x204422c841f09e2)) (q (w 0x27d4155850d135e 0x278c30f86331032 0x257220fc6331032 0xaac2fe85a503d2) (w 0x1c1619783c68df7 0x11f42f3857b0c49 0x1d34380860908ee 0x1d2c39e871f0e72))) (q (q (w 0xb5435a86b70d76 0xdcc05d82ab0bfa 0x1f6420f87ee935f 0x17ec2fe87d2883f) (w 0x27a60f487b293c7 0x27ae25e84c50ed1 0x128a336c72b0cd9 0x85c17d472b87f6)) (q (w 0x199c3a2869093eb 0x27cc23a49f780d2 0x1de24fdc3cd13f3 0x1e724fec37306b6) (w 0x16a42e083c90b22 0x1824312847d0b42 0x1c7c39c874d0e02 0x1adc35d874b0e7a)))) (q (q (q (w 0x26bc16a881d0d6a 0x1e1c30c84c10176 0xe9c4fe87e10ff6 0x1ad628685fd0556) (w 0x1f6235bc1d10bf1 0x107c3f788910d6a 0x168c304441f9262 0x57420f87b48d6b)) (q (w 0x107e021812282bb 0x1daa380c1e91039 0x4b239ec75b03d2 0x267c16a49318096) (w 0x5762ae815c933f 0x4ec00086490d15 0xd1e09d83468c93 0x1822345c7510e5d))) (q (q (w 0x17b42bf472f8b52 0x27f62b981d6935f 0x1b1a4ffc08511dd 0x1b6436546c78ea2) (w 0x1cfc42685848d97 0x28062d2881c8e7f 0x2501c26704f5 0x4bc0b346458c8a)) (q (w 0x280e0138a02940b 0x1072336c66d00d1 0x3ac24a441d87f6 0xafc4854a0788b2) (w 0x22f602588bc9217 0x26d2488c2bf1221 0x16bc2c849b588c6 0x281e2578a068b23)))))) (q (q (q (q (q (w 0x1bfa462c4ad1189 0x193400046ff8976 0x193632880188003 0x1a200cc6570031) (w 0x199c03446518cd6 0x1a633780688caf 0x23a333c675011d 0x1a5c0e2408f8ce6)) (q (w 0x10963798424838b 0x140a335c70f0a05 0x1cc42f845038e1a 0x180639986008be3) (w 0x712047c751011d 0x1d4428141c58ea2 0x6639680188a07 0x1c22337c71f0dd1))) (q (q (w 0x1c7c33346738e3e 0x19ae38f866a8ccf 0x193233ac74b0d91 0x1b64356464d8e96) (w 0x1a8e36c86a28d2f 0x195a356c7450e29 0x1d1c32246578e8a 0x1a3e3a3868e8c8b)) (q (w 0x19e2364c7350dc5 0x1cd434c46798e6a 0x180639a86008d33 0x1a234ac7190d29) (w 0x1c6421240698e32 0x19963668664884b 0x281a000c6cd0001 0xb2400446cd8bfe)))) (q (q (q (w 0x1b8e15582fc8db3 0x1ba63b981e90f09 0xe92379c5f70915 0x10f424547098542) (w 0xac4429470d8882 0xb2c36c470f855e 0x12d426687668db3 0x1c5444687628e2b)) (q (w 0x1c6641886c08e2b 0x1c7e15586e305aa 0x2660be80990205 0xfba0bec1e70485) (w 0x164c2c7872d887a 0x1cce2d585710e63 0x8fa39ac5c10afd 0x9020edc21903b6))) (q (q (w 0x1d164d3821b0516 0x1d1e3f783270f8d 0x11f23a5c3270c21 0x8644d34751879e) (w 0x794326488d8436 0x2e402b83cf006a 0x193619b861083cb 0xbb2503c5f30939)) (q (w 0x24504c2c10186 0x283615f80089417 0x283e15f81f705d5 0x16c4508c4dd0c19) (w 0x285605a82d49427 0x18b250bc45d08ed 0x13642b24a19869a 0xa4c02a826e9437))))) (q (q (q (q (w 0x1174071808e80ab 0x1c6638c82d6943b 0x287e1e382a11235 0x28862d383cd1305) (w 0x11da511c4dd0b6d 0x1a1443486cd0aa6 0x12fc35986bb12ae 0xfda512c0eb08b2)) (q (w 0x1aca364c6510d92 0x1a4235fc2b30d7e 0x5bc0cc854b0d5a 0x42c36684fd006e) (w 0x1a143398477021a 0x12bc36086c31086 0x16020b7c0eb08b2 0xaec1754691879a))) (q (q (w 0x1406e46ad862e 0x16ac2c74a27800e 0x146423b4a298ae2 0x22515c4bf015e) (w 0x210c23e4a2d8186 0x28c64ab867c945f 0x12fc4c38a33892a 0x37c0864a3588b2)) (q (w 0x85c1778311013e 0xaec121824103b2 0x28de0f3857e8483 0x90251cc5d10851) (w 0x25fa120c6a30cba 0x1ed251dc67f1086 0x28ec37f4a3d8522 0x28aa51dc0af0a32)))) (q (q (q (w 0x10bc02e4a3f9102 0x90a520c6f10026 0xe6c3c34a438d42 0x27a60f189e8948b) (w 0x291e4ac888512ed 0x199a524c31b0c1d 0x193c22e813301c2 0x96c4c586f510a6)) (q (w 0x2d4156825904ae 0x96c321866081c3 0x190e137826b00ba 0x9ac02d805701c1) (w 0x1aac35d805504de 0x1560f189590d72 0x21a416b85ef0de1 0x160439487270d7a))) (q (q (w 0xf742d6858c80af 0x116c287847680b7 0xf761d487da81c3 0x184a333c699043d) (w 0x13bc2db46138b62 0x81c0fb8a2c9497 0x184e2778612945b 0xbca526c3930ee5)) (q (w 0x27dc0cc4a4f840e 0x294605a89ba93ef 0x13f622d84fd08ed 0x116c09b85130a06) (w 0x192c38985208a07 0x11dc215847894a7 0x11f252bc68f14ab 0x174c40e4a59885a)))))))) (q (q (q (q (q (q (q (w 0xbcc15d833a8ba7 0x29545294a5b85e2 0xdc0c9811094bb 0x2986069800894bf) (w 0x7742bf4a638186 0x29962fe87b883bb 0x1592533c2ad1429 0x175c2144a6989ae)) (q (w 0xdc0c5811094d7 0x8fc06f89a294db 0x29be14982429347 0x1f42538ca391039) (w 0x7ac1214a738752 0x223417e4a758062 0x119c2fc4a7785f6 0x17f41d4878e94f3))) (q (q (w 0x15c42d6858e94f7 0x7762b781dc94fb 0x29fe0c480e7021d 0x283617882c11419) (w 0xa6e03486b10535 0x1ac61aa835b0f79 0x210c1ea81eb1305 0xafc5304a8191d2)) (q (w 0x298617582f30582 0xd1e2f7845d068d 0x2a0e4c5856f10a5 0x2a1615980e705f9) (w 0x20424b7c2b312dd 0x15f2543c7fb12c6 0x15b451b4a898ada 0x30e061816a946f)))) (q (q (q (w 0x2a2e3a686fd08f9 0x2a3623582c10bf1 0xbb2547c4bf1355 0xc5c15d86ad145a) (w 0x28b625789f08d5b 0x237a356c3950d59 0x11a425048df895e 0x1cb42c94a9181f6)) (q (w 0x8a400281c71452 0x1b0a396c5710b3e 0xe2450f46738ce6 0x1cb62d5872c943f) (w 0x2a4e057818d12ed 0x2a562be85eb08e9 0x2a5e23c88830219 0x167a54cc4d90c19))) (q (q (w 0x7dc5054a9b8452 0x1e9c3bc8a61040e 0xd9c1b5836d0f76 0xc9c50f47a7869a) (w 0x164c2f984889417 0xadc3224a9d87c2 0xb1c0044a9f856a 0x171451b4aa1858a)) (q (w 0xc40558110946f 0x2a9629185649547 0x121c553c02907e1 0x2aae0bc80fc9553) (w 0x42a556c31b0c21 0x15a4efc68513be 0x245c16b405783d2 0x15c2f685eb122f))))) (q (q (q (q (w 0x60407e405783d2 0x2abe269888881fb 0x19ce4bc86730d99 0x3e0078011122d) (w 0x210c16b80170de1 0x3c088867f1062 0x1ab43d4400f8162 0xd84358835f0ef6)) (q (w 0x65c4e047a98fbe 0x1e9e1aa87a6922f 0x1eee1b383550f75 0x1222558c3ed0011) (w 0x80c4e24ab389d6 0x2ade2fb8486956b 0x2ac255cc5710b3d 0xbbc4d982c1057e))) (q (q (w 0x2ac604e850a9367 0x2aee10081f30011 0xf41218683021d 0x1b4c1dc46838b4e) (w 0x2afe2dc860e957b 0x263a560c18f0215 0x1394308498f871a 0x2b16441810a9587)) (q (w 0x15a563c4ef0c19 0x14942144057816a 0x2b2e05a871e9593 0x2a62566c4e50c19) (w 0x28944d24acf8b56 0x22ac0864ad1816a 0x15042144ad385fe 0xf1a56bc52d15ab)))) (q (q (q (w 0x28b256cc1ad0546 0x17b44bc4adb925a 0x1a7442c88e90afe 0x18b234dc2430d36) (w 0x18ac2ec869d8882 0x2b7e441898695bb 0x21ba570c4e91329 0x16cc307486f8556)) (q (w 0x17bc2f08a7695c7 0x2b9e056868695cb 0x250a523c0b5148d 0x14a42434ae987c6) (w 0x2bb6230848495d7 0x198632b866100b9 0x1b8a480c1fd1201 0x17441f748ad915a))) (q (q (w 0xfbe2b985930b1e 0x1e9a577c5330919 0xb4a3d3c7bb062e 0x2d44d547bb9062) (w 0xf242454af188b2 0x15e1e6805695e7 0x2afa57ac31f15c5 0x26bc1694af7863e)) (q (w 0x1c3c05182d4935f 0x1c3e33486510c8a 0x6344cdc99b05b5 0xcd455f4af9815a) (w 0x24de27a893695f7 0x2bf605280b30c89 0x2bfe17f85ef092d 0x1274251846901f9)))))) (q (q (q (q (q (w 0x128e2d884f881fb 0x2bca116c22d0219 0x86442a4af38a1a 0x221c4d248558436) (w 0x2c0638b854a910f 0x6242a48a33021d 0x2c4418870e8313 0xaac4bc871f0d82)) (q (w 0x28c322454981d6 0x16cc42d470f8162 0xbb41608aba9467 0x2c162d9860c9607) (w 0x134c2434b0789b2 0xcc45714b0988c2 0x2c362f286249617 0x1c12587c13d0a15))) (q (q (w 0x67403647058352 0x7a42c2419d835a 0xb4c2f685809623 0x1a6634c86509627) (w 0x15fa58ac2250499 0x1b6c1eb4b17906a 0xf344ee43d78c82 0x23762e088dc8db7)) (q (w 0x2a0a4eec5c11075 0x2c5c3044a838ada 0x15f258bc5e30bda 0xb5a58cc4790bd6) (w 0x2c6e0f482b10146 0xbfa338c3950ce1 0xe2419d422d845a 0x231258ec2f105de)))) (q (q (q (w 0x17f44ae48c58176 0x78c3c74b1f8556 0x2c8e1ae83449643 0x234e160832511a5) (w 0x1c82472c1fb11c9 0x132408847218886 0x105c1fe4b25807a 0x2c9e0fa8008882f)) (q (w 0xd943f94b29840a 0x2b43b24b2b86e6 0x2041274b2d8176 0x18dc4124b2f8496) (w 0x130c2d380569663 0x2cce28f8a2c80af 0x2cd6093801b0255 0x194244dc4cf1135))) (q (q (w 0x44212ec98b04ba 0x2c92019c0b10066 0x186c1a2498b832e 0x19b434688a90276) (w 0x12fc257880c964b 0x2ce61ca82f2966f 0x2259dc3a90fb9 0x273a59ec487018e)) (q (w 0xdfc17649cf8402 0x34e06989ce967f 0x94a473c2bf11cd 0xd7c3d149cf840a) (w 0xd5c3db4b4186b6 0xc425a1cb410f92 0x17042c64311844a 0x229616288a4968b))))) (q (q (q (q (w 0x92e125801d04a1 0x1224243843b07e1 0x14f42958428968f 0x2aec2fb82ee9693) (w 0x1c8c54a4b4b88ca 0x1c8e312874d0dfa 0x116428f80af1271 0x2d360ce83c6952b)) (q (w 0x5a2391c3cd0e45 0x12920b4c383027e 0x229207dc46901f6 0xa3459248a5800e) (w 0xa42b88592969f 0x2d4e13b85da96a3 0x106151804104a5 0x136597804d049d))) (q (q (w 0x89455cc5af1571 0x2d562198454965f 0x4aa5abc52f0851 0x2d6603580450206) (w 0x2b0607584b31581 0xbba5adc34f0e3d 0xb4a100c0cd0402 0x1b142f846a18d42)) (q (w 0x1c6417f45f192f2 0x1ed238cc2ab016a 0x29ac3da45d38ba6 0x16e2b8805a96bb) (w 0x28723d3c7a70f51 0xab44db47a9856e 0x287625f8af0936f 0xfba578c36515f1)))) (q (q (q (w 0x187428143ef800a 0xd1e2f383468a07 0x226a02ac36f00a9 0x2943d4489b88c2) (w 0xd1e22d83468f53 0x2be619780450245 0x16325afc5290c51 0x12a44e34b618be6)) (q (w 0x2d8e28c80bb08b2 0x2d9608788ab0601 0x121a0bec5a702f9 0x7c44ec4b679692) (w 0x158a4ecc2c90aea 0x166c24e4b6988a2 0x2db6103800896d7 0x282447380d30011))) (q (q (w 0x1a7e34f8abc81a7 0xfe2455c8ab05f9 0x2cc440d4abd81d6 0x6bc5b8c7f316df) (w 0x136c2b24b73835a 0x2cfe0648b3e96eb 0x2dde336867b01e5 0x1af44d0c8431341)) (q (w 0x1c8a5bcc7430e72 0xdc08747238b96 0x2c620cac19516f7 0x13a58cc3cd0982) (w 0xfb43794b7d8036 0x2e0622085d896ff 0x2a0250bc0a5142d 0x2d423b4b838166))))))) (q (q (q (q (q (q (w 0x2e1e58b82d6970b 0x59c5c4c0611235 0x1b644974167871e 0xb6a0a1c3830286) (w 0x1464526492f910a 0x19a2526c7990f42 0x1c3e0ca810d0e1e 0xff234ec69d0c55)) (q (w 0x12125c5c4e109ea 0x1fea5c6c3db0a7a 0x264a5c7c81d0b4e 0x141f8843d115e) (w 0x22be13083830592 0x12144c9c53d0851 0x140a188af1723 0x2e4e1f38428915f))) (q (q (w 0x140a188af1722 0x22bc5c68428915f 0x10a2457c0050286 0x7dc3384b8d8baa) (w 0x14fc53586308ce3 0x2e4600281430706 0x2e5600281430851 0x276c031c0630851)) (q (w 0x2e5e00281430706 0x18e002814300c5 0x2d940c4821b0a91 0x3ac01e83670bfe) (w 0x1f1c3fd87d90fde 0x1e745b988190eda 0x1526253818300de 0x15244068b310fd1)))) (q (q (q (w 0x115c23083ad091a 0x6741a585f902a6 0x10f41d784370116 0x9ec0e684290a7a) (w 0x6fc5cb804f04fa 0x98400281430706 0x18c5c882c90ce2 0x1526155897882a7)) (q (w 0x50c1c1899302d5 0x54c4ff8063000a 0x65c2ff88ac96cb 0x1f643f780eb0966) (w 0x22ba5b9c76d0f8e 0x1fa2457c46109a6 0x20625b9c7eb16e6 0x27c5b98b979662))) (q (q (w 0x2e44164867116ca 0xeb40a98709115e 0xebc4c981a682a7 0x50c1c181530196) (w 0xe9c19b4153800a 0x20bc0b580cb115f 0x14cc27283ad0c22 0x7e45c6827e9327)) (q (w 0x18c338899296cb 0x54e1c182c902a6 0x54c4ed829f00d9 0xb241a5806302fe) (w 0x10820a9c2610706 0x2cc43f7429f8b62 0x54e57081529327 0x20944edc6350fdd))))) (q (q (q (q (w 0x1e7438087c696e7 0x276611189d88e03 0x1fba5ccc3670f99 0x2e7631a8b9b874e) (w 0x20940a98b9f9046 0x247c3f741539722 0x18bc13e85390e12 0x50c1c1882514d6)) (q (w 0x2e460318261000a 0x2b52320c6410cbd 0xe0c31780050286 0x10a429b8b6e8cbf) (w 0x50c13e87090fe6 0xe0c0318261000a 0x11142144ad58cbe 0x2d940a983f315aa))) (q (q (w 0x18c13080050286 0x2241534ad58706 0x7c413e870915aa 0xe0c031826104fe) (w 0x1dc4568881a95ab 0x2dbe3ee87a1158e 0x12a423c88811349 0xa7c40d809f0792)) (q (w 0x2dbc27a8867024a 0xd2c1d687dd0132 0x214040808908b2 0x167c1fd82a7102a) (w 0x71c1648ad50b62 0x202c13e8709039a 0x50c5b2882102a6 0x1f245c88827000a)))) (q (q (q (w 0x7c432f87a103ee 0xe0c031826104fe 0x17b42ef82fa8103 0x11640758496810b) (w 0x20453588248133 0x262040c0050286 0x13bc1f94099895e 0x206429b856b088a)) (q (w 0x27fc1d780891662 0x50c5b28b950fde 0x20430f8153000a 0x18c1c1827d0e12) (w 0x2214085412584c2 0x7c602b87ce839b 0x208a13ec9d90f39 0x3bc408429f8c6a))) (q (q (w 0x86c50d88a90e3e 0x1bc2ef856d08e6 0x15fc2c28085105e 0x143428e8511075e) (w 0x1ae432a8859109a 0x201c3ec886f0d66 0xd9c30f8b311032 0x2cc45638818854f)) (q (w 0xa9c2d08b8f0c3e 0x2e6c14f81250b82 0x54c04083ad04fa 0x140a1806316ca) (w 0x2d9440e838304c2 0x140a1826100c6 0x2d9416787010706 0x140a1826100c6)))))) (q (q (q (q (q (w 0xbe2092c9d90706 0x216413ec3010bc6 0x11b450d8b96854f 0x187c31a88230bf2) (w 0xc0631b881885f3 0xfce40280b50ed5 0x11163ce8a011045 0x9fc4ff844105f1)) (q (w 0x1fbc3e381f704f6 0x2045ca82c9000e 0x50c130806302a6 0xe9c2ba8383000a) (w 0x13641fe4005824a 0x1184405406389de 0x49615582d28103 0x50e1bc8ad90749))) (q (q (w 0x54e2c9843d0bb5 0x239a13fc52d0851 0x78c13542f98646 0x63436743798522) (w 0xe960f4823e8707 0x13041e6873f0c11 0x14341a6862e88db 0xe34317447985b6)) (q (w 0x197e0fe89c4892f 0xb6a384c38105d9 0xc54177473f83c6 0x63c4e147c98576) (w 0x276606489b090cf 0x83456ac4650011 0x1a6410f4ad983f6 0x1a660f48b86843f)))) (q (q (q (w 0x2b2a5b2c85505fd 0x37c20f4b6f81d6 0x2e1e1cd889c883f 0x18aa5c8c3850c59) (w 0xdec3154b95870a 0x2e8e1e686f09743 0x2e961fd84d11111 0x2d264058b490f15)) (q (w 0x20925d3c88505ad 0x1a841214ba98ba6 0x15c40346a18bc6 0x2eb62d887fa9757) (w 0x209c40d84d91029 0xf7c2268418975f 0x10661e48b4487bf 0x3ca4e1c18d1385))) (q (q (w 0x19de046813b0cee 0x1fea5a2c8410c59 0x203a5d5c81d1756 0x2ec63fb880100ae) (w 0x1fe435d8869151d 0x2d402b82d70ffe 0x2ece0f485e10bc6 0x1a1432c89a30219)) (q (w 0x178c16b86bb0d72 0x2ece5d988209347 0x23d25dac4d11051 0x2c24242809f0792) (w 0x134c23085df0bc6 0x2c265d3868691eb 0x2e9e2d985b10f25 0x2ede041808904a1))))) (q (q (q (q (w 0x2ee62f084c31709 0x12142438903154d 0x12140148486954f 0x10a41ef80089777) (w 0xfec4a3859f0aea 0x8942da84d71522 0x261e05a898687bf 0xd3c548c3ad0fc1)) (q (w 0x1dec1ac87e0977b 0x10a429683ad177f 0x2ef41a6869d0c5a 0x284c3be4bc18636) (w 0x1e1456880570f02 0x1dcc3bf87770f06 0xd6429285290a5a 0x23241d387e10852))) (q (q (w 0x2f0419b869d0c5a 0x2f0e1a68105059e 0x4141678bc1115d 0xd6413f87749783) (w 0x2f0c5e087e106ae 0x1dd61a6862d0d3a 0x2cac3c583670ef5 0x3541f4848c9657)) (q (w 0x1e9c1a787f29783 0xc6c3d3c3ad0fc2 0x17fc40a4bc38eea 0x17fc3c04bc58fba) (w 0x6740b34bc78eee 0xb3c5e188ae82cf 0x2a6422948af820a 0x284c13d82130b56)))) (q (q (q (w 0x202109c06104ce 0x72c41085f900ae 0x29e4214408183f2 0x15d4040827b03a6) (w 0x13c109808a8103 0x522027c0611426 0x74e0b0816b0a0e 0x20402780031406)) (q (w 0x1ffc3d08105059e 0x13e030819d1426 0x11040b5809302cd 0x18402784270392) (w 0x6741e083ab1236 0x4141678337178a 0x1f841ad83590f16 0x2f0c3ba834d115e))) (q (q (w 0x2061d387e0809f 0x202049c7b706ae 0xcdc027809306b6 0x41416787751786) (w 0x24e13f862c809f 0x59e3e685ff0fd1 0x1fba0e4cbc706ca 0x18b413f878706ca)) (q (w 0x59a0fcc34d0d3a 0x1f720b3cbc506ce 0xd9c3f742139732 0x16cc0b38a9916e2) (w 0x13c198831f03f2 0x7e642882d2809f 0x38c3f08b4f0771 0x1532133c38701ce))))))))) (q (q (q (q (q (q (q (q (w 0xc142fc43c18e36 0x15c42c9859f08fe 0x183427484d307fa 0x12342c486288a9b) (w 0x27a43c647759092 0x182c3ba47b793ce 0x2e1c374454d8a9a 0x15360ec854d0f6e)) (q (w 0x1ba640685ff0fa9 0xb4c04f80ad0a99 0x1cd441d454d85aa 0x177c40c881d0e02) (w 0x204239ac6b9109a 0x134c3bac7d90bfe 0x178c2a647e9960a 0xc244e4454d809e))) (q (q (w 0x22be5c387b490a3 0x2bc414889e78f0e 0x13244f4c03d0d42 0x13c5d6879d0e02) (w 0xb3c45c860d0b42 0x1cd42a64a03904a 0x168450188b9059e 0xb3c19b88250c1a)) (q (w 0x2d822a6c3b5020a 0x17e444a847f14e2 0x182c2b8859f060a 0x15dc27484d307fa) (w 0x1fec5c789e8860b 0x1cd6167879d0e02 0x153425384e9060a 0x4141678337104a)))) (q (q (q (w 0x203a182c3b5009e 0x1fda2a6c7d70bfe 0x1fa24f4c7cf0bfe 0x222a182c305063e) (w 0x50428547e9813e 0x27c57787869117 0x280e2f189bd15e2 0x12dc408846110a1)) (q (w 0xedc2c083c91406 0xf435c86a1109a 0x1c0440c87fb05a6 0x178c2d8881d0f3a) (w 0x18342d0804f0bbe 0x41416783371172 0x2c141828637076a 0x2144272830090a3))) (q (q (w 0x17fc3c74305860a 0x1e463c887970636 0x21463f6831b0a99 0xc6c3ba859b1111) (w 0x280e30683050fde 0x2bbe3ba831b0fdd 0x2bba5a7c8490c51 0xc161828a0309a6)) (q (w 0x2eaa501c4d31609 0x2bbe18285ab0b62 0x18324e1c5e31385 0x130c5d14aef95de) (w 0x22e43cd8ba716c3 0x1e5450a86bb10d2 0x13c2f085e315de 0x167a577c60d060a))))) (q (q (q (q (w 0x2dc60318307860e 0xb425ccc305100d 0x1b7c3328a41031a 0x1aac137801307b2) (w 0x21a452a86f10d72 0x1aec3428a5f0bc2 0xa4405a85e3142a 0x17042bb83ff1752)) (q (w 0x199c33142d1894e 0x8ec02e82870382 0x4c3fd803d1526 0x2ea4148826b04de) (w 0x1a142bb8a5f05a2 0x295435c86ab0cb2 0x17042c981d9016a 0x21a437883c90b1a))) (q (q (w 0x178c0278a150d76 0x15c430585e1094e 0x4e18d82f50fde 0x206202ec4ef1031) (w 0x85c2cf82d180c6 0xf44bb83b70476 0x15c4305805d0ff6 0x26ac35c86590d0a)) (q (w 0x1aec43480b50bc2 0x1fbc2f18a15094e 0xf242c981d90026 0x285435d88690de2) (w 0x13c2f085e31732 0xc6c577860b094e 0x1a82009c79d0ae2 0x2eaa1dbc1e30522)))) (q (q (q (w 0x8e4321466389de 0xe1c2bf87b50fc2 0x18a431685c10736 0x207441287010f0e) (w 0x28ac070800f0bbe 0x14341678197122e 0x1ae442686ab138e 0x297c2f0886914aa)) (q (w 0x285435d8685094e 0x4c40c80b50bc6 0x198c5cc804f15de 0x3e0098aef060a) (w 0xc1400786630601 0xc6c3f78aef0026 0x15c3fc400f8f3a 0xeec3164013902e))) (q (q (w 0xb3c0078337104a 0x2d44e3850d020a 0x2e6425385e3009e 0x1ba211ccaef0bc2) (w 0x1d5a331c4dd09de 0x1dc0cc863f0d2a 0x4340b682f70476 0x1f543fc803d148e)) (q (w 0x147c331872d00c6 0x164c0ec82390a2e 0x21a432c86f10792 0x271c35d86b90d0a) (w 0x15c45cc80b5142a 0x13c30185e10bc6 0x2bbc30584a7060a 0xb3c0078337076a)))))) (q (q (q (q (q (w 0x8643874063820a 0x29fc11f821b05ee 0x200c3fa803d0b4e 0x2a6450886850cb2) (w 0x21bc40086bb0d72 0x1f4440285ff03d2 0x182c2538305009e 0x1de031800f15de)) (q (w 0x6665e28921178d 0x18b411cc3930f0d 0x6645088bb305ef 0xcdc305854f1456) (w 0x18c08282cf001e 0x21a42f089c70a1a 0x178c0278a150d76 0x1dc05a8aef094e))) (q (q (w 0x27a402b88508333 0x18fc54c80128c7f 0xed4577860b0cc6 0x414167800f066e) (w 0x662009c07700c6 0x1aec43480131356 0x178c03b80b5142a 0x2bbc253804f0bc2)) (q (w 0x1e84526862c8027 0x271c3cc850d0a2e 0x1e443ca8a99016a 0x3c19b83b50026) (w 0x178c57784a70c16 0x13c08282cf0bc2 0x28443ba400f860a 0x13e458240138b7a)))) (q (q (q (w 0x17e4558842880c7 0x11a441280778ba2 0x15c42c9858d1652 0xa3414a8b248333) (w 0x38c1c383b90fc2 0x1f3c3be87ab01ce 0x99c3c242958bc6 0x2d8401c87d70f66)) (q (w 0x17843168a45052a 0x1aec43486b30d8e 0x178c50a88370da6 0x20845b087fe84cf) (w 0x65c48b819904ce 0x38452a8685130e 0x4c03186f10792 0x2d425f89c70a1a))) (q (q (w 0x178435d88691456 0x13c2f18b99142a 0xc14007831f0a9e 0x119c4454199820a) (w 0x17442c984291652 0x18a45b087ed0ae2 0x6643f9877b0fca 0x4c03186f10792)) (q (w 0x2d425f89c70a1a 0x178435d88691456 0xcc42f18b99142a 0x3c18f854f009e) (w 0x3c2d98105060a 0x16f4331860c8027 0x2ae4122859280c7 0x27a45b0854d0ae2))))) (q (q (q (q (w 0x1da0ccc5e107fa 0x15c42c98b2908d2 0x1fe43148b61102e 0x6642478a99175e) (w 0x271c378850d0792 0x180c2f0860d094e 0x285435d8869016a 0x18c2f1804f1732)) (q (w 0x16cc007831f0026 0x2a6440c4013801e 0x129c37883c90332 0x4c54780630c1a) (w 0x13c50a86bb10d2 0x2e642f080b50bc6 0x3c2d9800f063e 0x15c40ff8592801f))) (q (q (w 0x129c39a8b308027 0x183c2d988990b62 0x1e72027c00f0c22 0x2ef402780639756) (w 0x183c2d988990b62 0x22740e44199801e 0x134c027834d02ce 0x6640078611076a)) (q (w 0x16cc44c85b100c6 0x24a027c00f0c1e 0x59e1cd80938d3a 0x66640185390efd) (w 0x16c440c8ac31755 0x3c307804f1132 0x3c30785b30f3a 0x7262948428809f)))) (q (q (q (w 0x1fbc133c3a90ee9 0x3c308804f09a6 0x16cc44c85b100c6 0x219a007c00f0c1e) (w 0x2b0c40c404f8bc6 0x208402b880a80c7 0xc161d487d4852b 0x153640e8b610ff5)) (q (w 0x1fea31fc00f1045 0x18e431f46638b52 0x247c3f546658fde 0x1e22332c63f0cca) (w 0x56406d469595ae 0x2eec31685650122 0x133c298889b093e 0x17ec40840db88c2))) (q (q (w 0x56406d880682b3 0x19944128105059e 0x1a8631f86350c7e 0x1f64543830f0e55) (w 0x106a187c4d707fe 0x1b44d18451005e 0xec4329830d0792 0x207438083fb0e56)) (q (w 0x2d42fe87d91402 0xb3c19e863f0d42 0x199426b8105001e 0x17f42fd8159061e) (w 0x18a2186c6650c7e 0x191c1db850d0ba6 0xf41d687e1069e 0x1f6433188250ff6))))))) (q (q (q (q (q (q (w 0x2eac2bb80b50bfa 0x18fc350846f061a 0x181c3f7863f0c6a 0x722186c79d0c7e) (w 0x14f45e041c98d3a 0xcf641a8580861f 0xfb406a8b490915 0x17e416382c50012)) (q (w 0x1f7440a857108c2 0x17f42fd814b1246 0x11842948bb4876f 0x16b449a88111472) (w 0x18a229ec5fb0ae2 0x1a8629d86078ba2 0xf43f08359009d 0x1fec3ec87870586))) (q (q (w 0x204423085710bf2 0x132c29e85fd0bf6 0x18fc2fe830d060a 0x18fc18683b7104a) (w 0xb0e5d28158809f 0x178c3fd87011611 0xb0c3c380ad059e 0x18fc40c830d1246)) (q (w 0x18fc319804f104a 0x17f4539404f9032 0x13e31f804f061a 0x29c2161c3930125) (w 0xe4c315862d0a5a 0xc344128577076f 0x2e1446e857e8a7b 0x1aec35c8869109a)))) (q (q (q (w 0x181440e870105ae 0x17842ef85e30726 0x131405a830d059e 0x209429e863f009e) (w 0x14f640c863f0c66 0xb5c0ec8ba914f9 0x271c381836f0d7a 0x178c3c385191456)) (q (w 0x13c26280b50bc2 0x18162bb853d0c7e 0x1fec51588830dfd 0x13c30285e10f0e) (w 0x17f418683050a7a 0x28fc16b43058c7e 0x17842f187010f0e 0x14f402780b5059e))) (q (q (w 0x271a182c819060a 0x18cc3c1851f06e6 0x2d4262853d060a 0x17842f1863f009e) (w 0xc161c98926809f 0x181a29ec3a913c5 0x2740a246058a6a 0x119c53c850b0c0f)) (q (w 0xe9c2b884290a4a 0xc14302853d0756 0xc1631f85fd1676 0xf7600785ff07b9) (w 0x135c36fc3fb01f9 0xea402b87fd0dd3 0xf7440980db1012 0x4141678827103e))))) (q (q (q (q (w 0x15a2387c305001e 0x1b43e7845109ae 0x1f5c3e8805710e6 0x14f406d83a90756) (w 0x2cec2fe8105059e 0xc34182870f0bfa 0x2a945ab4305809e 0x204c26788730aca)) (q (w 0xf76007880907ba 0x113c21484670a15 0x1b7c3fe453d8ace 0x14344e38bb9094e) (w 0x21a41a2812f0a7a 0x204c35986bb0d8e 0x21cc2ff835b0502 0xe9c48d87db0fc2))) (q (q (w 0x17842ee85e30752 0x3c1ee80b5020a 0x13e186804f060a 0xc34182c3a90fb1) (w 0xc32027c04f0bfa 0x3c027879f14f6 0xc3623485f8809f 0x1fea1eec52d0c59)) (q (w 0x17e2234c81d0b46 0x92c550453d9542 0xea4332424b844a 0x199631f85fd0fb2) (w 0x1f8a33bc1710ced 0xd3c3bc46df869e 0xeb44938bbf06ca 0x1fca387c34d0cca)))) (q (q (q (w 0xd9c3ef46df8dbe 0xeb416786df0d62 0x249c3c446b18e1e 0x3c1a687f106ca) (w 0xd9449387768dbf 0x199436f85fd0f9a 0x209a36fc6b1069a 0x84c2fe87f106ce)) (q (w 0x84e00786b10dbe 0x57c29884e316d1 0x176421b85668d63 0x17e236fc39b105e) (w 0x93423183030b2e 0x9e401784290492 0x21144e185d704ee 0x12dc55c86df0f12))) (q (q (w 0x18b435887fd07fa 0x89416785311076 0x3c4098665009e 0x211413c824c8a63) (w 0x11442b381af13fe 0x57c11285b50092 0x207a358c62d0c52 0x1ff41fe8b611572)) (q (w 0x21a4358800f0bc2 0x285432386bb0a1a 0x14c440480b5095e 0x84c16785e31026) (w 0x1fc4332804f044a 0x4c42904531801e 0xd1452a84ff04ba 0x191c36388690686)))))) (q (q (q (q (q (w 0x1bc26186b30d76 0x1c4405a8a150fc2 0x20241d6815f0ffa 0x123c06d83df0c02) (w 0x17842ee85e30a62 0x13c0078105059e 0x187c17a82130a9e 0x36c408400f8cca)) (q (w 0x17ec3328105059e 0xfec503859e81b7 0x972098c4d70b6a 0x5c404680f30cf2) (w 0xee403a8343068a 0x270c28987e10216 0x17741cd8787031a 0x1acc36386470bf6))) (q (q (w 0x295434288370da6 0x285435d88690bc2 0x3ce05a84c50bc6 0x8145948aa10619) (w 0xf7e2d785710b26 0x18b407988450dbe 0xeb417a82cf0c52 0x191c286804f0cca)) (q (w 0x21a437883c9016a 0x13142f18a150d76 0xf7c3f640f38bc2 0xf2407987e516c2) (w 0x285435d88690de2 0x5640988807098a 0x17842f1800f01b6 0x13c11282130cca)))) (q (q (q (w 0x13e31a8824801f 0x3e3f7863f001e 0x3c31f85fd0fb1 0x3e31f85fd060a) (w 0xd341b280930eb1 0x177c2d3869081b7 0x27fc013824881e7 0x4c60218b350252)) (q (w 0x3c30783210ed9 0xf7e007876c8427 0x1e12023c04700d9 0x203c4028b6302ce) (w 0x1fea298c1e90f6e 0x2134403881d01e6 0x14c42eec2d30d72 0x178c49e45318bc6))) (q (q (w 0x59c3db46018bbe 0x178c5b187730c02 0x1e4c3ca83cd0f36 0x14c629887970f36) (w 0x1fe40f483cd0c01 0x14c43cc88171006 0x16841ef8865177a 0x2e5c10985b10b56)) (q (w 0x18dc3b842138fde 0xf7c190897a8a63 0xff418342138426 0x292c2d585711132) (w 0x191e2d88ac68c7f 0x3cc2bf89dd0ec9 0x213432387630b4e 0x178c06d82d30d72))))) (q (q (q (q (w 0x1dac39e800f0bbe 0x25cc007875b0c7e 0x1c042f185dc81b7 0x184c432879d059e) (w 0xf7c3d383211132 0x1d8206dc21301b6 0x84c00780db12e6 0x177646683b881b7)) (q (w 0x36c1ef83211339 0x36e4118af50426 0x11d2098c1311541 0x1804434834d125a) (w 0x1dac07983cd0e4e 0x183c44c85a10e7a 0x14c4007875b0bc2 0x13743b487650ec6))) (q (q (w 0x184425384d909a6 0x1d7c19b85ff0ece 0x3ce00782cf0ec2 0x1dd42d884e10c19) (w 0x1dca109c0db01e6 0x14b4535453184fe 0x18ac31687870f6a 0xd941b18b310bbf)) (q (w 0x113c44745e1869a 0x6ac2b483af16ea 0x2cac27085e11036 0xd8c1a787e10bbe) (w 0x3cc3ba834d06ca 0x2daa1a7c0db06ce 0x10a22f0c60d08ce 0x211c47a45e38d3a)))) (q (q (q (w 0x207430083cd100e 0x16842f08bad0e02 0x1384167860d12ce 0x178659880f30eea) (w 0x218c24481171391 0xf241e6880708c2 0x1c0440e88190c02 0x138416787fb171e)) (q (w 0x3cc3ba89670bc2 0x84c06d834f0f3a 0x16cc50840db8fde 0x183c19a876c81e7) (w 0x3e06d85b3001e 0x36e0d1884116e9 0x99a007c00f1045 0x3c1ef833312f6))) (q (q (w 0x6cc0d0806c801f 0xfb41058594822f 0x3e00788228347 0x3a105c3ed1285) (w 0x84e3f788190c72 0xf7c06d8159001d 0x13c00740db8426 0x1dda06dc7ef01b6)) (q (w 0x18b43d28ad706de 0x36a109c34d1192 0x3c2fe87d90752 0x36e1818a78801f) (w 0x99e06380d90011 0x221a7c36505b5 0x178605f83df819a 0x23a442189f912fd)))))))) (q (q (q (q (q (q (q (w 0x2ec4f84601879a 0x5fc0b046138a32 0xd8c1bc41d383a6 0x20c4421899e86f3) (w 0x1996424877e8c7f 0xf5a33cc1e9127d 0x1fc477442d885a 0x75a094c129024e)) (q (w 0x17940fc425584aa 0x33c00441f98bd2 0x12c425488088bcb 0x1a460f682da8bd3) (w 0x1222358c3210c21 0x22378cb470056 0x2152387c20d03f6 0x1c4617d82fd01da))) (q (q (w 0x8a2393c2bd0bf1 0x1c220e3c59f038e 0x941f84709857a 0xfc605d884a804b) (w 0x1cd62d685711219 0x2cfa39ec3fd0e59 0xb2c42e4757857a 0x1da619686108ec3)) (q (w 0x51a3b9c0cd149d 0xb242fc414782fe 0x51c1a542c98aea 0x179606085e4828f) (w 0x239c2f08b0305e5 0x1de65548aec8bc3 0x2baa3bdc5af0b25 0x2fc177477d88c6)))) (q (q (q (w 0x1b841fb47858582 0x1e4601d88548f13 0x4923c4c7890db9 0x33c461479391e6) (w 0x253456c84888f4f 0x83417947ab87c2 0x32459c47b7819a 0x132c4f587648f9b)) (q (w 0x1f7e41889a08faf 0x148652a84ff0a41 0x1f9622d845d0275 0xa440f189090771) (w 0x1fd601881108fd7 0x26a2006c00d0cc1 0x22d411d466194ba 0x424083885504fa))) (q (q (w 0x432083c0b3014a 0x1fd2084c6dd1462 0x28bc33f423b8166 0x1bb60fd86ec8feb) (w 0x200e22c84ad08ed 0x4b23e6c1fd0f99 0x1844774809808a 0x4fc448816902ca)) (q (w 0x298c4df82070012 0x1e1c09fc37f000a 0x205e10389be82d3 0x1cf2410c5391251) (w 0xd345a2483b959e 0x214613485d8908f 0x285242ec4ab1301 0x2b144c048678556))))) (q (q (q (q (w 0x21ce261818d015e 0x12ac42588811301 0x4fe09f87b49103 0x1f32330c5e70cc1) (w 0x37c36e47cd8652 0x634057810a9117 0x224654f82fc911f 0x92244dc5eb08f5)) (q (w 0x10fc01248b5808a 0x10fe15f8670804b 0x197a338c32513b1 0xe3417c465f8712) (w 0x23362bb8ba885f3 0x23c23ebc54f0fad 0x3c37148dd801e 0x23c60d98af88dc7))) (q (q (w 0x2502009c5af0025 0xca410048f389a2 0x23d62758ae88403 0x2b2a3bdc5710ef5) (w 0x3c38c4909801e 0x24860078b5a8e33 0x2dba1c1c3530705 0x137c20e493d8bfe)) (q (w 0x137e2208530883b 0x2572298c3290bc1 0x3c38f45e1801e 0x22b600788ac8e3f) (w 0x3249fc20516a1 0x3a40c4400d80e2 0x1fae1b187ea8313 0x1b7a2f8c5ff0be1)))) (q (q (q (w 0x17fc38846df8a72 0x10d421b862e8e23 0x10762da841c9283 0x622254c4a90c25) (w 0x168c23641898966 0x180625d860088db 0x212a309c45b0cd5 0x223a335c0bb06ca)) (q (w 0xc4c18848ab9156 0x5c40468b768623 0x33410682ee9287 0xd601a879092bb) (w 0x2a72015c02b0011 0xf842dd88f90f4e 0x132425b880c8f23 0x2eec06280088f4f))) (q (q (w 0x25de5dd8b3c92e7 0x1c7a4b9c973090d 0x12cc3fb497b815a 0x1e9e3d387f90f4e) (w 0x112e32b86f70895 0x195e2e785c70de9 0xb2e2fc82cb0011 0x5f237ac0ad1335)) (q (w 0x1bde148869f8d3e 0x19e23fcc2b312f1 0x26060f485a71486 0x34a1a8c3510ded) (w 0x1c22069c32b0732 0xb2a458c3811162 0xf41a842cb8592 0x17cc2ba897686a3)))))) (q (q (q (q (q (w 0x7de0fb87b4933f 0xf6c21449a18012 0xcea4d1c48507b7 0x17b419e49ab83fa) (w 0x81c46a89a0867b 0xd3e05d834e9343 0x242c46a83df05e5 0xf7e19481fd072e)) (q (w 0x184a4e1ca830b01 0x2062288c6170a22 0xc5c4ce416982d2 0x3f626c80fc8c27) (w 0x185e35989570d99 0x7324e4cbb10f2d 0x14640a749d981d6 0x277625f8818829f))) (q (q (w 0x1e2e3c585371035 0x13e2464c3971191 0xc7c30786110b7a 0xbc44d582ec863f) (w 0x27a658b85e09357 0x184430685b3066d 0x244a4f5c105094e 0x291a4f8c9030ba2)) (q (w 0x175c3144a0783c6 0x20d458c4a2f8a6a 0x208a41ac5a30c12 0x2bf452b4a31809e) (w 0x16fc0e1854b0e2e 0x75a0b9c50102e6 0x166c07e41c384ca 0x28cc3ce40fd9532)))) (q (q (q (w 0xd0c0b983448a03 0x17c436086751086 0x3ac15982fd0ce6 0x28c20b9c4af08b2) (w 0x2bd43ce45018a02 0x5ce30c81728be3 0x3f2339ca4b1075 0xc044088a31020a)) (q (w 0x5ce2ff81728e2f 0x2a5c0c38193020d 0xa441e686f703ce 0x116401e813f103a) (w 0x20ec3fd80eb095e 0x5cc3f0822b08de 0x28c43ec86470a9e 0x1e1c18087170a02))) (q (q (w 0x9043948584820f 0xa442a383cd03ce 0x1fec3da881d007a 0x168444c83170d5a) (w 0x22ec42f84a709de 0x41c3c38301062e 0x41e4128a310a02 0x1f1c09fc93d1021)) (q (w 0x16f419b41738fb2 0x64e277860d0c22 0x9064ce8b07066d 0x14061da810502e6) (w 0x1ab6083829f0602 0xc1a37bc1af02bd 0xc1e44c85ab0ae2 0x16ac2b88b711171))))) (q (q (q (q (w 0x11bc3ce8bab1132 0xa7c3238af50f8e 0x209418086ad020e 0x2c64483847c820f) (w 0x18aa356c5a3079a 0xe642f147179472 0x1ca608389250a5a 0x1e1a483c17b0765)) (q (w 0x10dc22a47298e52 0x1f1a51fc567107e 0x3cc32647298e52 0x29a451f464d89ba) (w 0xaac15687ca947f 0x28fe4838a3e9483 0x28fc09fc13f0fb1 0x290e29c88210c52))) (q (q (w 0x290c522c91f1045 0x1ca408383b50f0e 0x29543468346948f 0x269c592866d0382) (w 0xee40198075051a 0x23740cb891701c2 0x1ed448480e701c6 0x27ac3fd87d91032)) (q (w 0x2d416781050c9a 0x18b41cd83b51486 0x1aec43486850d8e 0x1acc42c88370da6) (w 0x290452387e114a2 0x4fc39481071252 0x244c40e40338e52 0x11f44bf83c914e2)))) (q (q (q (w 0x1aec3ce88690b66 0x20643fd88671316 0x27ac31f867f0fb2 0x2d416781050c9a) (w 0x14b428683b51486 0x1ca40838033027e 0x1f82019c787148e 0xc0c12540e394a2)) (q (w 0x198c53c80890f3a 0x15c453485670b42 0x57c41784c50c12 0x14e43148a391046) (w 0x14e431489270dbe 0x186c30e86608497 0x16fc27f8a528607 0xc0c3458343068a))) (q (q (w 0x200c22c834794aa 0x208c40882ad098a 0x3c30f824b0fc2 0x1b1c410854f016a) (w 0x14e437b8a1a8497 0x12bc1a38a2c8b67 0xab42d9881108b2 0x21a439c824b0fc2)) (q (w 0x1acc35d88310d8e 0x2d4007861f01c6 0x20842a780330e52 0x14844e340e3820e) (w 0x19b434687130fca 0xc0c1a1834504ae 0x38c3c3424b855a 0x1532181ca4501c7))))))) (q (q (q (q (q (q (w 0xd1457b80f30bce 0x3843f586770f3a 0x1ed440c8197130e 0xab424782f5016a) (w 0x21a434286b30d8e 0xe6c3f08a510d76 0xd1e4ee862d1252 0xd1433b89871031)) (q (w 0x14344e389a908b6 0x2d424789dd068e 0x1acc36382ad05ea 0x294435d88690d0a) (w 0x1fac0c3824a868f 0x2d43d8879914be 0x21a434286b30d8e 0x1e5a125ca510d76))) (q (q (w 0x1e32290c7af0fd6 0x2954592828d051e 0x148422c80e501d2 0x245c07083b900ea) (w 0x2d41258197130e 0x1b4c34286c7055a 0x21a459b86b3106e 0xc7c0b38a510d76)) (q (w 0x41418187e1068e 0x38c394861f08de 0x1e1c0838033075a 0x142c1a4862c8067) (w 0x1782070c52508ce 0x11a43da87c703da 0x18145178381103a 0xaac3e340e38d3a)))) (q (q (q (w 0x10a434e80e30702 0x3863ec86e901c2 0x3844208a3f0c51 0x13141da81051462) (w 0x215c1dc40e19046 0x24b440140e38c12 0x19fc3f088430702 0x3ac455888f0566)) (q (w 0x1f6409f88110f8e 0x131407089e3009e 0x38601980af1046 0x41e421838115b5) (w 0x194c11283131359 0x11a41a883cd0f3a 0x135c4ff807f0ff6 0x158c2b388450f6a))) (q (q (w 0x14d4517844f103a 0x57c262869d0c0a 0x29e209fc3ad0fc2 0x51416380fb0b3a) (w 0x10a429284670a16 0x52c1d883ad027e 0x3ee01980af031a 0x1e74222829101c5)) (q (w 0x211415d831081c7 0x27fc03f8250827f 0x159c2da815f0612 0x4fc06f88730ff6) (w 0x1ed421b80e3044a 0x14d4517881d0c52 0x6340a5869d0c0a 0x20442fd84c50066))))) (q (q (q (q (w 0x3844118a3101f6 0x275c12e826a81c7 0x182407483d9046e 0x223c0888a930476) (w 0x1a0439d88df14aa 0x1b4436986a91086 0x4fc3ce82910772 0xaec2fc846b01fe)) (q (w 0x176442285770ae2 0x6340a581050f6a 0x11642628033015e 0x1f841d888110bf6) (w 0x17040af806f075a 0x1112074c42909f6 0x1ce430485a1162a 0xab44de8831005e))) (q (q (w 0x9e413b87c714a2 0x18a4074839711fe 0x1314057818d0c5a 0x20442fd80330c6a) (w 0x38c1d687e101f6 0x2b2407088231462 0x1822070ca3101c6 0x38452240e38b42)) (q (w 0x2044075887281c3 0x26743ec881d0ff6 0x216c19585b90b7a 0x2a4c1e687f481d3) (w 0x19cc40e86470ff6 0x3a43ce846f0a3e 0x209401980af01c2 0x3a428080e081d3)))) (q (q (q (w 0xacc07588aa81d3 0x1efc43987c481f7 0x1f8207fc0eb127a 0x223c07d867f020e) (w 0x3ee05780eb0bfe 0x3f4083c8110fb2 0x3a40708033020a 0x19f410b82a681d3)) (q (w 0x3ac07f888f1572 0x3fc3ec413f8fb2 0xff4408813f1076 0x41407481930482) (w 0x384019846f076a 0x2a4c441885c81d3 0x2bc3fd881d0f3a 0x28cc2d5881101ff))) (q (q (w 0x22ec42f861309de 0x4fe07480e10066 0x20420b3c0af1665 0x2eac3e3419389b2) (w 0x11bc3ce81931172 0x3a43238af5027e 0xc1c07f413f81c2 0x191c09f848f07fa)) (q (w 0x38401980e915ea 0x130c32387fa81d3 0x206a074c0e101d2 0x2cdc3ea880d01f6) (w 0x3fe074881881f7 0x28f209fca3301c1 0x15c42d583b9121a 0x28ec340881d0da6)))))) (q (q (q (q (q (w 0x2bc0c6879d0d0e 0x4fc5098b970ff6 0x3a4070803301fe 0x193c1e0855a81ff) (w 0x237423e82850806 0x21a401c845b0772 0x39c36886c10e3a 0x18fc35d89bd138e)) (q (w 0x1fec43382ab1212 0x2bc0c687c70fb2 0x27ac32688190a32 0xed4082848f01fe) (w 0x39e07480e10066 0xc0407d81071661 0x3a40738b370066 0x1a1a073c0e702e6))) (q (q (w 0x196c0a7413f8cfe 0x1fea0a7c9430d76 0x1f1c31f879d027e 0x4fe28c84bf015e) (w 0xa3c4ac814f111d 0x1e74380867f052e 0x6341dc87c70c7e 0x53e28c84bf015e)) (q (w 0x210c515845713bd 0x6340a786d10daa 0x288c25f848f015e 0x3fc40c813f09ba) (w 0x3a4070803315ea 0x217a07fc0e705ea 0x11bc08288bb0946 0x3a407f80e701c2)))) (q (q (q (w 0xab45b1881081c3 0xeb43f088190f8e 0x3a407380ff01c2 0x23a435640338066) (w 0x168c30487391086 0x154456f8a2c81c3 0x5a2073c0eb146a 0x43a074c03306da)) (q (w 0x2cc407440ff8cfe 0x1f84019836b0f6a 0x3a6412803306aa 0xcc07483670f8d) (w 0x3ac45640e9904a 0x127c20884a4827f 0xcc1a68092829f 0x1f1a0b9c0e902d3))) (q (q (w 0x1e1a0c9c8231466 0xcc0c9836502d2 0x2df4045416981d2 0x9cc1388453137e) (w 0x7541d7826304ea 0x150c2838a790696 0x18b434e80fd0376 0x3f61d682bd0c56)) (q (w 0x6ee019884701d1 0x141430685970e4d 0x3f40dd854309f2 0x5a423783b5020a) (w 0x208c0b9862d0d3a 0x3f6019834d01d2 0x39a07dc0fb0f05 0x5cc3bb8781178e))))) (q (q (q (w 0x26fc04f80fb020e 0xd2c0ea826304e6 0x2cdc28285070e4e 0x3f45098b450a86) (w 0x187c23782bd075a 0x208c315862d0d3a 0x5cc0748033069a 0xd4c3c340e78f8e)) (q (w 0x3a60b980330fc2 0x3a407383650f0d 0x25e2019c03302e6 0x3a630480e790c2) (w 0x145428784731385 0x3f6296892481f7 0xce0dd891f0065 0x201a083c9d91095))) (w 0x139458241698066 0x1e740b9c81902d2 0x1bb9046 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224852409729028),(2,102815948365981),(6,2804112281281264459785),(7,974901),(9,125907236135081),(12,128450877253388956818538501),(15,4706086072897311371056559204647076),(18,125357748953229),(21,108312969625746),(25,5704785945),(26,22064925534484117701410825),(32,70124818809616195195641989),(35,110511523045513),(38,574464631308560197744541761668),(39,16912425025),(42,17946403570428333224464582416668008473),(43,3726625148993387438105),(45,129757741686985),(46,136903761928288),(49,136903493353568),(52,222654191878160),(59,76473302878764807875084435),(64,1581114),(66,170430946533414),(71,124824616366432827151122451),(73,16980082845),(76,103367511400512091415044121),(97,66497856869815823421825164),(105,1139547607070482589),(109,1017933926738895031),(112,626434234238332274973526794260),(113,1693481561117081688),(115,1697904891965882393),(116,299617156656059790017484439577),(121,136903627710633),(125,59152755433120743936193198454640623620),(126,139102919237789),(127,15348087403687419494408),(131,217903743264660562530653118484),(132,2393542236975084175330592359088136),(139,12953329817),(142,109961968525449),(146,1387141674270367780),(148,972878684850667668),(152,534845714311301119929327231126),(159,26599578012717786016718868),(161,869297544769118365),(163,65893393987040003075834002),(167,968389382096068758),(169,76171071437373599133302948),(172,14362288247),(174,8154023897059201384501),(175,1499280),(179,12544348967910376710169),(180,14227611673),(183,51675685662887813990250139063127580692),(185,1121489222390784025),(190,89464237222574612355031048),(196,35666890738840109945397256),(201,11342381108),(202,84628386437713650757320721),(204,9335047913369357680668),(206,12953329821),(209,8707894651364685750405),(211,66497856833785376866992273),(221,540484736204996633),(222,8560262145931734204566),(225,68311171798757271137452195),(226,124825206662251983023669283),(227,8560307172580884021413),(228,139103053717692),(230,11400484171913575448596),(231,12483649703),(233,56826376431345253139759244),(237,89464347821972611783745544),(238,13134568226422339739683),(242,126033652970105136648265733),(248,495231025565569714135125794841),(251,99516876611628),(252,37178453918299658996064292),(256,815249400431583365),(261,8449581680390569140357),(265,9335083925671353172021),(271,1992455546986249306128),(278,421996660355358394052522362193109764456468),(284,139101174472732),(298,8338730053320861573163),(307,117110136389781),(318,170427993604118),(319,139103053643933),(320,1387177408666705940),(330,623990696393527666154492207129),(333,2361403943108284235792),(335,16644022337),(353,16980123805),(356,14094393507),(357,124258908332164),(360,136903761911904),(379,139102986444828),(380,1139516820744904867),(386,1581110),(390,124259243802771),(391,972894631258988677),(414,13909313461468149473316),(423,11363577191111095255069),(424,250085953230197249214081400857),(444,90673421260580225223573545),(449,26296534919090384597655577),(465,1237136),(466,89464348029142592689324040),(471,1532048),(475,139101174210660),(491,25390246441303525124358148),(493,119861063262405),(494,139102919295133),(495,1139510223138267289),(503,76473118411316372855619747),(504,11363577188362450542621),(505,8412670144302153113621),(523,119311374540937),(524,1044961022798831685),(526,968384433957970073),(527,55616823422429918816935959),(530,222658218901580),(534,32946327961800136819097604),(543,959366238043398301),(546,136354744041577),(548,812120101421584147896101642248),(549,3542139695506580029456),(564,125357748330601),(566,36574359961388218787110948),(572,93096623225728386392686612),(587,1139540462862344373),(592,972895731106521238),(596,12544222867120810532893),(623,9335119975916029411356),(638,12544213862120780636180),(641,1022641234502095135462077472788),(648,15827869416879370706970),(664,103366241099929),(670,124258908299396),(674,1135030266232471708),(675,125352715067437),(676,1396163716932083737),(681,693275741956238865851345977364),(686,1499200),(688,106114751733918),(712,1062975419295572137),(731,136904567357641),(745,139104126533676),(750,1391648023012311072),(751,139100837740572),(752,36573843362459620236214308),(753,16980328636),(754,117108861247637),(756,1117009262330716247),(760,16711606312),(768,1032473428561996332260836057124),(771,837767947586076827),(778,1121522214787023001),(779,11400511223751936237593),(799,126033911292098154500366356),(800,145687572529156),(801,3345258796717459880927393157022775789674954756),(802,216056316706820),(804,27202085455049552476389380),(805,220459195646028),(807,224853215133712),(808,217706389553168),(810,765084727195193116863389728804),(811,1837537374759501869),(812,3481897),(813,3514653),(814,3547417),(815,869294245496037524),(817,109959283810345),(818,1139532212229275676),(819,1787958741967364130),(820,215507366297616),(821,11363577191111229612061),(822,220455168622608),(823,3514697),(824,869294244891959449),(826,3416379),(828,11363649248705535975465),(833,2048741269480400219812491260272662),(834,3514649),(836,3219739),(837,15237560108916392214578),(839,216061149134924),(840,11363649245956354187284),(842,1139547059998621724),(843,3547437),(844,6247281772059056059876542721105940),(845,17946687563785328159506962974660304904),(846,16980222140),(847,2048704128861812772562900764327944),(848,139103590588621),(849,3547433),(850,3219755),(853,3481901),(856,136903694672025),(858,13872496543862459400265),(859,124258908168355),(862,3547445),(863,1391660117573165081),(866,3547447),(867,3383611),(868,324298208920715280),(869,3547451),(870,12617996332616766644249),(871,215421214094099937019488895001),(875,3547457),(876,12550824068),(877,36573843421020160629440532),(878,103367511405016791560798230),(881,170427993726998),(885,118761685950665),(886,1062977070777671843),(887,62870636635070971071570060),(888,68916741670855888258506900),(889,990909029164671124),(890,217895582757038166813796671496),(893,36573732681995178113146921),(894,3449173),(895,84628386424220445135052825),(896,125356406538277),(898,7121289985950198505625),(900,1139513522411446420),(902,1067470223769706644),(903,125906229436562),(904,767549120522879439253427847172),(906,963880281621602393),(907,139103590629564),(908,25691703047370651400871958),(911,270246217768943636),(912,1031448573240443021),(913,20771662145633012960815346511126167597),(914,309517654655852345188011106340),(917,118761685852310),(918,75264081834669510554468520),(919,13872496543861586862121),(920,70126147164364328548991108),(921,9187509989583680209028),(922,1139536613296480429),(926,75264081843683307013193896),(927,11363464594522804396052),(930,402911603513980299844104984482434380791812),(931,136901613322292),(932,3416445),(933,136903694753973),(935,106114751766686),(936,102762089264516543759417349),(939,842274297536028825),(944,124259512311955),(948,136903694655641),(953,6936804533563640979589),(954,14362787959),(956,564567156804174040833103331528),(957,125907236102308),(958,1139531116745236628),(962,828761848245592211),(964,970648358311143152312474206230),(965,9298154421375527026716),(968,69218973125754595669475481),(969,257522057164172482776452735012),(979,1008923977697665049),(980,15237393441090730926099),(981,8449581680389965389972),(987,8449455563656138006661),(989,1878034033519509540),(996,824258248618221716),(998,815246651652546713),(1003,954846692007223385),(1007,126033911292098154030465044),(1012,1950140556294660146),(1020,1396163717200535577),(1025,12544330956260780974100),(1028,65288783422205408773832849),(1035,842272647731642501),(1044,8449599696438547857609),(1045,963853891261964377),(1046,11544125605),(1048,3416373),(1049,3088693),(1050,6896318882398371636432019523182612),(1051,3449141),(1052,139104060186805),(1054,3911115109376611991556),(1055,105565600006289),(1057,3416405),(1060,16980353237),(1061,1387141674270367764),(1062,3481957),(1063,2924853),(1064,130307430383661),(1065,218255339962372),(1066,16624242828372074685399044),(1068,3383607),(1070,12544240881519320178708),(1071,136904768413877),(1073,136903493353625),(1074,136903493345433),(1075,11363577188362450542617),(1076,3514709),(1077,309521886043754398990899519508),(1078,9187455939787927240776),(1079,11363649245956488470569),(1080,299617156656059775173943246868),(1082,11363757354887399489581),(1083,11363464594523139973161),(1084,21762362033678585266511876),(1085,1387141124380270633),(1086,7896107249999589056584),(1087,990910679572750483),(1088,250090185208498722006635028500),(1090,2531609),(1091,2048741264040418498981349084528648),(1092,118761685950662),(1093,103368729025234195102474310),(1094,16624242828369326241873924),(1096,14500537022695069630468),(1097,16980082797),(1098,124259512524978),(1099,959370087072440467),(1100,16711983288),(1101,12544231877068844466196),(1102,139102516641949),(1103,16980287676),(1104,125908175700131),(1105,8560320693827207323812),(1106,7896035226495780937880),(1107,138554371711148),(1108,3911115109377417396240),(1111,139102516387884),(1112,9335029899526711738549),(1113,136903627808952),(1114,55617081717386495296479377),(1115,10957897434779428896790),(1116,16711983320),(1117,136903694672053),(1118,8449514108801221181593),(1119,977391630326628438),(1120,139102986444981),(1121,69219378967641615043338372),(1122,36573843380488864300179485),(1123,13909241395078958186516),(1124,139103590326445),(1125,64382716314343088936083592),(1126,130307496837164),(1127,97318120980524),(1128,7121258459103539544200),(1129,869298094323474579),(1130,846777897163366547),(1131,102763159216205215224274964),(1132,1044959372793946278),(1133,114852565098906732856778781),(1134,170427993727014),(1135,12544177830023884120084),(1136,139103590424749),(1137,990912329042010260),(1138,1031427681110368419),(1139,846777897163497635),(1140,3416421),(1141,118211594469399),(1142,828762948092846230),(1143,1319056),(1144,7121204404911619604625),(1145,968391031363395737),(1146,959382182840967301),(1147,1387138925356941332),(1148,8560320698775009566884),(1149,8560158544446727987336),(1150,3088681),(1151,125908846747772),(1152,9334881263146218397865),(1153,16980222149),(1154,16980475997),(1155,105565600006305),(1157,1139511872942612643),(1159,6936791021115491508372),(1160,1139510223138218132),(1161,129757943210180),(1162,12580949703387970306068),(1164,8560118009301034098824),(1165,1581200),(1166,837764093053476917),(1168,2398342472200383283220),(1169,139102516682909),(1170,139102986346653),(1172,139102986395805),(1173,139102516633757),(1175,1265544484197007380),(1176,65289410679062857581273236),(1177,8449437547608159887508),(1178,8707908163813708046537),(1179,136902688120985),(1180,2535603290470436162648534027829268),(1181,1607818055877279780),(1182,3210116307782828728345),(1183,1044961018973954181),(1184,139102248345788),(1186,990912329042010308),(1187,120411020517574),(1188,8560320698775009304709),(1189,124259244089522),(1190,125908377215140),(1191,1139531116543770772),(1192,869297544769216676),(1193,16980271292),(1194,11363757329598632009764),(1195,3383639),(1197,9335174021313602289812),(1198,8449437547608159756421),(1199,881488572200419183259267137589),(1200,13872496536165609447479),(1201,125908511432870),(1202,7932928714643804045465),(1203,136904567349401),(1204,7708197100478522779962659396091940),(1205,8560320698774203957381),(1206,119859250946199),(1207,11437512782895236112425),(1208,1062975421308805284),(1209,8117540287063797285021),(1210,84628054328766330044620820),(1211,8117540287063797440674),(1212,1396163716932059161),(1213,2213857015963656069142),(1214,136903627645081),(1215,102762421346446116274118676),(1216,250085953230197253612597747720),(1217,7221379649562506678158901750562836),(1218,102762421346442267177951261),(1220,10957852425724612870180),(1222,8449455562006669402260),(1223,9335083931726721204393),(1224,1855549574849822808),(1225,16913006689),(1226,16711876809),(1227,7859159753297432559773),(1228,136903493427353),(1229,217895582757038166813528195080),(1231,1022438076189417653),(1232,56826302738953347710263340),(1233,8117549295912521187529),(1234,11363649243207575085076),(1235,16624427273292065200537604),(1236,12544339963460102823956),(1237,5030513007506928803144281770623124),(1239,881506399244266231986502672420),(1240,7121271974300132548756),(1241,69218973125745250625945748),(1242,139102919499930),(1243,1387141124380139545),(1244,11437512780696078565398),(1245,1387144423317872660),(1246,217895582757101217208311382024),(1248,240186059508878591315727818760),(1249,7220795340956863731536012347850756),(1250,7121289988698977632404),(1251,227807566732857313112256561172),(1252,564565343267803087557919940633),(1253,11474271148208413655048),(1254,217903743080170592250078871560),(1255,70126146975193350909526149),(1256,14094319779),(1257,84628054247692739853574152),(1258,84628054391824420939399176),(1261,12885926009),(1264,12953460905),(1266,11363464595622852927529),(1267,139102515462172),(1268,299614134341569300789794873380),(1270,55617339931263982684496008),(1271,918828893057810573),(1272,139103792046285),(1273,107598235323379625314517013),(1274,1396207701625069618),(1275,29016581061176261829951504),(1276,59157542089216054855065195877165727765),(1277,59157542089216054855065195877501272085),(1278,8449410519962276364451),(1280,125352446599209),(1281,136903627808937),(1282,8117414157133615824923),(1283,210471871788570618082449686553),(1284,846777897163399315),(1285,1121502422235455648),(1286,846776246755033220),(1287,846777897163530403),(1288,136904768676041),(1289,16711868617),(1290,11363577188362316300313),(1291,12544200349672429264915),(1292,16980344893),(1294,102763306790158905553362969),(1295,869295895300382880),(1296,7221379648655332684584615657373716),(1297,136904567349449),(1298,93393098625440303915671572),(1299,954852741670437013),(1300,136905037226148),(1301,12544222866021097381913),(1302,12544200349122673451028),(1304,16913465409),(1305,16711590057),(1307,13134563722822712401961),(1308,139104127590618),(1309,30528955996465789566951449),(1312,102266795630643),(1316,136904768495799),(1322,12544182333624451440660),(1324,102762716471831098466869268),(1325,614076294861681134167680811156),(1328,846777897163456669),(1329,99516675235989),(1330,819754096349077556),(1331,11363577188362718978073),(1333,139104127500461),(1334,84628054184644544429195281),(1335,89464347776934416151093256),(1336,139104127500388),(1338,89464348029139843910148101),(1339,767558489697981452629196275716),(1340,124259512541362),(1344,1032473428561955796012945801221),(1345,3726688208735562776580),(1346,11437512782895235981337),(1347,125905222156360),(1348,13134568228071808999492),(1349,14056833363716612849684),(1350,124259512262803),(1352,1499194),(1354,2535603290470288584192343247396889),(1355,217903139613466025860607934472),(1357,8560307172580884021410),(1360,12282388612),(1361,84628054184646193965113349),(1363,76472970796833586428920008),(1365,819743653069250706),(1366,136903694753975),(1367,136903627808966),(1368,990912328639078547),(1369,7859258841836089974932),(1370,8449478083853298245780),(1371,990910679572963476),(1372,125907370320038),(1373,99517145063570),(1374,1468212514876760087),(1375,136904567095465),(1376,84628386433217747979804692),(1382,136904768757973),(1384,250093207596888775321025060889),(1385,2393542227302386202213211216969736),(1386,117112149655684),(1387,16980353181),(1390,139103523274924),(1392,16711852233),(1393,16711614633),(1394,93694813427370517996896260),(1395,84628386370166254490329113),(1398,990910679707459780),(1400,26598766346961997491544072),(1401,959382179283705925),(1402,16711606441),(1403,136904567087273),(1405,136904566972569),(1406,1769961385082691605),(1407,6937351642939786918200585111257110),(1408,1765463836863447070),(1413,16711688361),(1414,14020088505352952971324),(1415,990912328638914717),(1416,107598382910851808959569961),(1417,881506399096678750456002289700),(1419,36573991008492346287743012),(1421,11363649242107258019859),(1422,5030488246590375301226297874907284),(1423,36573843362459620370456612),(1424,6715371477258046119973),(1425,94905178111042244170719258),(1427,1031417234474549380),(1430,954846687443263509),(1431,125907370434729),(1432,16912228417),(1434,7969822190145161576581),(1437,138551418126390),(1440,810742499315785787),(1441,1135006073687089211),(1443,68916741670855888258367620),(1445,7859263336088862007444),(1446,869298094524989597),(1447,16980476117),(1449,1135037411917013169),(1450,114912388489360),(1452,4381530368342878032642343640907921),(1454,139104127500332),(1455,139104060399829),(1457,29319661241962540181110813),(1458,51509978297187238379037696593942937604),(1459,972894631594533012),(1462,815246651384152210),(1465,16913006713),(1468,113944653095951862283403284),(1469,84628054184646193696653329),(1471,8449599694786998206597),(1472,130307430523052),(1473,1032473428561955796012945842181),(1475,139102516519069),(1476,106114483200141),(1477,136903761911961),(1478,130307497607341),(1479,125357748199465),(1480,139102986395821),(1481,125908712857797),(1482,139104060137645),(1485,1531968),(1486,12550381689),(1487,16644530301),(1488,139104060186811),(1493,8412670170687277965337),(1494,16712015944),(1499,8560230603689764896913),(1501,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2375985,get4 s2375985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2375985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb320eac85913e9 0x2cc40dd423b8396 0x9060f681248377 0x249429f80d30f29) (w 0x92e566881881a7 0x16243cc84e50909 0x118c314824b0b72 0x74403b82cc84bb)) (q (w 0x162c0178895049a 0x1a144a7810f0b0e 0x4fc3618289013e 0x204407585490d9e) (w 0x16e430684a709a6 0x1a84314842908c6 0x1f1c12e879d032e 0x2a9a03bc6a10852))) (q (q (w 0x3ce269846101e6 0x97601980d30f8d 0x1b0441882411039 0x14fc07988110a92) (w 0x9c642c854884c7 0x90445986b30f2e 0x974131879b066e 0x14fc49587e100ee)) (q (w 0x34c1da810502d2 0x1de01981bb1046 0xd341b1889d0f81 0x97403b87d884bb) (w 0xcc0dd882301a6 0x97630f88cc80ef 0x2b344ad83c912bd 0xa0c324834084c7)))) (q (q (q (w 0x1d414c84fb00ce 0x12cc3678b5d021e 0x1abc13187b1032e 0x1a1409281e110a6) (w 0x28c418867511d2 0x1b04361809f0162 0x1ebc07585491242 0x170412e87b301e6)) (q (w 0x247415586290fc2 0x1e343d1853f1256 0x34c03b87ad0f4a 0x52c01981bb1046) (w 0x19c2f8882280cf 0x1d6501816880cf 0x1de056818d027d 0x16f43e388110f4e))) (q (q (w 0x1dc40840d38a9e 0x34c30684a70f8e 0x28cc3ec807502e6 0x19e41180670f0e) (w 0x1e7203ac4e90b6d 0x1e744118af500ce 0x1de5c9859480cf 0x212a069c0ad1095)) (q (w 0x139440c40f3839a 0x18b42948a6a839b 0x4fa131c385172a 0x5cc0c680ad0966) (w 0x280c3ec87871022 0x64c57a8169170e 0x1e740dd80671046 0x90a09fc04f00cf))))) (q (q (q (q (w 0x5d4371417383d2 0x1194231814882eb 0x64e387894c8293 0x6ee231852b0a15) (w 0x5f2121c2910f39 0xa440f385cb1312 0x13342f042738b4e 0x3bc36442758b46)) (q (w 0x48a13bc4950926 0x1c07a8215017e 0x134c57640f58006 0x9e621385d8842b) (w 0x1ad2141c4d307f9 0x132c3044285899a 0xa663508428851b 0x24ca153c03d1335))) (q (q (w 0x74a180c2bb0626 0xc1d3891b00be 0x7b41ab82d280bf 0x85c12a41d3855a) (w 0x1b2c36282fb0686 0xafc4bb42558566 0xbca181c4610bf2 0xcb444c430796da)) (q (w 0xc4619688628613 0xa9a18fc2bf121d 0x2cc3a842a783c6 0xacc5428b648683) (w 0xd2e2d28608868f 0x2b021aac42d0b01 0x126c1fe436b815a 0xf061e484068763)))) (q (q (q (w 0x16121ecc03d1301 0x100e2e6826f085e 0x2c42203c77d0851 0x17cc4d1442f909e) (w 0x11ce1b18690889f 0x2c9a249c0eb12f5 0x126e3c885bb1292 0x44e08980911555)) (q (w 0x1ed41c489a105e5 0x10610280408947 0x25c2138c2710df1 0x16d412744a58ae2) (w 0x2bcc2c244dd8096 0x23a43a4896889cb 0x13e60c786f489df 0x2afa280c1db0e89))) (q (q (w 0x22d40af45078662 0x27b2110c31d0442 0x147c401450f817e 0x86412c81c48a2b) (w 0x8d408645218ade 0x15460c58b7a8a9b 0xa322adc1330f51 0xf437a428d8b4a)) (q (w 0x1354243458b8992 0x10c4e7459788c2 0x168c58b82748b3b 0xab41ad82d284eb) (w 0x16de1bd862c8b67 0x18fa2dcc0730815 0x21da2dec3730a3e 0x16fe2e586550e4a)))))) (q (q (q (q (q (w 0x2c7a2f8c4c10e5d 0x3ac2a946058982 0x143446045538d9a 0x10e621c84548c27) (w 0x271a30ec1e30bc1 0x191e15583650176 0x212a324c9a90c49 0x432326c0ad06e6)) (q (w 0x1974536803d0a02 0xdbc39f45018d46 0x198626286088ca7 0x19ce2b885ab0b25) (w 0x17f43e382bb0fb1 0x79c2364677801e 0x12b422c89c68cfb 0x1f82340c0bb0a3e))) (q (q (w 0x110413f46879736 0x1e1c00287b484ff 0x51a346c37306e2 0x160038261000a) (w 0x22130c2a30ddd 0x2042151c0cd11a6 0x2661fa83fb0132 0x1a361ad868d0fc1)) (q (w 0x2092224c0390891 0x1aa62e085471072 0x1ed4467838f1699 0x19c3b646ad876a) (w 0x180c19883350fde 0xd6416c46af8456 0x71c1f78a9a8d6b 0x2e2c27a8321066a)))) (q (q (q (w 0x15c445c88990b56 0x1b2627a8994866b 0x1782348c36f0d21 0x92425385a103b2) (w 0x45c022812b04a2 0xbec06f82171236 0x946197800f0e3e 0x1af439c84790fbd)) (q (w 0xd6416944798e86 0xb142fc46cb855a 0x62c4d346cd8aea 0x126a0c5c111021a) (w 0x161c29e449b89d6 0x73c13d453d87da 0x9ee26884a0839f 0x25722c3c8c70c11))) (q (q (w 0x17e2369c3150576 0x9a456e46d58ae2 0x1eaa374c38d0dbf 0x228a0c9c193018e) (w 0x1a6a377c4650e1e 0x1c8a34dc2f303b2 0x186404046f58a3e 0x1ee03d82528def)) (q (w 0x20220a9c1530949 0x16ec4b547138366 0x7cc19182ee8e3b 0xc4c17741f3857e) (w 0x187c09f47258576 0x1c9e1928772827f 0x71a394c0d9102d 0x1cee2b885ab1492))))) (q (q (q (q (w 0x1cfe1f084eb1185 0x18323a2c2a90bf1 0xf6a141cae10506 0x10761fd841d128e) (w 0x20623a8c5d100b5 0x6c440c44e389c6 0x136626c88188363 0x2062279c4f31031)) (q (w 0x14e440c44e789ce 0x6be0d788188a73 0x20620d5c1ab1031 0x113440c45338a66) (w 0x14d629a8818889b 0x206229bc5371031 0x114440c452f8a5e 0x13c6278881888a3))) (q (q (w 0x206226bc4d71031 0x133c40c44db89b6 0x6de0db8818899f 0x20622afc55f1031) (w 0x149440c45238a46 0x149e29388188a4b 0x20620d2c1a51031 0x6e440c419f833e)) (q (w 0x6d60da88188373 0x20622b5c56b1031 0x159440c45638ac6 0x159e2b388188acb) (w 0x15122b4c5691031 0x153c22945458a9e 0x150e2a7854288a7 0x66227bc54f09ed)))) (q (q (q (w 0xd8c12041999092 0x6ce0d982608483 0x1122130c32f0e25 0xdcc34044498992) (w 0x14860ef85208a9f 0x9da2dfc1e30b7d 0x8ac09f42778bfe 0x13c40db856a827f)) (q (w 0x1c4e27986108d03 0xc9c3bbc4d90c21 0x159404385628f03 0x16b42b88934810f) (w 0x64e27181928f07 0x1b23bcc4610ef1 0x1594043850b02ee 0x1e120bbc4630a46))) (q (q (w 0x135c24e478d8406 0x6e42b443fb87f6 0x26c43c3479188a2 0x1d0a3ccc09f015e) (w 0x1db212ac60904aa 0x14242fc479b8066 0x1e8e21b85668a13 0x1d6220dc4510835)) (q (w 0x83a3acc77f142a 0x11da003c003000e 0x10a2255c4590956 0x259c39e477f8a6a) (w 0x1cc4fb47a58d92 0x1e9e1f782cc80e7 0xc0a3d4c4f30ed1 0x111c2b34303933e))))))) (q (q (q (q (q (q (w 0x1eae1c689c4888f 0x28223d6c2bb0bf1 0x289447b47af8716 0x118c29188288f63) (w 0x190c09c83448f67 0x4412b800d00e2 0x9ac1378b110806 0x1964355884d02e6)) (q (w 0xab435986b90d8e 0x360f481f90cf2 0xe9209cc61910d5 0x95e155800f116e) (w 0x80c2d788bd003d 0x6e4036401f8ae2 0x6c42b341a5834a 0x4cc09b883c874b))) (q (q (w 0x15840dc83c68c87 0x15a23dfc3ab1236 0x1dfa21ac565086a 0x6ac09647c58a4a) (w 0x23543db80088fab 0xb4402e872c8f6f 0x1ede47287b68fbf 0x129c2b247e5864a)) (q (w 0x1fd648385668fd7 0x1272401c1ed163d 0xd8c589449d89b2 0xca43c6480983da) (w 0x5c00a82da8f1b 0x1bc431984e6802b 0x77c41e401787fe 0x116c22e80b913e6)))) (q (q (q (w 0x210c474847508fa 0x77e06487d48173 0x23e2378c1cd1175 0x3c4dc45bb8b76) (w 0x195632a886e8fab 0x284087818510a9 0x62e10c818b111a 0x9d2186c2c10619)) (q (w 0x128a13ac1ed0b96 0xccc1348a0b023e 0xa845a087e0823f 0xd341e3891b074e) (w 0x42c039810c8947 0xec14b817280e7 0x20941cc87c68077 0x12c275812c852f))) (q (q (w 0x205e2d7879c901b 0x1c7240cc5710b1d 0x3b424a4205840a 0x13c4498449588be) (w 0x139c424887e8e3b 0x208627385649037 0x20a6538824116b9 0x206c2b2817b0289)) (q (w 0x1fe44da876d09ce 0x98c31487e116ba 0x20be3da8b871092 0x20ee2b2808711dd) (w 0x241432348418a4a 0xcc3b681ab0f0e 0x14e43238786908b 0x21142b246478a1a))))) (q (q (q (q (w 0x13c4323884116ba 0x1db432388ff08d2 0x12b422c80330c12 0x18d4027882f100e) (w 0x21643da85fd0c72 0x191e41887390d66 0x168423484d70379 0x20be253883a837b)) (q (w 0x1f1447f81bd0c12 0x1b8c46e80df042e 0x17f431c8635009e 0x1ce435988590f6a) (w 0x6f632388111062 0x1cac10b80df0fa9 0x5a43b6464791b2 0x34e1b280d282d3))) (q (q (w 0x1cae23283e30011 0x1e1a3eac5230851 0xcc0698807170e 0x20a404f88e281a7) (w 0x21243f086291376 0xeca131c4e704c6 0x14e431643b3876a 0x201c33587870736)) (q (w 0x13c069876d04c6 0x34e0de87b50c72 0x6f62d08a391031 0xeca131c1ab0ac9) (w 0x10a41ce8463161e 0xbd435088490c5a 0x34c13482cf076a 0x115403583b29053)))) (q (q (q (w 0x17442b3856509e2 0x1e1c0d585390c52 0x201c019866b0eda 0xcfc17a86391052) (w 0x129c30487430d7a 0xcfc1ce81ab0aca 0x9a416783b50bfa 0x18e4292862d01a6)) (q (w 0x21c1d740d3809e 0x20c439c8609094e 0x1f841c387870cd6 0xcc3b685fd01a6) (w 0x13c31c85250c5a 0x1acc0ea859e81a7 0x34c33585f30b42 0xd243ec850b0556))) (q (q (w 0x13c426d83fd075a 0xe1c3c3800f010e 0x13c31c85250c5a 0x34e1d780330eda) (w 0x34c40383491369 0x13c31c85250c5a 0x159c1f08b5481a7 0x6ec0ab8155129e)) (q (w 0x13c422a41558a4a 0x6ac2b381578aca 0x55440380330eda 0x17820aac525084e) (w 0x2eda0ddc1e30b52 0x2cbc11283fd01b6 0x15c40dd879d102e 0x159c41f84510ff6)))))) (q (q (q (q (q (w 0x55404381af094e 0x34c3f0839d055a 0x23fc31687b5069a 0x18e41da82cf0a4a) (w 0x18a2069c04f0c6a 0x18e40698a390efe 0x138c0b440d3809e 0x178423480db89e2)) (q (w 0x5560698639094e 0x18e402787c5105d 0x57c1d78906835f 0xcfe043856503ab) (w 0x18e402787c5076a 0x1f841c287b48693 0xd221c2c9bb08e6 0x1ce4304846901b6))) (q (q (w 0x3c0d783851062 0x34c40e804f0c72 0x7b4156815481b7 0xe6c1c387b50fc2) (w 0xd34069881d009e 0x201c273876c82ab 0x5543c380bb015a 0x10a20aac0db0c72)) (q (w 0x6be3be848d1206 0x1e1c05d88071092 0x55406d809f009e 0xcc131876c8693) (w 0xd2429c81af100e 0x18e406d809f02aa 0x25042ec40db809e 0x9a43e2862f0ac6)))) (q (q (q (w 0x36c069804f0c72 0x2d743e2862e82ab 0x13c31c81551082 0x4f45ae415581b6) (w 0x69c0b2862f00da 0x1e1c28687b50356 0x27c05d84751012 0x161c35e884311d2)) (q (w 0x182422c87430e72 0x1fec2348811079a 0x1db425384f109b6 0x227c403803302aa) (w 0x13c069881d01b6 0xcfa069c00f0c72 0x14bc21440db89b6 0x5560da88ee827b))) (q (q (w 0x22220d3c52f0fa9 0x13c409541af899e 0x21b43fe42638096 0xab435a4349917e) (w 0x6dc273812c870b 0xebe27986b0873b 0x3e418e81551669 0x2592239c81109b6)) (q (w 0x11cc5508225844a 0x4c2239c811063a 0x204407c831d0616 0x3e6408831d044a) (w 0x208c23986390ab9 0x3e640880f909c2 0x295427e868f1601 0x4a618a81288263))))) (q (q (q (q (w 0x106c09583f51115 0x8960368047036a 0x159a185c5710f59 0x13dc29a431d8a4a) (w 0x28e431484290ea2 0xc34232846b066a 0x3dc2b881290f5a 0xbbc36981fb0012)) (q (w 0x159207bc2bb062a 0x15d40e141298a1a 0x12a405d89148387 0xc56284850a861b) (w 0x2a52181c4cf0605 0x265220dc4af0b96 0x2124553447380ba 0x13de276860c89c3))) (q (q (w 0x127227ec5291289 0x73439e449d88c2 0x8ac24783ff1172 0x1de4219856a8a13) (w 0x142e0d8853315da 0x71a297c5ab1225 0x9c450e466b8506 0x122429183da84e3)) (q (w 0x16ee2b985ba8d1f 0x138c4bb872b0919 0x229413346b59092 0xc4c55d82ef01a2) (w 0x1cae23084650576 0xabc15880150859 0x561698b13135e 0x21c2158c4cf15d9)))) (q (q (q (w 0x122c242809f094e 0xb14450442d801e 0x1dfe28e8a58858b 0x3d62b0824701e9) (w 0x91e2b885db0b29 0x62a285c4cf0a15 0x25bc17f89f70156 0x1cdc42c82b3150a)) (q (w 0x1d0c32e810f021a 0x14e629c89248317 0x121a3d9c4e30f65 0x15923eac461099e) (w 0x7244604809834a 0x36424441c9871a 0x1e4448d448987c6 0x246a417c4d71053))) (q (q (w 0x133c24f483b80de 0x1dba420c461093f 0x1fba422c4c9098e 0x159a423c89d0726) (w 0xb0c3f3484f80fa 0x1c3c03b47e7908e 0x211e2f9846508c6 0x2e22f8c00f0be1)) (q (w 0x17342e285a3079a 0x117422d883c8173 0x11761c0889e88b7 0xe42058079021d) (w 0x1d0433787430cba 0x102e05686908073 0x1ed22e6c9e1078d 0xc343ac46918722)))))))) (q (q (q (q (q (q (q (w 0x1ee44bc875c8eb3 0x1c0c42c86bd0eb2 0x17a422c84750df2 0x1f0424987648bd3) (w 0x20442f487d10cca 0x26c04a814f11e2 0x72c166860f041e 0x1b541dd891b0552)) (q (w 0x7641a6838d0722 0x2e8431583c907ca 0x14342b889130b1e 0x141429485250a5a) (w 0x45c2e6414f8b5a 0x12448d4493865e 0x173432f88fb023a 0x24fc004411d871a))) (q (q (w 0xe344c78ab50582 0x2e0441c458f85f2 0x4762c7811d1182 0x17a6291808702bd) (w 0x1996283873b0ce5 0x2bec44c83210f49 0x222420785628e77 0x16e2207c84915da)) (q (w 0x21242b2407980f2 0x10a429a878a8b73 0x1e2e53183068eb3 0xe2444b8a0f060d) (w 0x120430847a5864e 0xc1a240c3270f4a 0xe2450787af02b6 0x15142af861082b7)))) (q (q (q (w 0xc9c505848102b6 0xc1e033875a82b7 0x1ed2162c2c504cd 0x2b449741ff83fe) (w 0x15c440e436b86d6 0x2a1c50044818b3e 0x2b845c745458b52 0x1f1c1f987b08abf)) (q (w 0x1dac01987ed064e 0x11cc50886c9101e 0x183c2af8b8f100a 0xfce11785a1103e) (w 0x5a62af86c902d1 0x1db43a38ad1100d 0x24dc307855f08e6 0x1fba3b5c5a1076a))) (q (q (w 0x169c3fd876b02d2 0x2844408416987e6 0xfcc2d387fb02d2 0x12bc08441698b42) (w 0x208a084c0eb016a 0x11342b4416982d2 0x1136278882887e7 0x1eda0a7c14f0c51)) (q (w 0x2d8a2d3c325071a 0xe9c11d476b86de 0x141628285f90f4b 0xf141e189ef0115) (w 0x1c282862d0726 0x105c20884130b26 0xa0c45c85710e7a 0x2384213860f064e))))) (q (q (q (q (w 0xc9c28287a68787 0x1c39943c58c1e 0xeec31683c50006 0xf0c4b18a79074e) (w 0xc9c2cf828311c2 0x10a42b8891b0c1e 0xbd4115882513e2 0xe3f785a1042e)) (q (w 0x201c00781090ed9 0xccc14183f5046a 0x167c30783270f8e 0x204410b85a10ae2) (w 0x97a084c21712c6 0x4ec107842304d2 0x3c439984f90396 0x1a24352867b0016))) (q (q (w 0x5c4334866d10aa 0xbf41a28343011a 0x86c2fc891b00de 0x129c11a822f0432) (w 0x1f1c155800f05a2 0x123c1d8860f064e 0x8ac17a82830e7a 0x167c45c83a70fc2)) (q (w 0x1b1c10b85a10ae2 0x16cc1ad86b310b2 0x4241d387e10c32 0x1fbc30783270f8e) (w 0x5a411788230006 0x2e2c3cd40038b42 0xc45c8283100e 0x85c2d085710b3e)))) (q (q (q (w 0x13c42b2400382d2 0x13c40aa83f2811b 0xe001882281e3 0x30e0d8838b0185) (w 0x432084c7df1171 0x1c3a086c0eb095e 0x20743c387990f5e 0x85c2a2413b815e)) (q (w 0x149c3ac41698006 0x25604a82cc846b 0x1b5416581cb05c6 0x28e44a78463004e) (w 0xbd449a88f907c2 0x16445442cb8ae2 0x5d4076825b10aa 0x9dc36e826f04d6))) (q (q (w 0x1ae442c89570d56 0x1bc1ab887b0d66 0x246c3da85c10d0e 0x34c3f788e1029e) (w 0x8cc117821b05ea 0x12b422c85a90bfa 0xfd40b482cb100e 0x85c21484fb0b3e)) (q (w 0x1d4400185a10ae2 0x27441c0895280b3 0x2415f89fd04ca 0x2a34387859307ca) (w 0x10a402c87c70e6a 0x1d442b885a1042e 0x1660018663104a 0x53e0758afd0f11)))))) (q (q (q (q (q (w 0x18cc137c4e31011 0x9de30f8269114e 0x175421486330f65 0x15c449a82770f6a) (w 0x10a213bc6350fde 0x244c02d802b151a 0x16e2b886ed1032 0x2a34208870f0b25)) (q (w 0x30c3c342d19052 0x164c3b6870f02ce 0x110421e844301e2 0x15c402d82d10852) (w 0x1af442185b30f8e 0x1db202dc70b0e0e 0x1a1c02d8099089a 0x17f42cf86330fde))) (q (q (w 0x198c13b88070ae2 0x85c2d0822f00b2 0x187c027800302d2 0x280402cc00300b2) (w 0x1a4c0cd40038006 0x87446e405b8cda 0x8342d6896a8187 0x5a610487b481e3)) (q (w 0x18a20cdc7c50c59 0xc5c084421d8f8a 0x13f4214422f9132 0x1ed41cb819a84ef) (w 0xf0e47087b485a3 0x150a1e2c3970f69 0x1fea1f2c8c10d3a 0x1ed21f9c811105e)))) (q (q (q (w 0x10461a6839110ee 0x1cfa209c37b0335 0x287a20bc5f311ea 0x2440964423864a) (w 0x104c3f044278256 0x1a340044413904a 0x13e61c9862a8887 0x9b2282ca131021)) (q (w 0x53435588a904b6 0x1ae41458293030a 0x78c43b8055137a 0x130c1b780ad007a) (w 0x1e7202ac2ad0a26 0x1f8202ac0550a0e 0x18a42e080550b6e 0x237c51683cb0a1a))) (q (q (w 0x2b445c84d91022 0x15641188e10f6a 0x104c0a6c6bf10cd 0x288c55688110fb2) (w 0x187c02a87fb00ba 0x208c47087b506de 0x1fec503879c80ab 0x12a44088a230a0e)) (q (w 0x1ed41b78055031e 0x1e7202ac82311c2 0x219c3ec8af70ca6 0xdbc02a87030d7a) (w 0x2b441188e10f6a 0xb3c38082da80ab 0x1c0c35e80ad1616 0xcc3f780551046))))) (q (q (q (q (w 0x96c1ac808084b7 0x116a12dc0330fde 0x236c34585c30b92 0x7bc0078619055a) (w 0x1bf43a686f903c2 0x1fec255881083c3 0x2ec199861512fa 0x22e20f7c51f0fde)) (q (w 0x16f433f86ff09b2 0x204451187fb0986 0x2ec0f7876d02ce 0x2044254871283df) (w 0x1543b6833312fa 0x208c3f781ef104a 0x11bc39d40558f3a 0x7be41180330eda))) (q (q (w 0x1fbc411850700aa 0xccc389405583de 0x2262136c82303df 0x236a145c8230666) (w 0x1f8430c81e10af2 0x1ed41c883a7104a 0x124c1a682d903da 0x1c0c35e89a50f3a)) (q (w 0xa2c40e82ab0176 0x261449b87fa83c3 0xa2c40e826d1046 0x1bf43a681e084db) (w 0x1fbc2ae87d904da 0x9b655d87aa83c3 0xbe41c6889704ce 0xa4e44b8aba8517)))) (q (q (q (w 0xbe446982a304d9 0x1abc571426d871a 0xb6655d82f28547 0x1f1c31a829711aa) (w 0x6a43f782db81a6 0x2217cc2a31046 0x1f1c14b88e711aa 0xf2e15188230c66)) (q (w 0x258439b88590dc5 0xa8c41183cb0827 0x1fbc06983ca88b7 0x1fec22d87d90752) (w 0x37c021804b08d2 0x208c17c8127025a 0x1f1a17cc5770546 0x116e3f783cb81a6))) (q (q (w 0x2042149c29314c1 0x130425a88070a16 0xd341c787b51006 0x1fbc3fd857708d2) (w 0x1141d144ab81a6 0xbe40d58127025a 0x9841d18126825b 0x208c06987ef0352)) (q (w 0x10c0ef41278546 0xafc14b80090c66 0x1e3410182ef05e6 0x4b440e81270f8e) (w 0x208a093c2a31046 0x1c12096c2a305b6 0x19c455a8abb01ea 0x1fbc0d487cd0716))))))) (q (q (q (q (q (q (w 0x27d42cf40f5825a 0x168423488590ae2 0x76416985e10d66 0x94a0efc2ab0bfa) (w 0xef448d80450b5e 0x12ac40e42538926 0xff424981df04a6 0x49c25384db0e3a)) (q (w 0x1f6415188230352 0xdc409687ef0752 0x208c31980f50f8e 0xe3c38240f58546) (w 0x1fbc07a87b5119e 0xe4c24940f5825a 0x3d4412812d0fde 0x34c24987ee81eb))) (q (q (w 0x208c07a80c90f8e 0x216412841278546 0xd341de82d50d66 0x1f64155809f024e) (w 0x208c06987ef0752 0x3d406487c70546 0xca4197845a81eb 0x3d6151882301ea)) (q (w 0x3d43b6813f052d 0x49e151882301a6 0x2092096c2a3053d 0x201c093812d113a) (w 0x49e07a876d0066 0x18cc411412d8fde 0x5aa129c2a303bf 0x94c29981b11712)))) (q (q (q (w 0x1592129c12d071e 0x10e42b342d3899e 0x9140a942db909e 0x20742b885af1572) (w 0x20943fd83fd04ea 0x208c40884b90f6a 0x1f1c169826f0546 0x1db429981b10646)) (q (w 0xc8c3e3835b01ea 0x1f844128253025a 0x209415188230c66 0x9164bc881082a7) (w 0x18cc29981b105a6 0x27c16a86b310b2 0x1db4412835b02a6 0xaac151882301ea))) (q (q (w 0xc8c3e383190fb2 0x13e20a9c7e1025a 0x94e1c983dd16ba 0x54e096892302a5) (w 0x54c137c3a70259 0x1f4502834482a7 0xe941dd86191236 0x18cc35981b10d8e)) (q (w 0xed40ae835b0502 0x208c18c87d90556 0x54c40380b50546 0xc8c3e380f50eda) (w 0x54e13787e1025a 0x4b40a982c31049 0x49c0ce87ee825b 0x3d409f876c824f))))) (q (q (q (q (w 0x4b41498806827f 0x9be09686ac82a7 0x9d6093812d0b99 0x4bc2d0807b02c5) (w 0x16cc1a2860903b2 0x27c41886750e6e 0x152438f86c110b2 0x1f6407583bd1236)) (q (w 0xb4c40884b90752 0x3c15686330a66 0xd7c13a838b0f8e 0x3d43b6861904de) (w 0x248c4128127025a 0x1f8203dc2a31046 0x1ee096807b0286 0x1f1c09f829702a5))) (q (q (w 0x11bc03d87ef01a6 0x173203dc2a31046 0x201c01987ef0716 0x49c07a876d00f6) (w 0x85c5db412f825a 0x16841d2891b05f6 0x1ce41d486090fb2 0x20c4319815d10b2)) (q (w 0xab453388250d66 0x17343f083570726 0x1f1c00781430d5a 0xcc26287ef025e) (w 0x208c093807b100e 0x4b407a876d0546 0x1cac162830080f7 0x99c15888a481eb)))) (q (q (q (w 0x3d42ec870d087a 0x1f1c42486290e56 0xa8c41187ef01a6 0x3d603d839f020a) (w 0x28e44da817f0765 0x121a093c8490c52 0x27c3fd8b4b09c6 0x1a1439b810b050a)) (q (w 0x1fe407586c310b2 0x63406987c70972 0x208c2fe807b0f0e 0x103c270412d8546) (w 0x4b440884cf08c2 0x3d43ec8127103a 0x1ec3f0839f1092 0x212402740f58fde))) (q (q (w 0x139c0688b4b090e 0x208c3f780d30f8e 0xe5c027412d8546 0x1f1c096876d01ea) (w 0xa8c41187ef01a6 0x1fbc1518a3081eb 0x6041318454825b 0x14d40ea806d0ad2)) (q (w 0x3e426d80db107e 0x16844c840f99022 0xbf4152891910b2 0x33406f8b590012) (w 0x1f1c38e8263084e 0xa8c41187d901a6 0x4be278804b0fde 0xf7c097817b0765)))))) (q (q (q (q (q (w 0x17ec24780d30f8e 0xacc1518823095a 0xcc3b680f90fb2 0x3d440387ef025a) (w 0x6d40ea412f8fc2 0x4fe3f780330eda 0x1ce42e089050171 0x11a40ec860908da)) (q (w 0x1e1c3c68785103a 0x1ed4151882300f6 0x2205cc7fb07be 0x216415f82fd083e) (w 0x182404f873705de 0x208c40e846901c2 0x2e455d87fb0546 0xbec10b801e8287))) (q (q (w 0xcc3b6873710b2 0x1f1c15988070bf6 0x54e151882301a6 0xc742ce808908a9) (w 0x15c44f881bd0e62 0x50c0a98609102e 0x4bc09f80b91576 0x1f1c11587d90566)) (q (w 0x3e425685fb01a6 0xcc3b687e1025a 0x208c07a88070fde 0x1f142b540b98546) (w 0x88447681190112 0x80455d80090e4a 0x143c0aa82bb02be 0x2e40af8155008a)))) (q (q (q (w 0x201c019876d025a 0x1fbc06987c701ea 0x1ad2044c2a31046 0x1684234824d0446) (w 0x1cdc0878609005e 0x1b0c42c82890d0a 0x1fe407586cf024e 0x21243ea88110972)) (q (w 0x6342fe8807025a 0xb943b687d90066 0x224194831305ce 0x1ec3c387e106a6) (w 0x208c3f780d30f8e 0x14c43b640898546 0x1f1c44f88070066 0x2e6151882301a6))) (q (q (w 0x239c44b826705b1 0x208c05c804e81eb 0x2263f780890546 0x22205cc41d1021) (w 0xa8c41187ef0c72 0x1f1c48088248113 0xd741ac83610f6a 0x198207cc07b0f0e)) (q (w 0x22208cc9b71066 0x4b63ec81278752 0x159208cc00f0231 0x2342097c1b709b6) (w 0x2400d8021039e 0xb0415f865f03fa 0xd7407c87b5119e 0x1f8403d8787069a))))) (q (q (q (q (w 0x6e0448323076a 0x2bc40e80e10ff5 0x4743b685af0b6a 0x17f403d878704da) (w 0x8619182a31046 0x84070c6331049 0xa8c4118807097a 0x1bd207cc089025a)) (q (w 0x1ec3c3881d08d2 0xa8c41187fb0982 0x16741f58b52823b 0x15c455a87310b26) (w 0x47410184a5102e 0x8ac32f871d0f6a 0x20940db8323100e 0xe243df413f84da))) (q (q (w 0x7c26e811d0f6a 0x33455d80090446 0x209430c813f017e 0xc8c40387e104da) (w 0x7e07c801b0112 0x143428f84971049 0x210c41a847d0b82 0x131414283cd0e72)) (q (w 0x1e1c05782a31046 0x8404440bf80f6 0x7c3b68807098a 0x861518823025a) (w 0x24e4408845707f5 0xe243da85470836 0x209430c851f0f7e 0x207405f87fb0042)))) (q (q (q (w 0x22419185fd0fc2 0x2bc26280f90036 0x1db403d8787100e 0xa8c411812d003e) (w 0x147c54586248043 0x163c1e488250c32 0x205c2b885930b82 0x2bc0108203094a)) (q (w 0x6c00f876d098a 0x1f8403d87870456 0xa8c41188070112 0x20f4061864e803f) (w 0xd042e3865700de 0x16443fd87b51236 0xf242bd881d105e 0x2a14281847d0efe))) (q (q (w 0x22426281190ab6 0x1aec43486b310b2 0x153c40885fd0c66 0x186428f86250b82) (w 0xd6416a88370e9a 0xacc03d87870176 0x208c40387e1025a 0x8600f87c70546)) (q (w 0x2044010812f0ed9 0xed42a7863302ba 0x1e1c15988070112 0x7c3e387e100f6) (w 0x861518823025a 0x22424983bd04a1 0xd6416a86b310b2 0xacc03d87870176))))))))) (q (q (q (q (q (q (q (q (w 0x208c40387e1025a 0x1db400f87c70546 0xfc0618640817f 0x1014008807110f2) (w 0x235c0c789c102a2 0x1aec434865b0a32 0x17f4542855b0232 0xd6416a86b310b2)) (q (w 0x192a01fc2b30176 0x179c30d875514aa 0xbec14383430c7a 0x20ec33640718566) (w 0x1c41da863d0eaa 0x13145428503007e 0x1b1c4348021017e 0xb5435986bb10b2))) (q (q (w 0x7c3e383590176 0x201c09685fd0566 0x1e1c15188230456 0x2241da87e100f6) (w 0x133425c83f2803f 0x8604482a31046 0x118424f80df0e3d 0xff42d18480807f)) (q (w 0x69c2b284e30ff6 0x7c2d082a31046 0x1ce415188230c12 0xbfc0c182171062) (w 0xfc40880eb020e 0x21642fe801f0042 0x1e1c1ac82d50d66 0x208c3f082b300f6)))) (q (q (q (w 0x16e41d040218546 0x124c0db84e7053a 0x1acc42c82cf04a2 0x224010876d05aa) (w 0x1e1c1ac82b3003e 0xa8c41187e100f6 0x139c130891a8043 0x1ec3c380ad0eda)) (q (w 0x22400f8021013e 0x1684111804c8043 0x1db43fd84cd04aa 0x34417085bb0ae6) (w 0x6c2fe80d904ce 0x1864151882301ea 0xc8c00f828b104a 0x1f1c10187e10112))) (q (q (w 0x16bc4a4403f8042 0xbbc2fa82c10012 0x7c101803f03e6 0x22401087c70646) (w 0x136021839c807f 0x189428687d50489 0x1cdc39c88590e92 0xacc2fe87fb050a)) (q (w 0x20743f086190036 0xe243da803f0a8e 0x1db4145882501ea 0x7cc1608009009a) (w 0x7c01087c70646 0x13615188230112 0x2402684e30911 0x7cc1918b4b0582))))) (q (q (q (q (w 0x843e3801f0112 0x138c3478976809b 0x22419181f31696 0x1c600f80210f8e) (w 0x1ce447484e509dd 0x11a400b876d050a 0xbbc0ec80710ff6 0x6c2fe8b4b009a)) (q (w 0x151c40e82a31046 0x3d41c487b5007e 0xc8c00f828b104a 0x5e04480210f8e) (w 0xb8413382230385 0x3d41c4801705d2 0x1f1c0448323003e 0x5e04483050042))) (q (q (w 0xc8c010c28b01c1 0x7c04482cd007f 0x49c1518823002e 0x1ce4071824e809b) (w 0x2b44de8831005e 0xd64265818f136e 0xbc26e876c805f 0x74433b82a9002e)) (q (w 0x1f1c3f0807b0f0e 0x72c1518823057e 0x1c613d8810805f 0x2b4079810701be) (w 0xcbc3b684cb031e 0xafc3e38359005e 0x2243f0807b0f0e 0x208c2fb8017003e)))) (q (q (q (w 0xbe09387d90546 0x63c056810700e1 0x17dc00b801f0996 0x1ec3c383590136) (w 0x13416087c70fc2 0x208c09387d9005e 0x12c46540718546 0x26c038876d065e)) (q (w 0x7c044802f009a 0x1794478891a805f 0x1d0a026c089003e 0x6844b081230fd2) (w 0x92412785610b42 0x11448d4071865e 0x1ec3c3835900e2 0x72c15f87c70fc2))) (q (q (w 0xbc3fd804d03a2 0x5c15481270fb2 0x11615188230112 0x20943be81bd0825) (w 0xafc0e587c70c66 0x10c08d8009168e 0x1f642fb801f022a 0x208c01787fb024e)) (q (w 0x26c06f80170546 0x841664043808a 0x49c00f824903a2 0xcbc00b82a31046) (w 0x10c022809b0112 0x49c55d823a8043 0x840c085608087 0x11404d80430112)))))) (q (q (q (q (q (w 0xd6400d87c68043 0x6e3f0807b0f0e 0x246c4da806b0c0d 0xa1440e86a10852) (w 0x2244db88310e72 0x1db43198825003e 0x5c01787fb0042 0x1ec3c387e10cee)) (q (w 0xa2a010c2a31046 0x209401087c70646 0x22415188230c66 0x208a010c017003e) (w 0x7c04482a3007e 0x228c203402f802e 0x207436a881713e2 0x124c1c887b503a6))) (q (q (w 0x7c01080890456 0x1f1c3f086cb03b2 0xfe03d8787005e 0x118413d86d508d1) (w 0x1ce440880df0c12 0x2b4418810701e6 0x1e1c265818f136e 0x5c00f87e100f6)) (q (w 0x1f1c00780210036 0x10e1518823005e 0x274423485e51019 0x8415188230daa) (w 0x13ac2104021803e 0x240c21b84690096 0x212421486290d42 0x208c2d0802108c6)))) (q (q (q (w 0x22408b801f0546 0x129c25880b88043 0x7c4b086090ff6 0xbc3e3800f002e) (w 0xfa00fc2a31046 0x1d0c35e884b013e 0x10c3b68021003e 0x6c00b8633104a)) (q (w 0xa8c411802f0f8e 0xcbc021876c802f 0x2241828089002e 0x34c00dcb9b002f) (w 0x14c200fc2a31046 0x2092010c0170702 0x7c3e38021173a 0x7e00b82a31046))) (q (q (w 0x8600b82a3173d 0xcc3e3845d100d 0x84412801b01a6 0x1db400b82a31046) (w 0x1f144604017803e 0x7e1b080808037 0x1ed43fd81e50a01 0x163410485a10b5a)) (q (w 0x7c32485c10b2a 0x210c3a4847d0792 0x1e7426287430e72 0x2bc01987ef002e) (w 0x176a00fc5710a3e 0x10f451382bf163a 0x71c40c85930452 0x1fec2d080990b3e))))) (q (q (q (q (w 0x15c400f872f0cc2 0x1e7426281050c06 0x17f417a861f002e 0x11da00fc8070296) (w 0x210c5408a6d15ca 0x19843a187390cba 0x255c00f881d1402 0x5c3ce84c510b2)) (q (w 0x201c28f80af0bfa 0x115c1fd87fa803f 0x145423b872f1022 0x18cc00f86f90e6e) (w 0x201c26280af0a3e 0x7e2fe80170f3a 0x26438586c504f9 0x15c417a8017038e))) (q (q (w 0xacc0b789788043 0x845068687013e 0x3c4417881101d6 0x168450080590ae2) (w 0x1cbc33086330ff6 0x17f400b879d098a 0xcc3f787870716 0x43401886448043)) (q (w 0xadc1fb814f0dc2 0x3ac07386dd056a 0x1d0c32e873712ae 0x2044319882e805f) (w 0x1e7426283ff005e 0xcc3f785fd002e 0xfe15980808063 0x1e742fe883b14ed)))) (q (q (q (w 0xcc3f7803f002e 0x10e05289d2807f 0xd04206850d088d 0x18cc0d8803f079e) (w 0x1cdc42c80330fde 0x1d0433787391086 0xc43fd803d0cc6 0x1e7400f80210f0e)) (q (w 0x7e40384c5002e 0x1e7440e85470cf9 0xc12010c5fd002e 0x201c01987ef003e) (w 0x84404b86d4803f 0xc601380170012 0x29ba01fc0330ab9 0x1aa458b4037806e))) (q (q (w 0x216401987ef14ee 0x1ce4262881d1706 0x1d0c35180370e6e 0xfc3ec85fd0cc2) (w 0x76400b879d1402 0xafc48582eb0f6a 0x209401987ef071a 0x28aa022c807003e)) (q (w 0x204425084d715ca 0x1fec0178091012e 0x7640138a210012 0x23a4421873710b2) (w 0x29b440e87391706 0x19843a1865d098a 0x1e7404f85fd1402 0xaa453b402f802e))))))) (q (q (q (q (q (q (w 0x1e1c536802f05d6 0xe3404f804514c6 0x1cdc42c80330fde 0x1ce45c187430cba) (w 0xfc3ec85fd0cc2 0x2074262801f104a 0x5c3ce8a01100e 0xd1c3098a16805f)) (q (w 0x1ed42908037134e 0xafc4b78009040e 0x1f840ec82a90582 0xbc38482f305da) (w 0x216435188431706 0x198439b87430e72 0x1e74262881d1402 0xcc3f7838d002e))) (q (q (w 0x209401f87d90bfa 0xbb2017c807003e 0x82438782c10062 0x14043a1403191ca) (w 0x1fec33185d30e5e 0x2c01480f10b2a 0xb043c380dd0053 0xc417982eb14c6)) (q (w 0x15dc2b888e50276 0x1e742628105005e 0xcc3f7838d002e 0x209401f87d90bfa) (w 0x22017c807003e 0x17e43c380970052 0x1e7404f82dd14c6 0x15c42bb85fd002e)))) (q (q (q (w 0x25d41fc80788053 0x1d0c32e803d021a 0x131439787410cde 0x2af422440318bfa) (w 0x2bc3c38539032a 0x432886e50062 0x10c3a0866f10a6 0x17f439787430cba)) (q (w 0x1e7401f87d9007a 0x1ed2000c4c5002e 0x2a1400081db1192 0x1d0c42c86a312de) (w 0x198c01e872f0e6e 0x2c07887e10ff6 0x13141788a0d057a 0x1fbc1c680170f3a))) (q (q (w 0xfc3ec85fd0066 0x119c40840018ae2 0x165423b8a710aa6 0xf244ab865d1086) (w 0x161c39b87430e72 0x15dc2fe84c50cc2 0x3f40de400b88ae 0x17e451385390016)) (q (w 0x404f82dd0052 0x15c401784c5020a 0x7c412803f0fb2 0x2a3438b4001900e) (w 0xe342b880010e1e 0x7c41280330fde 0x224c2bf4001900e 0x23a401987ef071a))))) (q (q (q (q (w 0x2a0c27d84288017 0x230434e850d142e 0x210c01987ef071a 0xf4c262800b1706) (w 0x170439c88e90b0a 0x17f400b879d0cc2 0x280440e803f0fb2 0x201c00f88250002)) (q (w 0x1e1a005c0170f3a 0x230412985251456 0x1fbc00581e716ba 0x1ce4421881d0066) (w 0x17f40008a010cc2 0x7c412803f0fb2 0x2e00b879d100e 0x1fec116809911d5))) (q (q (w 0x15f440883cd08e2 0x17bc2f584590afe 0x21642e0800b08ae 0x1d0c32e873712ae) (w 0x2074262873911d2 0x17f40008a010cc2 0x1e74403803f0fb2 0x1fbc1c6862b002e)) (q (w 0x201c00f88250066 0x15ac0c183b88003 0x1fec3a184f10dae 0x176433e8609086e) (w 0x90c3ce881d1402 0x2e2e080170f6a 0x1ac0bd81570fe9 0x17ec00585d10766)))) (q (q (q (w 0x1fbc06d8811095a 0xba411389fc8017 0x1b4c07b8a8d0012 0x7e15d85711472) (w 0x99400f87a30bb1 0x189c005815f036a 0x66c1cb8381069a 0x1db4403821d0036)) (q (w 0x6e31c800b8002 0x25443ab882d028d 0x7e4698325057a 0x48a014c3e50015) (w 0x8c00e816112da 0x19c417682bf0422 0x7c01480c90352 0x1fbc2d3832504f2))) (q (q (w 0x43b680170036 0x1c9c50780088037 0x2200ec32511a6 0x7e46a8a0f0ee6) (w 0x74011c6390fdd 0x2c000876d0036 0xe34011401b8c56 0x7200dc00b0036)) (q (w 0xacc17d401d8712 0xa63f283770fc2 0x1d2423a84190c49 0x186401486c11086) (w 0x1e1c3f084590a3e 0xd341c583771022 0x1642b887e5105e 0x18242d08a010cc6)))))) (q (q (q (q (q (w 0x1fbc1d487d90bfa 0x209400b879d009e 0x8643218b228053 0xbec15980170f3a) (w 0x216422687fb03ca 0x1e1c00e87b50d8e 0x17f400b879d0716 0x1f941bb87e10566)) (q (w 0x173c1d487d90eda 0x147c30c86250b8e 0xddc3da87870fc2 0x1f9400e834d0716) (w 0x2042017c76d0e92 0x20bc27883c9044a 0x151c0f387fb0b0a 0x1f643da85fd0042))) (q (q (w 0xc941d484230756 0x1e74500881d036e 0x255c412802f002e 0xa439c88e90e6e) (w 0x865b9876d01c2 0x1fba014c01b009d 0x1fec4088029105e 0x38401084c1095a)) (q (w 0x640380010036 0x201c1d7803f0ed9 0x1a6a00dc0011046 0x282c14487b50a8e) (w 0x1e1c0d8838b169a 0xf3454b809f015e 0x3ac01e8509103a 0x20443b687fb08b2)))) (q (q (q (w 0x129c279805d0b42 0x1d2c193860f0f02 0x863ec80170f3a 0x1fbc01987a90ed9) (w 0x208c403801b0042 0x20944c9801b8002 0x16843918bac8043 0x208c19388988053)) (q (w 0x1ebc3c5402f8002 0x16c43fd8a3b0f0e 0x47c1c48a0f0eda 0x183c3a580170f3a) (w 0xc640e8823064e 0x1ed4014835f0101 0x129c017881d0062 0x1d2c193860f0dee))) (q (q (w 0x145c00088230042 0x8640388250036 0x1ed2014c3890f69 0xe3c3da402f872a) (w 0xde15087b48063 0x1ed201fc2070f69 0x9a41cf404386fa 0x12e2eb87b4808b)) (q (w 0x992026c5d50f69 0x9a4107405984d2 0x1e614e87b480e3 0x176a03dc39b0f69) (w 0x9a4032408984d2 0x18603087b480cb 0x257a048c9110f69 0x1d3c3da409784d2))))) (q (q (q (q (w 0x26e50587b48133 0x1ed2052c43f0f69 0x26ac3da40af931a 0x2fe18f87b48173) (w 0x1ed2061cb8d0f69 0x283c3da40c99722 0x4e00987b4819b 0x1ed2003c269000d)) (q (w 0x1ca43da4005800a 0x36e0d187b481b3 0x91a06ec2691685 0x9a413c40e384d2) (w 0x3ce0ad87b481cf 0x1ed207ac4230f69 0x743da401f803e 0x742d386de803b))) (q (q (w 0x39a00ec7ef071a 0x1a7431585431132 0xc2441140f78c5a 0x1b441dc40f98002) (w 0x3e440e81e70c02 0x1e1c28c83690322 0x13d43fd860f0b42 0x4411832d0ed2)) (q (w 0x1e74237801d0522 0xa5c049401d802e 0x7a049c825059e 0xcb4049801d078a) (w 0x11bc0008823104a 0x1e1c51d8bac803b 0x183c31582530ba6 0xcc3a387ef071a)))) (q (q (q (w 0x11bc0008823059e 0x3da00fc0170f3a 0x18ac460801f04fe 0xcc3f78747071a) (w 0x2094167801d0eda 0x7623780011046 0x7e21e84410909 0x14cc06b81cd090d)) (q (w 0x123401582f08127 0x35c05285f708ca 0x73401780930a66 0xae0fb802a8127) (w 0x26a052c3c5113d 0xb44010409b834a 0x11bc01040f780c6 0xfe01f8ad481f3))) (q (q (w 0x127207ec09b0fdd 0x73430688110b36 0x272a083c0f9100e 0x12dc0758979031a) (w 0x1fec3b68787007a 0xc5c57087d90566 0xc1c07c88070126 0x3dc195832d01fa)) (q (w 0x25da049c1070c06 0x3640028ad5027a 0x5dc04987e1057a 0xb4407c8807039a) (w 0x141e28020800b 0xbe01787868127 0x273206cc13d0fa9 0x36440880eb096e)))))))) (q (q (q (q (q (q (w 0x1db43fd818d007a 0x2b8401787d90566 0xb9c0bb87ef060e 0x18c0e683170656) (w 0x10c3f087a90126 0x16301809b000a 0x18dc021c0a51049 0xfc1784093800a)) (q (w 0x334133403f817e 0x24c3f783270137 0x1bcc01f848a817f 0x36604987ee819b) (w 0xc9c44b802b05e5 0xae05f80cd01b2 0xac06c889f01e5 0xac01487ee8057))) (q (q (w 0x2cc4c140298126 0x187c010402b87aa 0x2ce00e88068127 0xa404980050052) (w 0x5a412e8594800b 0x24e2fe80e88053 0x2aba05fc0170f39 0x366269860d0b36)) (q (w 0x65422187bb0cfd 0x6242148855061e 0x2d9c22b846308ca 0x2c405180ad0f0e) (w 0x1c0412b8887013e 0x1fec01e85ab103a 0x1dd42598017017e 0x1f6407582ab0b42)))) (q (q (q (w 0x1d1c4ca876d1022 0x18443a58aad0c1a 0x36431b87ef1332 0x72c02f800881d3) (w 0x29844cb87af033a 0x3fa02fc38b01ae 0x1e1c28d818f09de 0x1aa40f3835f00be)) (q (w 0x26643b680bf000a 0x17e40e860f0b42 0x21643428195068d 0x2c405186b30d76) (w 0x1c04051c8870b66 0xe9c3f0805f0f8e 0x1fec01e84b3002e 0x1f6440880eb0eea))) (q (q (w 0x207405f876d0752 0x28a02fc9991132 0x12cc40e808103d2 0x204407587fb007a) (w 0x1adc54d4081817e 0x19942b8848108fe 0x1d1c30580810aee 0xea43ec877500be)) (q (w 0x36407484e907fa 0x18dc3f789990eda 0xf04297405f802e 0x18fc2e085590dce) (w 0x1f841ad81391382 0x5c39683f5074e 0x12fc15582f50a2e 0x288c3fd803d016a))))) (q (q (q (q (w 0x1fbc40382711022 0x17c01087c70c6e 0x1db2040c0bf0c3e 0x20602f80810e76) (w 0x25fc1e684bb13f1 0x21a42d085b10ff6 0x28e35c884d0d76 0x1fec5c789fb12fd)) (q (w 0x1aec434881d017e 0x183a058c6b9109a 0x28e28b881d0146 0x1db413885051755) (w 0x128c43740d9817e 0x36419981170146 0x2fc040881d0e02 0x18dc3f78807002e))) (q (q (w 0x187c02f80210f8e 0x17c2ae87d880bf 0x3bc17e405f8c6e 0x147458685828103) (w 0x162a051c5c907a6 0x3660f1818f06de 0x1f62074c5250eb1 0xf444340ef8556)) (q (w 0x52079c0ad01d6 0x284085401591d2 0x31c05740a181ca 0x185c43340af8582) (w 0x172c1ba84ee818f 0x1a7442840e583ce 0x3a630f80e881ef 0x228207ac1b701e9)))) (q (q (q (w 0x1a4444f40f9857e 0x1f840f486ca81fb 0x41e0d8878681ff 0x26e05c833b0135) (w 0x1e1a05cc31b00c5 0x1f9c3c3410b8a66 0x24ac3c3410d86de 0x3042328ab2822b)) (q (w 0x432060c3e10936 0x135c323410d86c6 0xc60188786822f 0x13f208cc42f10dd) (w 0x25ca08dc60d0b12 0x32c3c3411d95aa 0x47e0d587868197 0x25a091c4250d4d))) (q (q (w 0x3c1a54127879a 0x4e61938062825b 0x1e1a09dc43710a1 0x3c53240d781ae) (w 0x20940ae8806827f 0x52c11a41438f8e 0x1f1c0698142828f 0x17142bf41438002)) (q (w 0x12b42f0414f8ada 0x1f443e98a411642 0x13040dd41538f72 0x1f3c3c78a4102af) (w 0x4020adc7b90fa2 0x4060bc81130faa 0x48a089c523067d 0xd0c1a2825f026e)))))) (q (q (q (q (w 0x4de21985628247 0x1f1c156800305f5 0x21ec3598859060a 0xf2c1e18b9b0fc2) (w 0x1114000845b0f8e 0x1c20afc22b0c06 0x1f64366802705d2 0xb2c3168463129e)) (q (w 0x24d4424842904ba 0x1d440af83e1129a 0x180c22285710b42 0x1e1a038c0e10456) (w 0x51c3c3415f8a56 0x586000845a828f 0x1e1a0b7c4630f59 0x29c441241778a5a))) (q (q (w 0x15cc0fd88f882f3 0x1e1c12d805482f7 0x2b4a02ac577076e 0x3ac2578719046e) (w 0x6061558003016a 0xfa0b5c16b0f0d 0x9aa01fc487156e 0xae40ee81c50466)) (q (w 0x60e0f3856f04b2 0x62625489850691 0x1f820cac0ad0ca5 0x1e1c00681991252) (w 0x6761bf87868333 0x1b242ab85550161 0xa440f183b9066a 0x2cc405f876d13ca)))) (q (q (q (w 0x1f1c1b188070066 0x68e4f280be8343 0xd8c0d086d11062 0xa1c33341a18f8e) (w 0x6c61b388248357 0x1e1c0d88ad71432 0x14ec31441b186ca 0xcda025c4290096)) (q (w 0x6d60e680630bd2 0x70e11581bd9046 0x2b9c3fd8ae11045 0x19e435d86850386) (w 0xed445787870ba6 0x1db4033804b059e 0x70c06487e08387 0x12c5af804b0a52))) (q (q (w 0x201c082804b81a6 0x34c41140c98066 0x14cc0df811c8387 0x61c3c3821f01aa) (w 0xcc403811115e2 0x69c10a40d5813e 0xa3c06a84b71022 0x1c041ec803b047e)) (q (w 0x168401e88b9103a 0xcdc17a81cd0c1a 0x8ac019880700c6 0x41416780d300ce) (w 0x196435d8685076a 0x35604f89bb0d72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14228562041),(1,57728051781671),(2,16711589932),(3,810740302977589293),(5,1139527266104975456),(6,147019264522474940432515640894023675486236),(7,974901),(9,125907236102188),(10,8458527407222744291660544663265316),(11,169),(12,128450877253388956818538501),(13,116560380272736),(14,99514124607573),(15,1067471873238515917),(16,16913170613),(17,12885893217),(18,125357748953229),(20,9335083949869669720108),(21,7221379649562506678158899602989061),(23,103915995889692),(24,106115556016156),(25,5704785945),(26,22064925534484117701410825),(27,106114751537196),(28,933438224939442465862746030097),(29,732891939054826204498636382225),(31,66498890031614534005981228),(32,70126147015730145602445445),(33,117110136078380),(34,9298023808194401501229),(35,110511523045513),(37,9335011851584909254700),(38,130307497500716),(39,16912425025),(42,76473007568671758759665689),(43,3726625148993387438105),(44,12483649581),(45,29016581061176261829918736),(46,136903761928288),(47,16711131233),(48,86321394720812),(49,136903493353568),(50,918820095353978925),(51,65975060070425),(52,222654191878160),(56,7416136118064384843817),(57,46524927181690797536570286659917234196),(58,136904567333065),(59,8707894651365021622436),(60,106114751733804),(61,139100905775148),(64,11437512798288398925855),(66,170430946533414),(67,120960775757920),(68,138554371571757),(70,990902429678772320),(71,124824616366432827151122451),(72,1139510222467006508),(73,36573843362474463777407001),(74,6863008549520194945173),(75,881488572200130949032610013229),(76,106114751643692),(77,41210388498003771180356324996330749996),(80,84628054391811776824156179),(81,940942028866975639644047638564),(82,139102516584492),(87,8449568155845845475372),(88,765115860429217572981733761060),(89,116560380264545),(92,1121513418157121632),(95,40),(96,8449626716386238996633),(97,130307497607212),(99,28412966877251568434323481),(100,1139446443409768473),(101,117108257234972),(102,66498779274588898083373100),(105,8120705077),(106,5050805308840694688936225904435225),(107,117110136283164),(108,29319144589005041095122969),(109,8707894651364685422636),(110,1135006066237988909),(112,16912425057),(113,9298190449627622572077),(114,1032479775533247787902085439517),(115,130307430506541),(116,139103052759068),(119,12214247475),(120,1031448572972146821),(121,2048741273712562988727120085360665),(122,869294244153262124),(123,1139541013154988077),(124,125908175724707),(125,59152755433120743936193198454640623620),(126,139102516682796),(127,11364032074464669016093),(128,66498779211523657947078752),(131,106113677393948),(132,9187509989582472282208),(133,121510329843740),(134,1139456889307177005),(137,986407079945699424),(138,139102516633628),(139,767592950393370124673553457205),(140,267426484283500700389784068137),(141,76473745636653023123669205),(143,88520954478620),(145,427414925729758033086172967957571888758813),(146,1387141674270367780),(147,7221154383463472734484488419450925),(148,118757994004573),(150,13872496534515737862185),(151,990910128474759264),(152,6896281737547621393248951015292948),(155,990910679036239968),(156,1121513418157105248),(157,130307430424621),(158,121510666346592),(159,100067638714487),(161,138553297895545),(163,121504357154844),(164,959382731590189211),(166,26297272793359132100304921),(167,13134563722822712401956),(169,291316934399190475856651725782755853123629),(170,10805780576),(171,299607181874223717275201282089),(172,14362288247),(173,35228598830789708346574142234926956589),(174,8154023897059201384501),(175,121510733455388),(176,14228652153),(179,12544348967910376710169),(180,125906229436460),(181,8117414157133011845148),(183,1017933926604660917),(185,89464348029142593159110664),(186,1396168114978594847),(187,139103053766684),(188,130306758639716),(189,8560320691627378516131),(190,89464237222574612355031048),(192,292185586784230933925944696857),(193,68628616563011850228200275941207121955),(196,6896556577464458072935522265112605),(197,4203851099152730105072508142746416425509978120),(201,1031441426146566240),(202,11363433064927097757721),(204,23111199022109871137621910234190916844442333028380),(205,16980082784),(206,103916399665180),(207,88521357631584),(208,75263454501199182578507821),(209,1387141674270367789),(210,12953329760),(211,14832803936),(213,1787958741766037538),(215,118211795796064),(216,4362575925),(217,7674714822310257369228),(218,616560336111921043343125184608),(219,106113677860960),(220,106113677795424),(221,299608088568588428247082311721),(222,542282119591251504015942287456),(225,16643530805),(227,8560307172580884021413),(228,139102516682933),(230,136903762026592),(238,13134568226422339739683),(239,16644022369),(240,5645244165243946835997),(247,136902150922336),(248,495231025565569714135125794841),(252,37178453918299658996064292),(255,125905424130092),(258,1031448572972048517),(261,8449581680390569140357),(265,9335083925671353172021),(279,9187509989582405173344),(284,139101174472732),(288,11363649248705267540013),(293,136904768659552),(302,139104127590444),(307,117110136389781),(313,309515537891821253384846254088),(315,1139529467276394692),(321,136904768659655),(322,13872496543862459277337),(326,113643491687321268010688537),(330,623990696393527666154492207129),(332,139103590629589),(333,2361403943108284235792),(335,16644022337),(339,1785032802502925514603269586100244),(356,14094393507),(365,990901879922860128),(379,139102986444828),(384,1031424932129874068),(385,990910129817165920),(386,1581110),(389,125908175741109),(390,240186664894157129163659837469),(392,136903493329049),(394,1017934476763349170),(398,1139531116207931488),(410,1139547610292060313),(414,13909313461468149473316),(423,11363577191111095255069),(424,250085953230197249214081400857),(426,484580203336479633740105084101842656444420),(437,240186663971797407479105822745),(444,90673421260580225223573545),(449,26296534919090384597655577),(450,11363460090922572947476),(471,136901479833696),(472,119311173222599),(481,139103590424620),(482,139100905971756),(491,25390246441303525124358148),(493,119861063262405),(503,76473118411316372855619747),(504,11363577188362450542621),(513,7221280614359363798183568682098724),(517,11363649242107526488089),(520,93096623032126378974003241),(523,1031449123533430937),(534,4462657538735940263703161669591090),(538,118761014427744),(540,114912388055181),(546,136354744041577),(549,3542139695506580029456),(551,8375812721243422630089),(552,114912455172192),(553,114912656949345),(557,12886376569),(558,139102516633781),(569,16711753824),(572,933483262886526918860158042132),(586,103367511432038939214929939),(594,129757741392036),(596,12544222867120810532893),(615,119311441764448),(621,119311441272928),(623,9335119975916029411356),(624,9335079440773625299144),(625,119311307448416),(627,119311307055200),(632,119310501748832),(633,136903761535072),(635,136904768659609),(642,16711753814),(648,15827869416879370706970),(657,121510733455456),(658,139103053766752),(659,121510732996704),(667,121509793472608),(670,8744788132365078143159),(673,8154442781860312612961),(676,1396163716932083737),(678,693278159549389463959103520788),(679,37783396366882899803652125),(680,84628054184644544429211665),(686,1499200),(687,1121521665835868201),(688,106114751733918),(690,120960775880800),(691,120960239009888),(693,990910679237263456),(715,990910129816936596),(731,139102986444987),(732,1139529467276034144),(735,309516445619311716127276900393),(750,1391648023012311072),(751,139100837740572),(752,36573843362459620236214308),(753,16980328636),(760,13872496525718638207017),(770,299612924714647295176592498724),(782,299612924825269208975067684905),(806,11363757329598631878681),(807,224853215133712),(810,20771378191898561837303293966025039908),(812,3481897),(813,3514653),(814,3547417),(817,109959283810345),(820,215507366297616),(821,75264192578191493346689189),(823,3514697),(825,136904567193764),(828,11363649248705535975465),(832,8117504251668567629920),(833,2048741269480400219812491260272662),(834,3514649),(840,139101174472748),(842,1139547059998621724),(843,3547437),(844,6247281772059056059876542721105940),(846,16980222140),(847,2048704128861812772562900764327944),(848,139103590588621),(849,3547433),(853,3481901),(856,136903694672025),(859,124258908168355),(862,3547445),(863,1391660117573165081),(867,3383611),(868,16711753881),(870,14094360739),(871,215421214094099937019488895001),(873,1031424932129742981),(874,15369650354),(876,12550824068),(877,36573843421020160629440532),(879,139103523274797),(881,170427993726998),(884,1139536063003795501),(885,118761685950665),(887,8560320693827207323829),(888,1121513417486016608),(889,990909029164671124),(893,36573732681995178113146921),(896,125356406538277),(903,125906229436562),(904,767549120522879439253427847172),(906,963880281621602393),(911,270246217768943636),(912,1031448573240443021),(918,75264081834669510554468520),(919,13872496543861586862121),(930,15168323635),(936,139103590523081),(944,124259512311955),(949,29319661241958691689046045),(955,136903627571296),(956,68916889258322026468835528),(957,125907236102308),(961,129757741752521),(968,972888033383817312),(969,257522057164172482776452735012),(973,10201243713),(978,7121262966552128692370),(980,136901345615968),(982,124258908299445),(985,1031444725486919776),(994,16980353120),(996,824258248618221716),(1003,954846692007223385),(1010,1031430430157873305),(1013,120957017260121),(1036,129757943210148),(1037,1139527813981954144),(1040,990909026748538976),(1045,963853891261964377),(1048,3416373),(1051,3449141),(1056,118211795402848),(1057,3416405),(1058,1116976276981882953),(1059,1062975420436734133),(1060,16980353237),(1062,3481957),(1064,130307430383661),(1066,16624242828372074685399044),(1068,3383607),(1070,12544240881519320178708),(1071,136904768413877),(1074,136903493345433),(1076,3514709),(1079,11363649245956488470569),(1082,11363757354887399489581),(1085,1387141124380270633),(1086,7896107249999589056584),(1087,990910679572750483),(1088,250090185208498722006635028500),(1090,2531609),(1096,14500537022695069630468),(1100,16711983288),(1101,12544231877068844466196),(1103,16980287676),(1105,8560320693827207323812),(1108,3911115109377417396240),(1112,9335029899526711738549),(1116,16711983320),(1117,136903694672053),(1122,36573843380488864300179485),(1134,170427993727014),(1137,990912329042010260),(1140,3416421),(1145,968391031363395737),(1150,3088681),(1165,1581200),(1173,139102516633757),(1179,136902688120985),(1181,1607818055877279780),(1182,3210116307782828728345),(1188,8560320698775009304709),(1189,124259244089522),(1190,125908377215140),(1191,1139531116543770772),(1194,11363757329598632009764),(1195,3383639),(1207,11437512782895236112425),(1212,1396163716932059161),(1214,136903627645081),(1218,102762421346442267177951261),(1228,136903493427353),(1234,11363649243207575085076),(1241,69218973125745250625945748),(1242,139102919499930),(1243,1387141124380139545),(1249,7220795340956863731536012347850756),(1252,564565343267803087557919940633),(1258,84628054391824420939399176),(1261,12885926009),(1264,12953460905),(1267,139102515462172),(1268,299614134341569300789794873380),(1272,139103792046285),(1273,107598235323379625314517013),(1289,16711868617),(1300,136905037226148),(1305,16711590057),(1307,13134563722822712401961),(1308,139104127590618),(1312,102266795630643),(1316,136904768495799),(1325,614076294861681134167680811156),(1336,139104127500388),(1338,89464348029139843910148101),(1339,767558489697981452629196275716),(1345,3726688208735562776580),(1346,11437512782895235981337),(1348,13134568228071808999492),(1350,124259512262803),(1352,1499194),(1357,8560307172580884021410),(1361,84628054184646193965113349),(1363,76472970796833586428920008),(1367,136903627808966),(1368,990912328639078547),(1384,250093207596888775321025060889),(1386,117112149655684),(1392,16711852233),(1395,84628386370166254490329113),(1398,990910679707459780),(1407,6937351642939786918200585111257110),(1413,16711688361),(1416,107598382910851808959569961),(1419,36573991008492346287743012),(1421,11363649242107258019859),(1423,36573843362459620370456612),(1430,954846687443263509),(1432,16912228417),(1437,138551418126390),(1447,16980476117),(1454,139104127500332),(1455,139104060399829),(1468,113944653095951862283403284),(1471,8449599694786998206597),(1479,125357748199465),(1481,125908712857797),(1485,1531968),(1488,139104060186811),(1493,8412670170687277965337),(1501,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2375985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x70c06a84730ff5 0xed403183371522 0x19c1158105059e 0x34c0e18033100e) (w 0x44c09e40d58c6e 0x208c1da81cd091a 0x35401988070c6e 0xf413940d581a6)) (q (w 0x2e4c1ed881d0ff6 0x4461e48033100e 0x6d4214843b026d 0xb3c1da81c3039a) (w 0x8ac0198807020a 0x209406a80d300ce 0x65206ac8250c6e 0xa440d887870bba))) (q (q (w 0x34c03380d50192 0x157c4114113832e 0x201c0d88a71001a 0x35406482910066) (w 0x39c2e080d300ce 0x18a40a580d50192 0x35449587e10a7e 0x360898033100e)) (q (w 0x1b3c4a7853d0fb1 0x134c1538811013e 0x1d408d87fb094e 0x3451c882308c6) (w 0x6c449586290fc2 0x34c03380c90522 0x354089853f032e 0x6aa006c033100e)))) (q (q (q (w 0x1d4c11e837903ba 0x18ec32c86ab109a 0xbd40cc81950d72 0x18c30683370b42) (w 0xb3c40e8823039a 0x187c11581050362 0x19c064829103c6 0x345a785c1076a)) (q (w 0x34c06a8033100e 0x1a840de842880eb 0x8ac06a800d00ea 0xcc40380d300ce) (w 0x3616783b5020a 0x2d7c08d84ed0ed9 0x1db419a8299001a 0x343b64067801a))) (q (q (w 0x1d427988b880eb 0x32616781a0813f 0x19e0338b31013d 0x18a204fc4170181) (w 0x1f421c40c196ba 0x34e26687fa80fb 0x1c0206ac0051045 0x5c2224113802e)) (q (w 0x4762bb81788237 0x1252092c1b10249 0x15c407841378bfe 0x4f65d580be81e3) (w 0x2020bcca33045d 0x17fc0c040818bfe 0x61e0d887928303 0x3ca0cac3710b7d))))) (q (q (q (q (w 0x12e404940f3896e 0x15630180548127 0x1e1a04dc0050135 0x15043c341418282) (w 0x31606287868333 0x1e1a0d0c38b0f0d 0xe1c3c341ab8732 0x6a60d48786836b)) (q (w 0x1e1a0d6c1ad0f0d 0x149c3c3406180c2 0x6fe29b8786837b 0x1e1a0cfc19f0f0d) (w 0x5943c3407b80f6 0x58e0b1878682cb 0x1920a2c14b0289 0x52c2a140658296))) (q (q (w 0x1160a580448387 0x1b203ec07d02d5 0x1b62b28087033e 0x1de20a5c4510115) (w 0x2bfa00fc461003e 0x42a0cfc85912ae 0x2752072c50d01ca 0x42c24641c5896e)) (q (w 0x148c47141cf8196 0x74e0f4865483a3 0x7560f4893b1621 0x520edc0cb0b2d) (w 0x563a187390d7a 0x77619781a9078d 0x26ca0f2c5750d6d 0x5aa0f9c4e701a2)))) (q (q (q (w 0x42c01f4025804a 0x1822017c0d7005e 0x7340e8403f801e 0xa1447e817c83a3) (w 0x22440c417d807a 0x7f600687c683ef 0x24a100c3c50c59 0x1f743ff88150b46)) (q (w 0x18d431c881d099e 0xaa44118033100e 0x2dfc2fb8bbb0576 0x2413386f307c6) (w 0xcc40382bf0582 0x7f410081fd000a 0x18dc0e688228403 0x242fb8bbb0c6a))) (q (q (w 0x201c0fe82bf0582 0x214431442078066 0x1bcc1f48b7f104a 0xafc160800904ce) (w 0x81c019880703fa 0x212440342018402 0x69c59882010066 0x8061008033100e)) (q (w 0x10a2103c4d1089d 0x18b434e820982ee 0x40420a8566841f 0x21040d7884909c2) (w 0x39c0e1421188c2 0xf1c01b891a8387 0x3342718024842b 0x9606b802f0216)))))) (q (q (q (q (q (w 0x1592017c525025d 0x4be0e680cd8216 0xc40d483330429 0x85e2cd81ae8353) (w 0x34c41887390e5d 0x144210ec00f0c9a 0x21540ba86e302e2 0x11ec05e80a91386)) (q (w 0x61c31185eb010a 0x2e3c1e6803b1622 0x21a435988590ff6 0x213405186590d76) (w 0x1d3416781130d72 0x207405f886f106e 0x332042c6c90362 0x1f62051c4f3023e))) (q (q (w 0x28c40383af010a 0x2e3c05f40858fde 0x21604288228147 0x1f1c066c7a91045) (w 0x18b2042c9db010a 0x61e41280e900f6 0x61a10fc1470ac9 0x170408c4187810a)) (q (w 0xebc1e686290fb2 0x51c41288230ff6 0x6ac31641198362 0x1ea441380e90357) (w 0x47c2b242218f8e 0x88408c84f1028e 0x11cc4114119903a 0x752112cb8f028f)))) (q (q (q (w 0x4542e087e1055a 0x73c1e48825169e 0x89408c880709ce 0x21411081b1103a) (w 0x4ec31441198fde 0x1e7c07484f30ad6 0x47c0c381190f42 0xcf42f04119810a)) (q (w 0x16941e684c10be2 0x13c3f9411f83d2 0x116a042c119010a 0x46404280e90356) (w 0x46603a87c6810b 0x61e3f7813b81aa 0x3a43b681ab03f9 0x276c04281868357))) (q (q (w 0x1e6c40389e7104a 0x6a0c3c0850fde 0x1bc43ec401b88de 0x44424641b19046) (w 0x1db414f81cd03a2 0x6c403810b01ae 0x1fbc03a87c7030e 0x1fbc0d58825010a)) (q (w 0x5640be401b810a 0x6c05f40758522 0x2160aa85648037 0x11e435e85c10d31) (w 0x7a42d2812d0e86 0x2ec42e87fa8223 0x7a41a786bb10d2 0x1f1c40e8811028e))))) (q (q (q (q (w 0xd3a0aac7ef0036 0x5840aa415983d2 0x226c2c04155900e 0x20745c787fb079a) (w 0x1ae4434884d08e6 0x2ec0ac88230d76 0x147c40e87c703d2 0x2120bec8070c6a)) (q (w 0x16042f5847b0a1a 0x21a405d84db079a 0x1ae442681e90d76 0x1f14042418782b2) (w 0x1f1c26d81870ffe 0x6c40e8225028e 0x5540be81610fde 0x33440387ef0036))) (q (q (w 0x1fbc403879b02c2 0x4dc2008498828f 0x1c6c04781350a96 0x193c053845f01da) (w 0x5cc11e821b006a 0x255c15581e9001e 0x10342488408806b 0x6458884310896)) (q (w 0x1c4411883d1016e 0xd414788dd0dc6 0x196435d866f0076 0xaac04086b9109a) (w 0x7a409286b310b2 0x6457087fa8033 0x37c37140199046 0x216400c88111082)))) (q (q (q (w 0x1f642d081250d66 0x7a441188650c1a 0x207406684e70f8e 0x18d40a387ef0036) (w 0x212404240198fde 0x51c00c84e7104a 0xd63f7813b0033 0x11cc3fd803d0d3d)) (q (w 0x208c148818d06da 0x6440e876d006a 0x1fbc31a801b0fde 0x26c1e28826806b) (w 0xc0c409403b800a 0x212422e87e10706 0x20614888270fb6 0x8443f083831021))) (q (q (w 0x18340d8882508ba 0xec1488081039a 0x46401a876d0402 0x1fbc0a380190036) (w 0xec37888228077 0x1fbc00c81470232 0x26c1e2804e8077 0x2042027c76d0402)) (q (w 0x1f643f083830606 0xa44412884908ba 0x51c08c804f0eda 0x6c3f78019006a) (w 0x10c08c404f8076 0x6401a87ef028e 0x16140c183d68087 0x23a455180a10806))))))) (q (q (q (q (q (q (w 0x1d0c39c865d0d2e 0x17ec25c86090e6e 0x16940c6881100ea 0x1d61b4829103ce) (w 0x133c00f82070f59 0x1704073807508c2 0x212422e8b4f0fc2 0x2074237876d104a)) (q (w 0xd401d804f0086 0x1fbc0a380190232 0x6600b80bf0036 0x208a00dc5c31511) (w 0x7e3b680190352 0x1b043ca883110dd 0x74a01ac549127a 0x534282403b8252))) (q (q (w 0xd6c411813d100e 0x1f1c00c83a70fc2 0x2a144b780728087 0x216434280eb095e) (w 0x284c35986bb102a 0xa5405a87ff134a 0x10c3d088271016 0x1f1c00783a70fc2)) (q (w 0x7c00c83b5103a 0x7c43c7401f81aa 0x6400f83048087 0x64083812e803f) (w 0x640838820809f 0xce410a40738216 0xc4012804f00e6 0xea4012c019020e)))) (q (q (q (w 0x75200fc019003e 0x1d6c3b28763079a 0xdc401d404f8556 0x13c27980bf0b96) (w 0xdc400c81070146 0xee40e85cb0f8e 0xec3b689370031 0x4c201dc01f104a)) (q (w 0x12bc063814f02ea 0x284c408818108b2 0x1acc42c837103da 0x1ae442686bb10d2) (w 0x13e05a82ab10ea 0x13c50989790f2d 0xaac43a86b310b2 0x4f4403881d003e))) (q (q (w 0x87a00fc7c70076 0x1e8414a87ff00ba 0x64083803b003e 0xc1401088230f8e) (w 0x64083812f0032 0x784403401f9046 0x1f1c00c83b50eda 0x284c0b388108077)) (q (w 0x21a401d813d100e 0xdcc40e886f0d76 0x64182879d0f8e 0x25f444088148077) (w 0x24dc00c881d0ffe 0x1dc41d387e106b2 0x13e00f80bb0032 0x1f8450986bf1029))))) (q (q (q (q (w 0x13c02b83a70ffe 0x1e8400c881d134a 0x202c59d801f0176 0x1f1c00f80190076) (w 0x1db201dc8230042 0x2042027c0191332 0x13c3fd80f3042e 0x6412581390f8e)) (q (w 0x2e43ec8ae1103a 0x4042b2404f8032 0x13c05f40739082 0x7e411803b003e) (w 0x1ca01dc4cf00e5 0x1b2027c4cf034e 0x50c030816b0242 0x246c04c83c70672))) (q (q (w 0x41c17a86030756 0xbd4012801f0062 0x7c01280010032 0x1144340402585ea) (w 0x97c008801a80c3 0x215414d86a702e6 0x4cc0b881c100d2 0xd0c46e86e312de)) (q (w 0x1b1c32c884d068a 0x1acc35c861910b2 0xdcc15580ff0fc2 0xe9c48d806f0f8e) (w 0x462d285fd076a 0x7a00dc1a70ac9 0x207401280190022 0x3d43b64011817e)))) (q (q (q (w 0x4641280190022 0x28dc0b884ff1151 0xd14215896f0dc6 0x75442c86c7109a) (w 0x1acc35c86210fc2 0xaac4aa819506e2 0x1bea012c1e70b96 0x6541b8850d0fd6)) (q (w 0x440e87c70b4a 0x6a034c019036e 0x1a42738019036e 0x2fc008876d003e) (w 0xc1400c4011904a 0x1e4406940118022 0x43e34069894e 0xa6c53a8a7680db))) (q (q (w 0x1f841598a8512de 0x1cdc3a188590d46 0xed42fe80690c12 0x246c03783a70b4a) (w 0xea440e80190fb2 0x2fc008801f0032 0x133c072808680e7 0x1f1c40887390002)) (q (w 0x17f401280930c12 0x172c58b806f0fb2 0x246c03481e70b4a 0x6440e83a70752) (w 0x2fc0398011003e 0x37c420880a804b 0x29dc17e81eb0056 0x205442c884311d2)))))) (q (q (q (q (q (w 0x182404987370e72 0x1f8c03780690566 0x17f42d283a71236 0x1e8440e80190fba) (w 0xea4008801f004a 0x66a008c0170032 0x7e00c80110776 0x14340a8816d00b5)) (q (w 0x1144045856b00a6 0x129c3fb896f008e 0x1b6c38f88590cb6 0x2ec35986bb0bc2) (w 0x1f0c07f81e906b2 0x4fc082806f0f2e 0x46a012c7e10566 0x10d4214402b8c06))) (q (q (w 0x1ee2017c02f09b6 0x11e0a987cb06ae 0x1f1a029c0f71741 0x18243a186bd136e) (w 0xf1c36f803680b7 0x4448d81b9003e 0x10c3e840378032 0x1db402e89c9006a)) (q (w 0x18c3bb81ef0c22 0xdc1a6801f103a 0x1f1c41180190752 0x640088037071a) (w 0x9446287c6806b 0x11c3b6850d100e 0x178408f887c804b 0x9403088070f8e)))) (q (q (q (w 0x1db41a683b503ce 0x1f8434880470566 0x2fc1bd838d0472 0x40c041812a804b) (w 0x139c424881b0ad6 0x1db4017876d004a 0x94034805a804b 0xef401a802b027e)) (q (w 0xea41d5891b077e 0xe3411c87e1003e 0x4400c803706f6 0x2cc4008c017103a) (w 0x5240b140198fde 0x2de401f401f8916 0x9625e80bb0a32 0xbe00c807b0bbd))) (q (q (w 0x1fec3b686c91045 0x56435d8869130a 0x207431c87c7005e 0x352017c7ef0022) (w 0x4401780358c72 0x12c3ae402f8fde 0x13b45708aa6806f 0x2d74411884908c6)) (q (w 0x11e00c8807169e 0xdc02386390021 0x6401788070fde 0xbe3f78011006a) (w 0xd641180c90fb1 0x2c201bc6270dbd 0x208c35884a709ea 0x18ac0da87e10cf2))))) (q (q (q (q (w 0x79c2868035006e 0x443f7802f0eda 0xde4038019103a 0x1fea01ac0350021) (w 0xc84364860f024e 0x1ae442680351046 0x17040da87e10cf2 0x1db401b86290c5a)) (q (w 0x6440e87ef005e 0x25a01ac7c7100e 0x13b4246860d0792 0x19e435c884d1046) (w 0x45431487e10b82 0x1db401a88490196 0x207401780190f8e 0x1fbc00886390fde))) (q (q (w 0xa442ee8158806b 0x90201bc3690322 0xa4443287d90bba 0x201c3b6882306d2) (w 0x64440e87c7006e 0x4401a86390022 0x18b2017c7ef005e 0xd634e862b0386)) (q (w 0x44017861f0165 0xc4441140378032 0x18e43b6802f006e 0xa0a017c0110fde) (w 0x2044557894b0b32 0x1fec264868301d6 0x65c100881d15c2 0x2940f382910022)))) (q (q (q (w 0xde40e800d0f8e 0x22c43fd83510fc1 0x1f6445d831709d2 0x2940088197006e) (w 0x208c40e800d0f8e 0x643f78033100e 0x8c0084019805e 0x137c31640198032)) (q (w 0x2fa017c07b0c56 0x253c21440198032 0x8e44f081dc8067 0x11e02f8824806f) (w 0x1b7a025c0e11045 0x19a202dc0190472 0x6b448d405d9122 0x14a031c3c700c3))) (q (q (w 0x11c411405386f6 0x6202dc05b0022 0x624403405380a6 0xab420886bb10d2) (w 0x184401a837b0fc2 0x4440e83331332 0x6402d80bf0f8e 0x12a440840359046)) (q (w 0x2b845098869100e 0x36420587fb0d76 0x2fc40e80110eda 0xd441187c700b6) (w 0xd60088823008e 0x1af443d80530fc1 0x2fc25e812d0e86 0x227c403881d0022)))))))) (q (q (q (q (q (q (q (w 0x11e01a80190472 0x7541e4884915d9 0x1fec47987d90556 0x129c25884c71022) (w 0x17045a7405393d2 0x2fc012880700a6 0xac40e81ed0022 0x14e023836f006a)) (q (w 0x9414680d90029 0xdbc02980bf0eda 0xd4008802b008e 0x5640e81ed001e) (w 0x5401a80e10021 0x1ba441240158f8e 0x208a00ac0150032 0x4400a802b80be))) (q (q (w 0xd43198014806b 0xcc403140158022 0x18b403c8695006b 0xd2017c031005e) (w 0xc43d0882700f2 0xbe00c8015005e 0x5400c80310bbd 0x1ffc5098814806b)) (q (w 0x6a43b8805715a2 0xd4413880b1676 0x4440e87c7005e 0x15fa017c0150032) (w 0x18bc27d85c11506 0x66421440358182 0x11d41e9803502ee 0x210c47480fb13e6)))) (q (q (q (w 0x44439c80bd0152 0x44c3e384bd007e 0x540188011100e 0x6440e80bf0b4a) (w 0x782017c02f104a 0xbc3e38807076a 0x9440340358032 0x2fc2d2801103d2)) (q (w 0xbc01a87c7103a 0xf4c2b68122806b 0x8640ea857f03f2 0x3c46e896f0006) (w 0x1f4a001c35903d2 0xc3af80431426 0x1ae442c86c7109a 0xd641c2830d0d66))) (q (q (w 0x17041d387e11482 0x1a4400888230c56 0x7a41158b2d002a 0x641d48019103a) (w 0xbc3e380bf100e 0x2cb40884003806a 0x207405f87d70f8e 0xc01780350022)) (q (w 0x17b415783548087 0x1a6416b8aa315ce 0x1af432e88e91636 0x7a40c787430e72) (w 0x1f043b28b2d007e 0x1f5c05f85a50086 0x4440e80350006 0x62001c825005e))))) (q (q (q (q (w 0xc412801501fa 0x5600a80d48007 0x5400081c90031 0x18a001c003104a) (w 0x5601883ab0132 0x18cc001802b0021 0x7da001c0030022 0x16bc101859307ce)) (q (w 0x172008c0030ae2 0x154408780ab030a 0x1cdc42c80eb038a 0x6601e87430cba) (w 0x41c0b5819305b5 0xc08580d70342 0xe40c5402b8c66 0x6bc42083f501be))) (q (q (w 0x21644b780191022 0x17f4397803d0e6e 0x1f6433187fb0fc2 0x64c06983b5074e) (w 0x1f1c01580030c66 0x1fba00cc823017e 0x18dc3f7402b853e 0x6600c802a805f)) (q (w 0xd629184630629 0x1da00cc0191049 0x17e201cc0030ae2 0x7ec3f28ad505be) (w 0xc940ef81f3041a 0x1f1c00c85710eda 0x66412802b0006 0xf84001403f8752)))) (q (q (q (w 0x11e10180028087 0xa029c5950005 0xfb400140578b1a 0x1761f3800280b7) (w 0xa031c5d10005 0x7ec001404d809a 0x1be106800280d3 0xa039c1f50005)) (q (w 0x164c00140758b12 0x1e64a4800280ef 0xa03dc3ef0005 0x84c00140818e42) (w 0x2165c980028107 0xa043c20b0005 0x104001408b9146 0x23e06180028083))) (q (q (w 0xa049c3010005 0x19cc00140978e1e 0x26e3bd80028133 0xa050c5ab0005) (w 0x253400140a39452 0x29e2d68002814b 0xa054c9f10005 0x129400140ab8ae2)) (q (w 0x2ce2d780028163 0xa05ac72d0005 0x1d4400140b79132 0x2ee36980028173) (w 0xa05ec2050005 0x1bbc00140c1866a 0x31e3d980028187 0xa064c8470005)))))) (q (q (q (q (q (w 0x1b5400140cb8f06 0x3560718002819b 0xa06cc0f10005 0x42400140df82f2) (w 0x4e009800281c7 0xa06dc0db0005 0x5a400140e58786 0x3b612e800281cf)) (q (w 0xa078c1ff0005 0x3e400140298052 0x27e04f800281e7 0xa057c0af0005) (w 0x15400140f582f6 0x19e033800280ab 0xa07bcb7f0005 0xa6400140f9823a))) (q (q (w 0xe185800281f7 0x3d406c80fd95aa 0x119404b40d9814e 0x35c0ce87ad14b6) (w 0x13402940f58156 0xd4026c0850852 0xaec05580e7005e 0x1fc035801e805f)) (q (w 0x7e02d802d00a2 0x24c00f808101a9 0x2ac06b810b01b2 0x119456a809700b6) (w 0x35c04980f50006 0xbc41d68044803f 0x3f200fc01f0576 0xbc319801f00de)))) (q (q (q (w 0x5ba00fc82304ce 0xeb402c402d8156 0x89c055806903ae 0xb4034804d0576) (w 0x3f200fc01f0156 0x34405d87c900d2 0x1f1c01f8825003e 0x3cc00440198032)) (q (w 0xb602e8088803f 0x19ac00280990146 0x28405580050022 0x643e380a110be) (w 0x5040308164800b 0x4c042803102be 0x8743b64011818a 0x4e05f87d90ff6))) (q (q (w 0x1da00cc6630f39 0x2cc05580b1005a 0x34c4228762805b 0xbe253882b0dd6) (w 0x2ac047808500ad 0x1dbc00687f0807f 0x167c1118008808b 0xff405980790022)) (q (w 0x42c00a803b0672 0x512008c0a50156 0x4c008404d813a 0xb3c22d80a5059e) (w 0x2fa008c1df000a 0xec38a8b1f03c6 0x4c00c83710216 0x77c002802d0077))))) (q (q (q (q (w 0x1f644118011014a 0x29c063803e8023 0x116c0098014805b 0x22140e24013859e) (w 0x13c056864d1026 0x1143cf8015007a 0xce4009876f0ffa 0x3c401687d9059e)) (q (w 0x4e00881df000a 0x41c2b584511235 0x2c7a016c4e30216 0x12e4075819f0a9a) (w 0x2fc3b68811015a 0x71c1fa802d001e 0x216405580a7022e 0x5c35d86850d66))) (q (q (w 0xec1b881d912aa 0x1f1a007c9db002e 0x1f62016c7ef00ce 0x4c0ef8011001e) (w 0x3e411861f000a 0x18c400484830121 0x4607683c5015e 0x1f1c08682ab0c39)) (q (w 0x3c4124013817e 0x36c00880288077 0x39422d401181da 0x252014c0ab0022) (w 0x9c0e582e30db2 0x3e4231894f019a 0x9e02180cb014a 0x8c01ec1c90f8d)))) (q (q (q (w 0x8c16780128047 0x9c3ec80170032 0xa4017800f08de 0x118c546801e8027) (w 0x1e4023809b010a 0xd200fc0ab0166 0xf407c87ef0402 0x132011cb4f0156)) (q (w 0x10a401a89b502fe 0x343f785b70472 0x227c5a780630046 0xec00988490eda) (w 0x3e411800f0156 0x1ef2001c0c90005 0x118c0b780cd0402 0xea400740138852))) (q (q (w 0x1db4002800d0fde 0x3c00187c6800b 0xc03180128007 0x143b680ab007a) (w 0x342ae4003801e 0xe007876d0006 0x2a6c2cf808b03c9 0x2845244005838e)) (q (w 0x18341418004801b 0x2840558b0b001a 0x3cc54d40058006 0x217c30682830186) (w 0x284002802d003e 0x2a6a001c0ab0006 0x21c00440058156 0x3623187610592))))))) (q (q (q (q (q (w 0x6a007c1a30fb1 0x12c00181b709ce 0x4c01588248027 0x116a00dc0e50027) (w 0x6c41180ab0022 0x6cc48d40118026 0xdc054806508a6 0x7e01e80128037)) (q (w 0x13541bd800d0bc5 0x3600980ab0006 0x512011cb4f0025 0x21fc0ed89b50756) (w 0x8c03184290a52 0x4c00184d5001a 0x2cc03c801a801b 0x4400180ab013e))) (q (q (w 0xed45cd401b8026 0x13ac05c8276804f 0xa600980030086 0x1d42cf81e50009) (w 0x10a42318529085a 0x641fe802300c6 0x7c0868a410052 0x6c013846f0156)) (q (w 0x160098011001a 0x1427381b70b71 0x3da002c0130006 0x1422d400d819e) (w 0x3cc07b8008800b 0x118c2948a8d019a 0x4600180d10156 0x119404b80630071)))) (q (q (q (w 0x214068848b0066 0x1442480030022 0x3400440058026 0x14a436680cd058e) (w 0x1407d800308c6 0x13da002c8230026 0xe00180050142 0x18b2002c239041d)) (q (w 0x3605c82390412 0x12f40f180710bc1 0x341b78807017e 0x92008c2ab0006) (w 0x1440380bf03c6 0x1f1c00b80110032 0x3840728003027e 0xc00040118fb2))) (q (q (w 0xc0b040118022 0x4641180110027 0x1b200dc12100f9 0x41c2b2401f8006) (w 0x6f40df84288047 0x159c278801a804b 0x5419c80250046 0x5600881070062)) (q (w 0x17840c0808d0ed9 0x216408b8811095a 0x3bc3ec800f0d66 0x201c0ae80bf03c6) (w 0xed400180ab06e2 0x3e41280a7020e 0x78c3ec86050ff5 0x641b88807017e))))) (q (q (q (q (w 0x3741d387e28033 0x1e8415584c10376 0x6440587dd0ffe 0xc0088015001e) (w 0x3e009801f002e 0x45a009c003100d 0x20442f887fb014e 0x216439c80ab017e)) (q (w 0xfc42a786b31062 0x1f6400983730556 0x44007801f104a 0xbda000c0030002) (w 0x20c0ad400f81d2 0xdbc0ab40158f72 0x1b405f87fb0556 0x66039807a802f))) (q (q (w 0x2f403280490295 0x11ac55880cc8037 0x18b41dd80410012 0x6c00c84290a4a) (w 0x6941d5891b0ac2 0xc05580b30152 0x10a2004c00f01ca 0x246c0dc8451063a)) (q (w 0x6600880010172 0x39400180170025 0x641d38015001e 0x400180e50012) (w 0x2c00181610022 0x208c00880030002 0x208c00181610752 0x26412805f0003)))) (q (q (q (w 0xb40048b0b01c5 0xc01080010006 0x284524802c8013 0x2442f80090002) (w 0x37a004c0010142 0x2e000802d0006 0x1e543e881e306d5 0x38c06087651002)) (q (w 0x341b78a130006 0x1f1c0728b0b0636 0x400480b7064e 0x1d9c155876a801f) (w 0x284c00780550ebe 0xc6c07180c1001a 0x1f1c07280031616 0x400480b7064e))) (q (q (w 0x160028008801b 0xf2404c80070f49 0xb5435d886908fa 0x141b78b2d0a32) (w 0xec400980cd0e8a 0x1f1c253800d016a 0xc9c30680e301ca 0x2ac58580b70636)) (q (w 0x400480c10142 0x187c00e40058006 0xc01688070016 0x48001000a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h56 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2375985 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4132,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z904,Z1827,(R (R Z3024 u51 51) u63 63)⟩,⟨(R u71 Z366 71),Z1128,Z2156,Z3434⟩,⟨(R Z544 u67 67),(R (R Z1366 u28 28) u31 31),(R u37 Z2291 37),Z3713⟩,⟨(R u95 (R u71 Z748 71) 95),Z1533,(R Z2565 u58 58),Z3972⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4156,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1870,(R u64 Z3161 64)⟩,⟨Z441,Z1222,(R Z2220 u123 123),Z3512⟩,⟨Z588,Z1430,Z2353,Z3776⟩,⟨Z790,Z1551,Z2647,Z3997⟩⟩,⟨⟨Z179,(R Z995 u28 28),(R u101 Z1939 101),Z3317⟩,⟨Z470,(R u121 Z1271 121),Z2237,Z3574⟩,⟨Z632,(R Z1468 u31 31),Z2375,Z3863⟩,⟨(R u1 Z823 1),(R u95 Z1637 95),Z2753,Z4025⟩⟩,⟨⟨Z287,Z1054,(R u121 Z2093 121),Z3372⟩,⟨Z494,Z1320,Z2259,Z3644⟩,⟨Z699,Z1510,Z2476,Z3945⟩,⟨Z873,Z1752,(R u57 Z2921 57),(R (R Z4061 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4137,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z908,Z1841,(R (R Z3076 u28 28) u58 58)⟩,⟨(R u71 Z370 71),Z1182,(R Z2167 u122 122),Z3443⟩,⟨Z557,(R u95 Z1373 95),(R u101 Z2320 101),Z3722⟩,⟨Z765,Z1537,Z2579,Z3977⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z964 u67 67) u87 87),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z450,Z1235,Z2224,Z3528⟩,⟨Z596,Z1434,Z2361,Z3783⟩,⟨Z796,(R u127 (R u95 Z1586 95) 127),Z2667,Z4002⟩⟩,⟨⟨Z186,Z1017,Z2029,Z3322⟩,⟨Z478,(R u121 Z1279 121),Z2241,Z3591⟩,⟨(R Z651 u69 69),(R u95 Z1476 95),Z2389,Z3874⟩,⟨(R u65 Z843 65),Z1712,Z2770,Z4032⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1076,(R u121 Z2106 121),Z3384⟩,⟨Z500,Z1331,Z2263,Z3658⟩,⟨Z703,Z1514,(R (R Z2486 u111 111) u128 128),Z3953⟩,⟨Z879,Z1756,(R u57 Z2925 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4143 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z913,Z1846,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u65 Z415 65),Z1193,Z2179,Z3469⟩,⟨(R Z572 u28 28),(R Z1391 u123 123),Z2335,Z3745⟩,⟨Z774,Z1541,Z2590,Z3984⟩⟩,⟨⟨Z155,Z976,(R u37 Z1915 37),(R (R Z3209 u122 122) u125 125)⟩,⟨Z454,(R u57 Z1245 57),Z2229,Z3550⟩,⟨Z602,Z1438,Z2367,Z3841⟩,⟨Z800,(R u127 (R u95 Z1598 95) 127),(R u115 Z2681 115),Z4010⟩⟩,⟨⟨(R Z192 u67 67),Z1021,Z2055,Z3330⟩,⟨Z482,(R Z1309 u28 28),Z2251,Z3615⟩,⟨Z678,Z1502,(R u64 Z2438 64),Z3881⟩,⟨(R u65 Z851 65),Z1728,Z2796,Z4041⟩⟩,⟨⟨(R u7 Z335 7),Z1106,Z2126,Z3390⟩,⟨(R Z515 u3 3),(R Z1339 u122 122),Z2267,Z3666⟩,⟨(R u7 Z716 7),Z1518,(R u121 (R u115 Z2516 115) 121),Z3958⟩,⟨Z891,(R Z1761 u97 97),(R (R u57 Z2929 57) u58 58),Z4076⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z4149 u56 56) u120 120),Z61,Z61⟩,Z919,Z1865,(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),(R Z1205 u56 56),Z2196,Z3501⟩,⟨Z576,Z1425,Z2342,Z3756⟩,⟨Z782,Z1545,(R u115 Z2623 115),Z3992⟩⟩,⟨⟨Z159,Z989,(R u101 Z1935 101),(R u64 Z3283 64)⟩,⟨Z458,(R u57 Z1253 57),Z2233,Z3568⟩,⟨Z615,Z1444,Z2371,Z3859⟩,⟨Z804,(R (R Z1627 u28 28) u31 31),Z2688,Z4017⟩⟩,⟨⟨Z266,Z1028,(R u57 Z2067 57),Z3335⟩,⟨Z486,(R Z1313 u58 58),Z2255,Z3620⟩,⟨Z690,Z1506,(R u64 Z2455 64),Z3939⟩,⟨Z864,(R Z1735 u33 33),(R (R Z2802 u117 117) u120 120),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1120,(R Z2141 u58 58),Z3425⟩,⟨Z529,(R (R Z1362 u28 28) u31 31),Z2271,Z3707⟩,⟨(R u71 Z736 71),Z1529,Z2548,Z3964⟩,⟨Z897,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z1831,Z3052⟩,⟨(R u71 Z367 71),(R u7 Z1132 7),Z2161,Z3436⟩,⟨(R Z545 u67 67),(R u95 Z1368 95),Z2299,Z3715⟩,⟨Z758,Z1534,(R Z2566 u58 58),Z3973⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4162 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u115 Z947 115),(R u37 Z1885 37),(R u64 Z3172 64)⟩,⟨Z443,Z1225,(R (R Z2221 u111 111) u123 123),Z3515⟩,⟨Z593,Z1431,Z2356,Z3778⟩,⟨Z791,(R u95 Z1580 95),Z2661,Z3999⟩⟩,⟨⟨Z181,(R Z996 u28 28),(R u101 Z1941 101),Z3318⟩,⟨Z472,(R u121 Z1274 121),Z2238,Z3578⟩,⟨Z635,(R Z1469 u31 31),Z2377,Z3864⟩,⟨(R u1 Z830 1),Z1643,Z2758,Z4026⟩⟩,⟨⟨Z293,(R (R (R Z1072 u69 69) u87 87) u117 117),(R u121 Z2096 121),Z3375⟩,⟨Z496,Z1322,Z2260,Z3645⟩,⟨Z700,Z1511,(R (R Z2482 u111 111) u128 128),Z3948⟩,⟨Z875,Z1753,(R u57 Z2922 57),Z4063⟩⟩⟩,⟨⟨⟨⟨Z35,Z4138,Z35,Z35⟩,Z909,Z1843,Z3098⟩,⟨Z386,Z1183,(R Z2168 u122 122),Z3445⟩,⟨(R Z569 u28 28),(R u95 Z1378 95),(R (R Z2325 u111 111) u125 125),Z3724⟩,⟨Z769,Z1538,Z2586,Z3978⟩⟩,⟨⟨(R u65 Z71 65),Z970,(R u37 Z1910 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z451,(R u57 Z1239 57),Z2225,Z3531⟩,⟨Z597,Z1435,Z2362,Z3823⟩,⟨Z797,(R u127 (R u95 Z1589 95) 127),(R u115 Z2675 115),Z4005⟩⟩,⟨⟨Z187,Z1018,(R (R Z2035 u39 39) u56 56),Z3324⟩,⟨Z479,(R u121 Z1280 121),Z2242,Z3596⟩,⟨Z652,(R Z1498 u125 125),(R (R Z2406 u39 39) u63 63),Z3875⟩,⟨(R u65 Z845 65),Z1723,Z2771,Z4034⟩⟩,⟨⟨(R u71 Z320 71),Z1098,(R u121 Z2109 121),Z3385⟩,⟨Z503,(R Z1336 u122 122),Z2264,Z3661⟩,⟨Z704,Z1515,(R Z2487 u128 128),Z3954⟩,⟨Z880,Z1757,(R u57 Z2926 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4144,(R u1 Z42 1),(R u1 Z42 1)⟩,Z914,Z1849,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z418 65),Z1194,Z2191,Z3472⟩,⟨Z573,Z1422,Z2336,Z3746⟩,⟨Z775,Z1542,(R Z2591 u122 122),Z3987⟩⟩,⟨⟨Z156,Z977,(R u101 Z1932 101),(R u64 Z3276 64)⟩,⟨Z455,(R u57 Z1248 57),Z2230,Z3563⟩,⟨Z605,Z1439,Z2368,Z3853⟩,⟨Z801,(R u95 (R Z1600 u87 87) 95),(R u115 Z2682 115),Z4011⟩⟩,⟨⟨Z247,Z1022,(R (R Z2058 u103 103) u120 120),Z3331⟩,⟨Z483,(R (R Z1310 u28 28) u58 58),Z2252,Z3616⟩,⟨Z679,Z1503,Z2439,Z3889⟩,⟨(R u65 Z854 65),Z1729,Z2797,Z4042⟩⟩,⟨⟨(R u7 Z339 7),Z1109,Z2135,Z3401⟩,⟨(R Z519 u3 3),(R Z1340 u122 122),Z2268,Z3668⟩,⟨(R u7 Z720 7),Z1519,(R u121 Z2523 121),Z3960⟩,⟨Z892,(R Z1762 u97 97),(R u121 Z2942 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1866,(R u57 Z3123 57)⟩,⟨(R u65 Z427 65),(R Z1206 u56 56),Z2198,Z3508⟩,⟨Z581,Z1427,Z2345,Z3757⟩,⟨Z783,Z1546,(R u119 (R u115 Z2626 115) 119),Z3993⟩⟩,⟨⟨Z160,(R Z991 u28 28),(R u101 Z1936 101),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨Z459,(R u121 Z1265 121),Z2234,Z3569⟩,⟨(R Z621 u5 5),Z1445,Z2372,Z3860⟩,⟨Z807,(R u95 Z1633 95),Z2689,Z4018⟩⟩,⟨⟨Z267,Z1032,(R u57 Z2070 57),Z3337⟩,⟨Z487,(R (R Z1314 u28 28) u58 58),Z2256,Z3632⟩,⟨Z691,Z1507,Z2457,Z3940⟩,⟨Z865,Z1749,(R (R Z2803 u117 117) u120 120),Z4047⟩⟩,⟨⟨(R u71 Z361 71),Z1123,(R Z2142 u58 58),Z3427⟩,⟨Z535,(R (R Z1363 u28 28) u31 31),Z2276,Z3708⟩,⟨(R u95 (R u71 Z739 71) 95),Z1530,Z2553,Z3965⟩,⟨Z899,(R u115 Z1799 115),(R u57 Z3002 57),(R (R Z4110 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1834,(R u64 Z3057 64)⟩,⟨(R u71 Z368 71),(R u7 Z1135 7),(R Z2164 u122 122),Z3437⟩,⟨Z546,Z1369,(R u101 Z2307 101),Z3716⟩,⟨Z759,Z1535,(R Z2567 u58 58),Z3974⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4163 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 Z952 115),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3183 u58 58)⟩,⟨Z444,(R (R Z1232 u87 87) u120 120),(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨Z594,Z1432,Z2358,Z3780⟩,⟨Z794,(R u95 Z1582 95),Z2662,Z4000⟩⟩,⟨⟨Z184,Z998,Z1957,Z3319⟩,⟨Z473,(R u121 Z1276 121),Z2239,Z3579⟩,⟨(R Z646 u69 69),(R Z1470 u31 31),Z2378,Z3866⟩,⟨Z833,Z1644,Z2760,Z4028⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1073 u69 69) u87 87) u117 117),(R u121 Z2100 121),Z3380⟩,⟨Z497,Z1325,Z2261,Z3651⟩,⟨Z701,Z1512,(R (R Z2484 u111 111) u128 128),Z3951⟩,⟨Z876,Z1754,(R u57 Z2923 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,Z910,Z1844,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u1 Z398 1),Z1184,(R Z2169 u122 122),Z3446⟩,⟨(R Z570 u28 28),(R u95 Z1379 95),Z2329,Z3733⟩,⟨Z770,Z1539,(R Z2588 u122 122),Z3980⟩⟩,⟨⟨Z87,Z973,(R u37 Z1911 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z452,(R u57 Z1242 57),Z2226,Z3534⟩,⟨Z598,Z1436,Z2365,Z3830⟩,⟨Z798,(R u127 (R u95 Z1592 95) 127),(R u115 Z2676 115),Z4008⟩⟩,⟨⟨(R Z189 u67 67),Z1019,Z2048,Z3327⟩,⟨Z480,Z1282,Z2243,Z3613⟩,⟨Z667,Z1500,(R (R Z2408 u39 39) u63 63),Z3876⟩,⟨(R u65 Z847 65),Z1726,Z2772,Z4035⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z1101,(R Z2112 u97 97),Z3386⟩,⟨Z509,(R Z1337 u122 122),Z2265,Z3663⟩,⟨(R u7 Z710 7),Z1516,(R u57 Z2493 57),(R (R Z3956 u56 56) u120 120)⟩,⟨Z882,Z1758,(R u57 Z2927 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4145,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,Z1850,(R (R Z3104 u122 122) u128 128)⟩,⟨(R u65 Z421 65),Z1196,Z2193,Z3473⟩,⟨Z574,Z1423,Z2340,Z3750⟩,⟨Z776,Z1543,(R Z2592 u122 122),Z3990⟩⟩,⟨⟨Z157,Z980,(R u101 Z1933 101),(R u64 Z3277 64)⟩,⟨Z456,(R u57 Z1250 57),Z2231,Z3564⟩,⟨Z606,Z1440,Z2369,Z3854⟩,⟨Z802,Z1606,(R u115 Z2683 115),(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨Z261,Z1023,(R (R Z2060 u103 103) u120 120),Z3333⟩,⟨Z484,(R (R Z1311 u28 28) u58 58),Z2253,Z3618⟩,⟨Z681,Z1504,(R u64 Z2451 64),Z3890⟩,⟨(R u65 Z856 65),Z1732,Z2798,Z4043⟩⟩,⟨⟨(R u7 Z340 7),Z1112,(R Z2138 u58 58),Z3408⟩,⟨Z520,Z1341,Z2269,Z3670⟩,⟨(R u7 Z723 7),Z1520,(R u121 (R u115 Z2529 115) 121),Z3961⟩,⟨Z894,Z1765,(R u121 Z2943 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4154 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z928,Z1868,(R u57 Z3124 57)⟩,⟨(R u65 Z430 65),Z1219,(R (R Z2217 u111 111) u123 123),Z3509⟩,⟨Z583,Z1428,Z2346,Z3759⟩,⟨Z787,Z1547,(R u119 (R u115 Z2632 115) 119),(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R Z992 u28 28),(R u101 Z1937 101),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨Z460,(R u121 Z1268 121),Z2235,Z3570⟩,⟨Z629,Z1446,Z2373,Z3861⟩,⟨Z810,(R u95 Z1634 95),Z2693,Z4019⟩⟩,⟨⟨(R Z269 u5 5),Z1038,(R u57 Z2074 57),Z3339⟩,⟨Z488,Z1317,Z2257,Z3635⟩,⟨Z697,Z1508,Z2472,Z3942⟩,⟨Z868,Z1750,(R u57 Z2919 57),Z4048⟩⟩,⟨⟨(R u71 Z364 71),Z1126,(R Z2143 u58 58),Z3432⟩,⟨(R Z540 u67 67),(R (R Z1364 u28 28) u31 31),(R u37 Z2278 37),Z3710⟩,⟨(R u71 Z742 71),Z1531,(R Z2562 u58 58),Z3968⟩,⟨Z901,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3003 57),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,Z1840,(R u64 Z3058 64)⟩,⟨(R u71 Z369 71),(R u7 Z1141 7),(R Z2166 u122 122),Z3439⟩,⟨Z547,(R u95 Z1372 95),(R u101 Z2311 101),Z3718⟩,⟨Z764,Z1536,Z2573,(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4165,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u115 Z958 115),(R u101 Z1891 101),Z3204⟩,⟨Z446,(R (R Z1233 u87 87) u120 120),Z2223,Z3524⟩,⟨Z595,Z1433,Z2359,Z3782⟩,⟨Z795,(R u127 (R u95 Z1583 95) 127),Z2663,Z4001⟩⟩,⟨⟨Z185,Z1008,Z2011,Z3321⟩,⟨Z476,(R u121 Z1277 121),Z2240,Z3589⟩,⟨(R Z647 u69 69),Z1472,Z2381,Z3868⟩,⟨(R u65 Z840 65),(R Z1658 u128 128),Z2762,(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1075 u69 69) u87 87) u117 117),(R u121 Z2102 121),Z3382⟩,⟨Z499,Z1326,Z2262,Z3653⟩,⟨Z702,Z1513,(R (R Z2485 u111 111) u128 128),Z3952⟩,⟨Z877,Z1755,(R u57 Z2924 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,Z911,Z1845,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z410,Z1187,Z2170,Z3456⟩,⟨(R Z571 u28 28),(R u95 Z1384 95),Z2330,Z3739⟩,⟨Z771,Z1540,(R Z2589 u122 122),Z3982⟩⟩,⟨⟨Z141,Z974,(R u37 Z1912 37),(R (R Z3208 u125 125) u128 128)⟩,⟨Z453,(R u57 Z1244 57),Z2227,Z3547⟩,⟨Z599,Z1437,Z2366,Z3833⟩,⟨Z799,(R u127 (R u95 Z1595 95) 127),(R u115 Z2677 115),Z4009⟩⟩,⟨⟨(R Z191 u67 67),Z1020,Z2052,Z3328⟩,⟨Z481,Z1288,Z2250,Z3614⟩,⟨Z675,Z1501,Z2435,Z3877⟩,⟨(R u65 Z849 65),Z1727,Z2773,Z4038⟩⟩,⟨⟨Z334,Z1102,Z2117,Z3388⟩,⟨Z512,(R Z1338 u122 122),Z2266,Z3665⟩,⟨(R u7 Z714 7),Z1517,(R u57 Z2497 57),Z3957⟩,⟨Z884,(R Z1760 u97 97),(R u57 Z2928 57),(R (R Z4075 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,Z1853,(R u57 Z3111 57)⟩,⟨(R u65 Z422 65),Z1199,Z2194,Z3477⟩,⟨Z575,Z1424,Z2341,Z3752⟩,⟨Z777,Z1544,(R u119 (R u115 Z2621 115) 119),Z3991⟩⟩,⟨⟨Z158,Z986,(R u101 Z1934 101),(R u64 Z3280 64)⟩,⟨Z457,(R u57 Z1251 57),Z2232,Z3566⟩,⟨Z609,Z1441,Z2370,Z3858⟩,⟨Z803,(R u64 Z1626 64),Z2687,Z4015⟩⟩,⟨⟨Z264,Z1025,Z2064,Z3334⟩,⟨Z485,(R (R Z1312 u28 28) u58 58),Z2254,Z3619⟩,⟨Z684,Z1505,(R u64 Z2454 64),Z3891⟩,⟨Z859,(R Z1734 u33 33),Z2799,Z4044⟩⟩,⟨⟨(R u7 Z342 7),Z1117,(R Z2140 u58 58),Z3424⟩,⟨Z522,Z1361,Z2270,Z3689⟩,⟨(R u71 Z733 71),Z1527,Z2541,Z3963⟩,⟨Z895,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R u121 Z2944 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4155,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z943 u3 3) u51 51),Z1869,Z3158⟩,⟨Z440,Z1220,(R (R Z2219 u111 111) u123 123),Z3510⟩,⟨Z585,Z1429,Z2348,Z3763⟩,⟨Z788,Z1550,(R (R u115 Z2644 115) u123 123),Z3996⟩⟩,⟨⟨(R Z164 u3 3),(R Z994 u28 28),(R u101 Z1938 101),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩,⟨Z469,(R u121 Z1270 121),Z2236,Z3572⟩,⟨Z631,Z1447,Z2374,Z3862⟩,⟨Z811,(R u95 Z1635 95),(R u37 Z2719 37),Z4022⟩⟩,⟨⟨Z284,(R Z1046 u5 5),(R u57 Z2080 57),Z3351⟩,⟨Z493,Z1319,Z2258,Z3641⟩,⟨Z698,Z1509,Z2474,Z3943⟩,⟨Z871,Z1751,(R u57 Z2920 57),Z4050⟩⟩,⟨⟨(R u71 Z365 71),Z1127,Z2145,Z3433⟩,⟨(R Z541 u67 67),(R Z1365 u28 28),(R u37 Z2285 37),Z3712⟩,⟨(R u95 (R u71 Z745 71) 95),Z1532,(R Z2563 u58 58),Z3971⟩,⟨Z903,Z1818,(R u57 Z3015 57),Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
