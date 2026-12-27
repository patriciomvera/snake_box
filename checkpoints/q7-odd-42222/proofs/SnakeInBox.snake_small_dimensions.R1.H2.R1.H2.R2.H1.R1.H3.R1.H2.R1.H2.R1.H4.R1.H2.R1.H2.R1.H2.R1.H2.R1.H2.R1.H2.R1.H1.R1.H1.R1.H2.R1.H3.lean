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
private def s2375672 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 139101174472885) (lf 3358995) (lf 141839281831940)) (node (lf 47830433718291) (lf 1744981) (lf 3473785) (lf 47830433718291)) (node (lf 123708011454617) (lf 123709890928845) (lf 136352327729216) (lf 123708011454617)) (node (lf 3691421747) (lf 1007715) (lf 3691421747) (lf 3691421747))) (node (node (lf 110512261243017) (lf 1581121) (lf 3391797) (lf 110512261243017)) (node (lf 119309428007061) (lf 48934106603593) (lf 117657945423896) (lf 119309428007061)) (node (lf 99517413499043) (lf 123709823778976) (lf 138552827412566) (lf 99517413499043)) (node (lf 1396180759362289686) (lf 1745077) (lf 1396180759362289686) (lf 1396180759362289686))) (node (node (lf 11879456905) (lf 1026937276964839556) (lf 3490121) (lf 11879456905)) (node (lf 121508719730829) (lf 123709622509769) (lf 98967589650476) (lf 121508719730829)) (node (lf 1384489) (lf 13134568226422339960868) (lf 1384489) (lf 1384489)) (node (lf 7084382990303170461848) (lf 8389615725) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 46731190542357) (lf 6241755205) (lf 3211615) (lf 46731190542357)) (node (lf 53328528777241) (lf 14765744282) (lf 116560447045686) (lf 53328528777241)) (node (lf 1417261) (lf 1117020815994978472) (lf 1417261) (lf 1417261)) (node (lf 35738221977645) (lf 3285391) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 10872832132) (lf 103915996946589) (lf 3490073) (lf 10872832132)) (node (lf 10256777044239291965458) (lf 12544200349672429731860) (lf 3219847) (lf 10256777044239291965458)) (node (lf 11476967587) (lf 139103322218653) (lf 123158724870216) (lf 11476967587)) (node (lf 3959873587) (lf 811059) (lf 3959873587) (lf 3959873587))) (node (node (lf 112710479126669) (lf 12953559201) (lf 3522869) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 66526426882073) (lf 100066027552796) (lf 7969822190145161576584)) (node (lf 125905692598437) (lf 6778806307) (lf 138553498501216) (lf 125905692598437)) (node (lf 101167352037526) (lf 7986667575) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14027202705) (lf 14362935495) (lf 3342667) (lf 14027202705)) (node (lf 8117414157133615939724) (lf 136903762043033) (lf 138550008840236) (lf 8117414157133615939724)) (node (lf 10920940892388331929636) (lf 15570878630) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 11585104750433446281258) (lf 16980484317) (lf 11585104750433446281258) (lf 11585104750433446281258))) (node (node (lf 46732801122309) (lf 15906513101) (lf 3424613) (lf 46732801122309)) (node (lf 123705863954589) (lf 51133398294557) (lf 1490998) (lf 123705863954589)) (node (lf 8707709974640019669132) (lf 68726792478765) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 68723839311901) (lf 3449251) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1122313) (lf 12953542815) (lf 3277089) (lf 1122313)) (node (lf 963857191877664914) (lf 103367511432038939215151126) (lf 3473789) (lf 963857191877664914)) (node (lf 29140078370853) (lf 9298167940976408625308) (lf 117661971955796) (lf 29140078370853)) (node (lf 1387141674136125476) (lf 2040037) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 1302673) (lf 1613893) (lf 3391803) (lf 1302673)) (node (lf 50031738724379) (lf 66526426865737) (lf 1277980) (lf 50031738724379)) (node (lf 8412526040113556504708) (lf 59930162520133) (lf 2031736) (lf 8412526040113556504708)) (node (lf 136901614297241) (lf 1693419988264484952) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10403094675) (lf 119310502125705) (lf 3473749) (lf 10403094675)) (node (lf 2080595991) (lf 136904298930377) (lf 116560312827956) (lf 2080595991)) (node (lf 6789194545579406164104) (lf 57731139051561) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1548349) (lf 8389599297) (lf 1548349) (lf 1548349))) (node (node (lf 86321931657349) (lf 8707854109071898083468) (lf 3285391) (lf 86321931657349)) (node (lf 88521223381137) (lf 68725718556749) (lf 109963645616186) (lf 88521223381137)) (node (lf 35737416605737) (lf 130307497500845) (lf 35737416605737) (lf 35737416605737)) (node (lf 68723570745373) (lf 3178761) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 40134926082057) (lf 1532087) (lf 3309867) (lf 40134926082057)) (node (lf 10330573011789929414664) (lf 14497276054) (lf 100065759117336) (lf 10330573011789929414664)) (node (lf 55528894341157) (lf 123709890961617) (lf 138552693194836) (lf 55528894341157)) (node (lf 1387141674136010772) (lf 2072789) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 2214731785) (lf 55531042021381) (lf 3178821) (lf 2214731785)) (node (lf 981886983952621714) (lf 53332287234073) (lf 117659019165736) (lf 981886983952621714)) (node (lf 30239724199971) (lf 13134568226422340206660) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115288604825) (lf 8389615675) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 46730922074131) (lf 8560262142083443753096) (lf 3539287) (lf 46730922074131)) (node (lf 1302679) (lf 1794139) (lf 138550545711156) (lf 1302679)) (node (lf 8560118009301034107016) (lf 16712016073) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 33539064504349) (lf 3162371) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 7822230218758660702340) (lf 114912656949392) (lf 3252619) (lf 7822230218758660702340)) (node (lf 123705863938193) (lf 139103322218715) (lf 116561118134336) (lf 123705863938193)) (node (lf 97318390276241) (lf 1007735) (lf 97318390276241) (lf 97318390276241)) (node (lf 139100906021037) (lf 3211535) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 1204357) (lf 106115557073053) (lf 3227927) (lf 1204357)) (node (lf 30238650343447) (lf 46734814781461) (lf 3506553) (lf 30238650343447)) (node (lf 123708011454609) (lf 123709890928797) (lf 138551351017536) (lf 123708011454609)) (node (lf 3959857203) (lf 1007699) (lf 3959857203) (lf 3959857203))) (node (node (lf 1155085) (lf 1441187618913386528) (lf 3424565) (lf 1155085)) (node (lf 6789122479188201341064) (lf 66526426882133) (lf 123155503644696) (lf 6789122479188201341064)) (node (lf 125905692565667) (lf 123709555343520) (lf 125359358771296) (lf 125905692565667)) (node (lf 11437512780695877238806) (lf 1135043460841767092) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 14026940553) (lf 1630279) (lf 3195211) (lf 14026940553)) (node (lf 6936696433977169445004) (lf 136904298930391) (lf 100067101294636) (lf 6936696433977169445004)) (node (lf 57727112241189) (lf 1062977070777794724) (lf 57727112241189) (lf 57727112241189)) (node (lf 9150418326558640242840) (lf 8389615709) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 46730922074117) (lf 7315497029) (lf 3318163) (lf 46730922074117)) (node (lf 87046201075363972919820304) (lf 1810525) (lf 117659958689846) (lf 87046201075363972919820304)) (node (lf 90673421238059478307602444) (lf 1941613) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 35738221977629) (lf 3293443) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 872488965) (lf 139100905906333) (lf 3522841) (lf 872488965)) (node (lf 87421443301523) (lf 12544182333624451366932) (lf 3391869) (lf 87421443301523)) (node (lf 93469629776035) (lf 139103053717709) (lf 1638472) (lf 93469629776035)) (node (lf 3691405347) (lf 679987) (lf 3691405347) (lf 3691405347))) (node (node (lf 95118293049477) (lf 12953526449) (lf 3359031) (lf 95118293049477)) (node (lf 7969822190145161560200) (lf 53332287332425) (lf 102265050841116) (lf 7969822190145161560200)) (node (lf 99517145063557) (lf 1876069) (lf 1867876) (lf 99517145063557)) (node (lf 106115288719529) (lf 2039929) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 7674638256168252833928) (lf 1646665) (lf 3375445) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 123709622493385) (lf 100067638165556) (lf 8117414155484147122316)) (node (lf 10920940888539839889416) (lf 1908841) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 11585104750433446281242) (lf 16980353213) (lf 11585104750433446281242) (lf 11585104750433446281242))) (node (node (lf 86321931657363) (lf 14027432077) (lf 3457381) (lf 86321931657363)) (node (lf 106113677910169) (lf 53332555767885) (lf 136351656640566) (lf 106113677910169)) (node (lf 8707709976289488437388) (lf 68726792429645) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 33538661785629) (lf 3482023) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 22541666164741) (lf 1581243) (lf 3457321) (lf 22541666164741)) (node (lf 963870386419851410) (lf 103367511405016791359471638) (lf 3383707) (lf 963870386419851410)) (node (lf 55528357437477) (lf 1576312652513886238) (lf 123159530176596) (lf 55528357437477)) (node (lf 1387141674136125460) (lf 2040021) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 1294480) (lf 55531042054213) (lf 3350935) (lf 1294480)) (node (lf 120407194837147) (lf 48933972287513) (lf 136349911810076) (lf 120407194837147)) (node (lf 1368103) (lf 59930162520101) (lf 2064508) (lf 1368103)) (node (lf 106115288703145) (lf 16711884985) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 10403111059) (lf 7969930299079227113608) (lf 3490133) (lf 10403111059)) (node (lf 6375596055) (lf 123709622395033) (lf 117659824472116) (lf 6375596055)) (node (lf 8560118009301034123428) (lf 66527500509225) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738222026805) (lf 8389402689) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 99516339658901) (lf 1712209) (lf 3482023) (lf 99516339658901)) (node (lf 106113677893785) (lf 68725718556701) (lf 1523770) (lf 106113677893785)) (node (lf 35737416572945) (lf 139104127393965) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557187741) (lf 3326217) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 9740205152083120300036) (lf 1532063) (lf 3457325) (lf 9740205152083120300036)) (node (lf 10330573015638421438472) (lf 118761685827734) (lf 105563317338136) (lf 10330573015638421438472)) (node (lf 55528894275589) (lf 123709890896033) (lf 123159664394326) (lf 55528894275589)) (node (lf 846777897163456660) (lf 2072757) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 9731940489) (lf 11953868503918762827780) (lf 3227973) (lf 9731940489)) (node (lf 1286173) (lf 66526963769369) (lf 1376296) (lf 1286173)) (node (lf 11342766243) (lf 13134568226422340206628) (lf 11342766243) (lf 11342766243)) (node (lf 136902151184553) (lf 8255266875) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 46732801122323) (lf 181426532859980) (lf 3359067) (lf 46732801122323)) (node (lf 1318945) (lf 6376104027) (lf 102266795671606) (lf 1318945)) (node (lf 10994736874783114616866) (lf 16712016041) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 68723570860085) (lf 3195139) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 7822230220957683957892) (lf 5839167571) (lf 3375481) (lf 7822230220957683957892)) (node (lf 123708011454621) (lf 123709890977949) (lf 117660629778496) (lf 123708011454621)) (node (lf 106114751766673) (lf 974947) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100906021021) (lf 3260687) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1335429) (lf 139101174472877) (lf 3375385) (lf 1335429)) (node (lf 47832447000599) (lf 51132995510293) (lf 3539321) (lf 47832447000599)) (node (lf 2886000675) (lf 139103322218701) (lf 116561655005256) (lf 2886000675)) (node (lf 3557187619) (lf 1007667) (lf 3557187619) (lf 3557187619))) (node (node (lf 9887797112474236461060) (lf 12953559225) (lf 3473717) (lf 9887797112474236461060)) (node (lf 7969714099905612644488) (lf 48934106603545) (lf 1245208) (lf 7969714099905612644488)) (node (lf 99517413531813) (lf 1013430876934635680) (lf 1835104) (lf 99517413531813)) (node (lf 12416639127) (lf 8121147479) (lf 12416639127) (lf 12416639127))) (node (node (lf 11879587985) (lf 21878079559) (lf 3244363) (lf 11879587985)) (node (lf 8117288054694580748428) (lf 123709622509721) (lf 1409068) (lf 8117288054694580748428)) (node (lf 57727112241161) (lf 1908935) (lf 57727112241161) (lf 57727112241161)) (node (lf 9150449853405433495704) (lf 8389501021) (lf 9150449853405433495704) (lf 9150449853405433495704))) (node (node (lf 46732801155093) (lf 14027432133) (lf 3514795) (lf 46732801155093)) (node (lf 87046201075363972919787536) (lf 53332555817045) (lf 123157516910646) (lf 87046201075363972919787536)) (node (lf 6936768500368374268044) (lf 68726792478821) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 68723839311925) (lf 3350935) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 4630585349) (lf 9298010295745849426076) (lf 3490077) (lf 4630585349)) (node (lf 100615582834835) (lf 12544200348022960848916) (lf 3416479) (lf 100615582834835)) (node (lf 1351717) (lf 139103053652125) (lf 136352864600136) (lf 1351717)) (node (lf 3691405331) (lf 13651140118577370775602) (lf 3691405331) (lf 3691405331))) (node (node (lf 112711552966797) (lf 12953526433) (lf 3408183) (lf 112711552966797)) (node (lf 1269787) (lf 66526963769429) (lf 105563585773596) (lf 1269787)) (node (lf 125906229469349) (lf 59930430972003) (lf 136354743648356) (lf 125906229469349)) (node (lf 136902151184567) (lf 8121147497) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 82814444134824463330082835) (lf 57729259970569) (lf 3391829) (lf 82814444134824463330082835)) (node (lf 8117414157133615890572) (lf 136904298930389) (lf 102266661453876) (lf 8117414157133615890572)) (node (lf 10920940892388331913224) (lf 66527500738633) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12550758555) (lf 139104060407996) (lf 12550758555) (lf 12550758555))) (node (node (lf 99516071190675) (lf 15906480325) (lf 3506533) (lf 99516071190675)) (node (lf 123705863954585) (lf 68725987057749) (lf 138550679928886) (lf 123705863954585)) (node (lf 3154468903) (lf 68726792429613) (lf 3154468903) (lf 3154468903)) (node (lf 68723570810925) (lf 3514795) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 22541666230281) (lf 1581239) (lf 3522857) (lf 22541666230281)) (node (lf 1253401) (lf 119311441649815) (lf 3277185) (lf 1253401)) (node (lf 55528894308389) (lf 1843297) (lf 1736788) (lf 55528894308389)) (node (lf 1387137825643986964) (lf 2039989) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1187857) (lf 46734143692805) (lf 3440961) (lf 1187857)) (node (lf 102814874558611) (lf 66526426865689) (lf 138548935098396) (lf 102814874558611)) (node (lf 30239321546787) (lf 59930430971973) (lf 138555109113976) (lf 30239321546787)) (node (lf 106115288703129) (lf 136904768684216) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1220629) (lf 8560262138234951729288) (lf 3539285) (lf 1220629)) (node (lf 1319071) (lf 136904298930329) (lf 1474612) (lf 1319071)) (node (lf 8560118005452542083208) (lf 15638241481) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 68723839311931) (lf 8120967233) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 99516071190661) (lf 123709085556881) (lf 3359091) (lf 99516071190661)) (node (lf 123705863938201) (lf 105181121531399715726917660) (lf 138550948364346) (lf 123705863938201)) (node (lf 11215908654132681342992) (lf 138554371768524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 139101174472891) (lf 3178765) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 92919001391241) (lf 1499295) (lf 3309873) (lf 92919001391241)) (node (lf 101715094462613) (lf 1777753) (lf 109961363914776) (lf 101715094462613)) (node (lf 95119098552483) (lf 123709823844560) (lf 1753174) (lf 95119098552483)) (node (lf 1499191) (lf 1876181) (lf 1499191) (lf 1499191))) (node (node (lf 14026940557) (lf 11953940561512800755716) (lf 3211591) (lf 14026940557)) (node (lf 85837127663781805736230924) (lf 66526426767385) (lf 136350717116456) (lf 85837127663781805736230924)) (node (lf 12282306727) (lf 13134550210374361710628) (lf 12282306727) (lf 12282306727)) (node (lf 136902151184537) (lf 8255135803) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 15944596496389) (lf 1794253) (lf 3490139) (lf 15944596496389)) (node (lf 18143888220177) (lf 6241869851) (lf 105565330604086) (lf 18143888220177)) (node (lf 102815948431523) (lf 15638012073) (lf 102815948431523) (lf 102815948431523)) (node (lf 68723570860077) (lf 3227907) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 1237015) (lf 6107603027) (lf 3408249) (lf 1237015)) (node (lf 106113677861009) (lf 139103053766869) (lf 123158187999296) (lf 106113677861009)) (node (lf 106114751733905) (lf 974931) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115557138605) (lf 3293455) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1335443) (lf 139101174472861) (lf 3408153) (lf 1335443)) (node (lf 47832447049751) (lf 12544200349672429731908) (lf 3187075) (lf 47832447049751)) (node (lf 11208532131) (lf 123709890863261) (lf 117661166649416) (lf 11208532131)) (node (lf 3557187603) (lf 811091) (lf 3557187603) (lf 3557187603))) (node (node (lf 95118293082253) (lf 12953559217) (lf 3506485) (lf 95118293082253)) (node (lf 7969822190145161576596) (lf 53332287348761) (lf 138548666662936) (lf 7969822190145161576596)) (node (lf 95119098552453) (lf 7181475939) (lf 136354475212896) (lf 95119098552453)) (node (lf 12282290327) (lf 8121147447) (lf 12282290327) (lf 12282290327))) (node (node (lf 14027071633) (lf 14430052551) (lf 3260747) (lf 14027071633)) (node (lf 8117414157133615939732) (lf 136903762043081) (lf 136350985551916) (lf 8117414157133615939732)) (node (lf 57727112224777) (lf 15637995687) (lf 57727112224777) (lf 57727112224777)) (node (lf 9150449853405299277976) (lf 14020088513050138345532) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 46732801187861) (lf 14832771277) (lf 3391845) (lf 46732801187861)) (node (lf 106113677910173) (lf 68725718605909) (lf 125356540198966) (lf 106113677910173)) (node (lf 8707709976289488486540) (lf 59930565189677) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 68723839311917) (lf 3416479) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 11074183301) (lf 12953542839) (lf 3178785) (lf 11074183301)) (node (lf 118209782161559) (lf 12544200349672429617172) (lf 3441021) (lf 118209782161559)) (node (lf 55528894275619) (lf 9298167940976811344028) (lf 138551887888456) (lf 55528894275619)) (node (lf 1482805) (lf 2072825) (lf 1482805) (lf 1482805))) (node (node (lf 148437157003280) (lf 869298094524989600) (lf 3359035) (lf 148437157003280)) (node (lf 32437539397651) (lf 53332287332377) (lf 123155772080156) (lf 32437539397651)) (node (lf 99517413499013) (lf 57731139264581) (lf 138553766936676) (lf 99517413499013)) (node (lf 136901614297257) (lf 8121147481) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10134659219) (lf 99135754527527676485861384) (lf 3424597) (lf 10134659219)) (node (lf 2214846487) (lf 123709622493337) (lf 105565196386356) (lf 2214846487)) (node (lf 97318121808009) (lf 66527500738601) (lf 97318121808009) (lf 97318121808009)) (node (lf 103366643761306) (lf 8389599329) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 99516339626131) (lf 15906611405) (lf 3539301) (lf 99516339626131)) (node (lf 123708011454623) (lf 53332555767837) (lf 105565599039546) (lf 123708011454623)) (node (lf 35737416622121) (lf 68726792233005) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723570810909) (lf 3547567) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 40134926016521) (lf 1581215) (lf 3195179) (lf 40134926016521)) (node (lf 10330573015638421454868) (lf 14497276102) (lf 92369177608216) (lf 10330573015638421454868)) (node (lf 55528088969221) (lf 53332690051105) (lf 136353669906516) (lf 55528088969221)) (node (lf 11363464594523139899412) (lf 2072805) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 1140957193) (lf 55531042086981) (lf 3547567) (lf 1140957193)) (node (lf 120409073885339) (lf 66526963769417) (lf 100066832859176) (lf 120409073885339)) (node (lf 30239724216359) (lf 57731139018789) (lf 30239724216359) (lf 30239724216359)) (node (lf 101716973658265) (lf 8389615707) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 29138736029715) (lf 8560262142083443769480) (lf 3359063) (lf 29138736029715)) (node (lf 10671579287) (lf 136903761928345) (lf 136351522422836) (lf 10671579287)) (node (lf 8560118009301034123400) (lf 15638241449) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 33539064504365) (lf 211114554818624) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 99516339626117) (lf 123709085524113) (lf 3539315) (lf 99516339626117)) (node (lf 106113677893777) (lf 123709890978005) (lf 109964048269376) (lf 106113677893777)) (node (lf 106114751766697) (lf 130307430383788) (lf 106114751766697) (lf 106114751766697)) (node (lf 103916399599773) (lf 3162383) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 110511187435657) (lf 105565600006302) (lf 3375413) (lf 110511187435657)) (node (lf 101715094462601) (lf 53332287348821) (lf 116558433779736) (lf 101715094462601)) (node (lf 99517145063587) (lf 123709823844512) (lf 136353804124246) (lf 99517145063587)) (node (lf 1396180759362289702) (lf 1876149) (lf 1396180759362289702) (lf 1396180759362289702))) (node (node (lf 10805715081) (lf 1026937276696404100) (lf 3227975) (lf 10805715081)) (node (lf 121508719730837) (lf 123709622509781) (lf 138549740404776) (lf 121508719730837)) (node (lf 100066833784994) (lf 13134568224772871192612) (lf 100066833784994) (lf 100066833784994)) (node (lf 136901614182553) (lf 2072701) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 29139004497941) (lf 1786060) (lf 3277149) (lf 29139004497941)) (node (lf 35736342732825) (lf 104576584825608357357961242) (lf 109963377180726) (lf 35736342732825)) (node (lf 12483649698) (lf 136904835670185) (lf 12483649698) (lf 12483649698)) (node (lf 68723570860061) (lf 3252619) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 30238247673875) (lf 5704933395) (lf 3449251) (lf 30238247673875)) (node (lf 123705863905425) (lf 139103053766813) (lf 1572928) (lf 123705863905425)) (node (lf 105564995911824) (lf 974899) (lf 105564995911824) (lf 105564995911824)) (node (lf 106115557138589) (lf 3326223) (lf 106115557138589) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def p2375672 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e607c80e90065 0x11f429bc48d0841 0x14ee246847c8a73 0x111229ec3e90845) (w 0x412d83dd08f2 0x1506246844c8a7f 0x11aa2a1c1810325 0x151e212854588e6)) (q (w 0xf7e00083df07b9 0x604278821909bd 0x12241fc44f18306 0x1526000802f07b6) (w 0x11ec2a5c4930855 0x122e246848a8a9b 0x5ac0b3810902bd 0x153e0c181928213))) (q (q (w 0x154607f82d50645 0x123a2a9c3ed08a5 0x60c1e381930a7a 0x155e08a81908aab) (w 0x156607781030065 0x156e0f681190321 0xffa2aec1110321 0xfc21f2c02f07ca)) (q (w 0xbc00d83f7090e 0x11d623a838c87ff 0x5622afc0ff0065 0xa8c2834561821a) (w 0x15962a984268ac7 0x159e210848d080d 0x97a214c3ef0851 0x15ae183856985f6)))) (q (q (q (w 0x2460d480d90121 0x96c1fc84890885 0x124c202456d805e 0x11fc234456f8856) (w 0x6fc0dc850088d3 0x15ce2a0847c8ae3 0x122420b45758516 0x13140bb84fe882f)) (q (w 0xbbc156828e8aef 0x15ee12383488af3 0x15f60f782f3078d 0xa2a2bfc2e30799) (w 0x160e151858184f6 0x95c12a82650481 0x996246846684ab 0x106a29dc53b08cd))) (q (q (w 0xfac212441b88e6 0x161e06a80328b0b 0x1146235847308a1 0x67a108c2110065) (w 0x151c19e45898302 0x16360c081948b17 0xed2239c4730921 0x91c14d449185ae)) (q (w 0x16461cb85328b1f 0xed22c9c5650515 0xca2cac2d706be 0xf542924597842e) (w 0x16560df85948b33 0x73a2cdc39b0a69 0xf3c292459d82ba 0x168610d80328b3f))))) (q (q (q (q (w 0x96a1f6c3ed0819 0x11fc227440d8886 0x642227c48f0887 0x168e19e85478a8e) (w 0x6422d2c381070a 0xd222d3c18303a6 0x7b40c845a9827a 0x16b624984568b57)) (q (w 0xec22d7c5390321 0xd2215bc3a7056e 0x6a22d8c24706aa 0x3b42af45b3811e) (w 0x75c0c1855c81db 0xf1c1c0833a8abf 0xfac247846b0b6b 0xfa6211842507d2))) (q (q (w 0x67a204c4650811 0xf8422345b7826e 0x19414543e184b6 0x38400c809a888f) (w 0x16ee119828e8b73 0x16ea2c0c2330b01 0xe1c14545bb8556 0xbbc2dd45bd867a)) (q (w 0x25a2e0c0670b7f 0x23c14d4317862e 0x113423385bc8b87 0x1716222825a88cf) (w 0xdf419e84510515 0xf9c23e83b106f6 0x15cc14443e788ce 0x119e1d2827b0762)))) (q (q (q (w 0xec21f5c3eb0825 0x159c04d45738b5e 0xfe61fc802e8b5f 0x16e21f7c3ef0815) (w 0x11cc23542b98572 0x11ae0bd80328817 0x11ce04283a90341 0x113e1e3844f0511)) (q (w 0xa22209c5850825 0x6a22c2c1950716 0x76c2a745b98266 0x171e08a858c8a9f) (w 0x1726041807f0a91 0xa222e5c1810b55 0xb441da45cd8706 0x174617682888b9f))) (q (q (w 0xe241e3840b0675 0x19404d4385870a 0x174e0ff819a8817 0x175602f81d90325) (w 0x64a2ebc1810345 0x64a2ecc18303a6 0x7022edc09b0ace 0x176a2eec3b5072a)) (q (w 0x96a2efc2af00ca 0x6cc0cd44498892 0x64c2b282888bc3 0x179616182988bc7) (w 0xf6624383d90001 0x179e01380f10199 0xf9a085c15d0215 0x1f414c45e98562)))))) (q (q (q (q (q (w 0x4411882588bd7 0x101c229840b051e 0x1084213848d08ca 0x102e19180db00ca) (w 0x13cc107c20f09d1 0x7b40c9854f0302 0xd2c160840a8bdb 0x114c144837d0762)) (q (w 0xad4032842708ca 0x102e210848d08fa 0x67c27981050391 0x26406780890426) (w 0x8d412680010bb6 0x262044c065056a 0x142c00682c10bd6 0x100c21d8089047a))) (q (q (w 0x96c222847907ba 0xda403282b50a3a 0xec41e3836d06de 0xe0c13d827f04fa) (w 0xa3c144838b06fa 0x101c23e848f08a6 0x11fc232842b085e 0x108c2138493091a)) (q (w 0xb8c2f6841f0842 0x22603282b503da 0x8f61bf837d0bc5 0xf3c27f80890a49) (w 0xc4412e830e8113 0xc3e1b6852a84b7 0x12a188c27b0525 0x8340608597003a)))) (q (q (q (w 0x4040dc822f0426 0x165a060c3bf031e 0x13fc06083dd82fa 0x224252859f02c2) (w 0x100e13b85968183 0x2ac10980bf0419 0x165c0be801d045e 0x63c18c831b0372)) (q (w 0x129427f8161077e 0x2fe2cf80890182 0x13fa060c21d0065 0x5f40194319842a) (w 0x10ee0c0855c8637 0x11161a982b10ae5 0xb4c2edc4030645 0x129408084450a16))) (q (q (w 0x6041d381ed0222 0xc6427f84e90976 0x226044859f017e 0x1ea05fc0d90065) (w 0x40412d400f801e 0x9ec144407b81e6 0x4a6094834284b7 0xa0e1c382830679)) (q (w 0x176a1a1c247052d 0xa7415a84a500f6 0x7bc0c944458502 0x129425880650816) (w 0xb042ed810101f6 0xf3c292818105c6 0x90c00882568817 0x115c20382930132))))) (q (q (q (q (w 0x112c2268493091a 0x21423382890696 0x95e13d83a700ca 0x95c252807b0645) (w 0x1474292844505c6 0xefc14083cf0816 0x124c215847280f7 0x194144844b04af)) (q (w 0x9ec03d82d3094a 0x604171840b0a3a 0xefc1e78525088a 0x1ee1e785250806) (w 0xe9c1a781150ae5 0x6e411744038302 0xe0c19a83c6880f 0x114c1d88289051e))) (q (q (w 0x11fc232847d091e 0x10842118427091a 0x19c0c083a70326 0x1ec27f440b83de) (w 0x9c061407b89d2 0xe941d384e28857 0xab415a84a2888b 0xfee23883fa889b)) (q (w 0x103a137c26f06e9 0xdd601783f7090e 0x8cc207c283050d 0x7bc0ed84aa88af) (w 0x8c409484ba88e3 0xa3c1a5835306c6 0x123c22983b1078e 0x123423f846508fa)))) (q (q (q (w 0x14ac2108423084e 0xac4033840b0326 0x13cc28584b10772 0xe9c0c0821308e2) (w 0x13fc2b584e905c6 0xec203dc59f00f6 0x1ec262440b869a 0x454295407b8112)) (q (w 0x108601080aa8113 0x11d203dc31900f5 0xd4c1d844238926 0x11c6022858688a7) (w 0xd02217c493085d 0x14aa23ac4810a8a 0x57c0b2447f869e 0x1e4002812702bf))) (q (q (w 0x120606480cd00a2 0x3221edc3db0001 0xfec017459f815a 0x9ec042829087f7) (w 0x4a61ab81288523 0x119a148c2a50521 0xf8c00044678546 0xf8e1fb802e8003)) (q (w 0x132017c3fd005d 0x117416f404d8802 0xb7e22d82de87ef 0x1321c6c4770719) (w 0x124c16f404d8926 0xff6232844085bf 0x10c21fbc46507ed 0x10dc20a4401891a))))))) (q (q (q (q (q (q (w 0xf8e24383e2882b 0x10321edc48907b5 0x11e421f440d8912 0x623180008863) (w 0xfca017c463005d 0xea414843f38866 0x10ce0c081a08523 0x84221bc3270845)) (q (w 0x14dc216443f82f6 0x60421981930883 0x7dc013816488b7 0x35c029809282cb) (w 0x35e1ca84d880a7 0x35a22ec235051d 0x4d42e440d7871e 0x10640ad4463826e))) (q (q (w 0x1940c940018002 0x1dc037800888cb 0x11de161831e80ef 0x13613f807f0099) (w 0x165a03fc4410329 0x14b2220c22f02f6 0xc5c1444479872e 0x16b420485530522)) (q (w 0x9ec157841f084e 0x95c20f4317810a 0xcf2243c18904af 0xbbc14444898466) (w 0x1012246c2af00c2 0x44c19d44058b5a 0x12362b2848c8927 0x6a2209c4130299)))) (q (q (q (w 0xe2c22345c9852a 0x11b42148553032a 0x13aa236c33d08de 0xdd4071446f842a) (w 0xdd603285d881c7 0xb6e13e82db0511 0x9f405882e905be 0xf8422f82f48163)) (q (w 0xa24130828a85bf 0xbd6131828e85d3 0x132a16fc2e905bd 0x60c232445f874e) (w 0x17ae160831e8bb7 0x26a2f6c37304bd 0x16e200ac01501ba 0x138206ec14b00fa))) (q (q (w 0xba4224414b842a 0x16e61c183bb077a 0x17be00981170299 0x118e0cf84630341) (w 0xe9c2f8c215096d 0x141615e85048be7 0x133a0bac41d02e9 0x16f220ec1d503b6)) (q (w 0x9942a08239022e 0x17d620b83f8899f 0xf7e2e2832907bd 0x20e0c480830341) (w 0x14722dbc1890b6d 0xce22d8c50b0b62 0xc9c24945f7864e 0x17e613f828a8927))))) (q (q (q (q (w 0x110212dc2a504b5 0xe1c143444183fa 0x4fc1a445fb8672 0x124e1b38492827f) (w 0x176009805d0135 0x65204dc11508d9 0x26c1c483870b26 0xe44297409b822a)) (q (w 0x17f6161829688db 0x10722ffc11b0329 0x64a300c4ef072a 0x1942e886038aca) (w 0x75426646058302 0xabc30244cd83ca 0x4b609685e08c0b 0x26a303c423083d))) (q (q (w 0xbe412f409b80ca 0x19422d4609860a 0x19418b85c68c17 0x68c2b78098862f) (w 0x1836186825e8adf 0x5f4117460f85fe 0x6042ab417d81ee 0xe2c1be84628aaf)) (q (w 0xae602f82b88c23 0x92309c387067d 0x1332012c3e307ea 0xac0af43e3872a) (w 0x1942e84127824e 0x164c0cc415f84f6 0x26e119809a87eb 0x662266c35b0b51)))) (q (q (q (w 0x37e02f80df0b5e 0xed22d7c35b0769 0x18c1ed45d18592 0xb442ee461580b2) (w 0x185e16383428bbb 0x152609b81350a91 0xf1a189c4610625 0x3cc20343818702)) (q (w 0x3dc0738032880f 0x118608a834081cf 0xcf230cc1190ae5 0xcea30dc1910712) (w 0x10e411d461d8a76 0x8cc2f4423b87b2 0x15fe1b1857e8873 0x4641f483850b55))) (q (q (w 0xf7e19383de8b57 0xe9c0c081eb0c31 0xe2430e83b083d7 0xe1c19c45e986fe) (w 0x15c0ca43398516 0x119a02bc115030e 0xe9c2b9446780ce 0x44425b46198302)) (q (w 0x9461288248896f 0x18760f781e30a05 0x187e033805f093d 0xc00381790261) (w 0x944048815502ae 0xed4048c1a9052a 0x16a40d480d90066 0xd6c09e83950722)))))) (q (q (q (q (q (w 0x54c020815484a3 0x11c400780aa82a7 0x74124815705ae 0x54c128808d011e) (w 0x16a40d480d90066 0xd6c09e8393072a 0x2361e98532801f 0x26e15983510135)) (q (w 0x128206cc2f304b5 0x54e24f84a3053e 0x6a615782a50a35 0x6a428982a70a21) (w 0x8240cd415382a6 0x82610a84ec8353 0x242120c26d0481 0x7742604091827a))) (q (q (w 0x75c264425183b6 0xed212dc25109b2 0x11a42fd426d858e 0xa561e3848f0886) (w 0x9ec1798061089d 0x113e073822e854f 0x92214ac2330529 0x128e266813d0b92)) (q (w 0x13060fb80b50195 0x97a264c35d0af5 0x2a2288c2f70602 0x1fc0d140938126) (w 0x131203fc18100ca 0xf8c30045c98bda 0x3e0d7800e87c7 0x1752026c18d0099)))) (q (q (q (w 0xabc0af45d58306 0x37e0f180de82bf 0x2c2093c005024d 0x16402640b1877a) (w 0x16605b82e0809b 0x14a2085c11d0215 0xb1418f42af811a 0x128e25183b48bf7)) (q (w 0x10a42c2c5410b09 0xa52300c48508fa 0x2dc064429586da 0x8cc15883388c43) (w 0x188e03282888673 0x165a312c5e90329 0x2dc2ce4627804e 0xb5c12440b783ee))) (q (q (w 0xd44285459d8592 0xdc412f46298a56 0x18ae05b825e86e3 0xb605b802d04bd) (w 0x5a2316c18108e5 0x962091c12306e2 0xf4427f425986b2 0x1352317c53306e3)) (q (w 0x42a044c4bb0112 0x79426e410b8276 0x18ce10984fe8c63 0xe4c298863587a2) (w 0x13fa31bc3990a66 0x59c184843f0b32 0x7dc29985ed079a 0x18e6016815d016e))))) (q (q (q (q (w 0x16ca1ecc3d907e1 0x2dc30643f18362 0xaba2d9c1f7079a 0x10fc281825f060e) (w 0xb40ae80b702ce 0x97a31dc5b303ee 0x18dc11f863b04e2 0x57400280b70246)) (q (w 0x5fa31dc1f7005a 0x59c21f863b0092 0xb40ae8169023a 0xc5c294463b83ee) (w 0x13b425f85dd094e 0xa2c2b285c68c7b 0x14a402a8231053e 0xb5c2a880a504b2))) (q (q (w 0x86427680530c7a 0x104024827b039e 0x91c0bf8521008a 0x41c31d83590692) (w 0x18dc28c8167087e 0x14d405b81230a5e 0x12fc09084d90c72 0x5740b4811d0b66)) (q (w 0x67a022c1f7005a 0xa4a083c38906f6 0x14ca08ec27b010a 0x11605b80450bda) (w 0x8fa08ec2a50239 0xc1c192827105a2 0x1684024808d0a4a 0x48c31584ff08e2)))) (q (q (q (w 0xefc31b8005016e 0x7dc0b3843f008a 0x25a0b3c15d005a 0x42c25d41698ace) (w 0x73e1e8853082ff 0x15b422d80870a39 0xc9c142813708ee 0x41c07c803506f6)) (q (w 0xb9c2d0833b0682 0x152c2a282e305e2 0x155c20f842507d2 0x234292851509d2) (w 0x96211fc1e5077e 0x17742d08277003e 0xefc046852505a2 0x90411f834b0c52))) (q (q (w 0x18cc0e7816706c6 0x84c10c810b02fe 0xb40918637008a 0x7dc0ae8005016e) (w 0x57401681230a56 0x63c04481f7016e 0x2dc0ae802d0246 0x14c2016c10b03ee)) (q (w 0x42e1e880b7872a 0x14c2091c3d30a49 0x13520aec4bb08fe 0x11427f81678216) (w 0x642016c02d0426 0x5f410840458302 0x11d41d8417f83e6 0xf32108c2b10466)))))))) (q (q (q (q (q (q (q (w 0x8fe0cc82e303a2 0x1782120c2010799 0x7ec1e64259824a 0x1cc2e942718612) (w 0xa4e08a86248517 0x111a14fc0850c15 0x6bc251443f8466 0x142c04d8514888f)) (q (w 0x37404c44718a56 0x109c212840907d6 0x119206ec37f032a 0x1240ab44758aca) (w 0xacc31140438086 0x159421f447786fa 0x12b2251c2b308ca 0x154630e84b503ca))) (q (q (w 0x13cc1f181d30a05 0x13b41d4852087c7 0x16ce10984f28acf 0xea427d45d383b6) (w 0x18c427645dd89ba 0x17b60f284fe8bc3 0x139628d83a909c9 0x146e27483a90a39)) (q (w 0x148c21fc2b3087d 0xd6428545238a26 0x144c23a85228c3b 0x159a23ac37d06fe) (w 0x8f2289c503042a 0x1896032852385da 0x1462315c50309f2 0xf8a318c52f0136)))) (q (q (q (w 0x23431543e38432 0xe3c0c781c107c6 0xe4c04a831502a6 0x6b60d6851a8c57) (w 0xe3c1f1462b8c56 0x70604a818f0382 0xc7a31bc38f0a65 0xb8c17984b101f2)) (q (w 0x147403282a5047a 0xecc31b83930a2a 0x6b431581c10a4a 0xe3c0468524835b) (w 0x8f61ac85ce8383 0xe440e0862b88e2 0x13fc25d81ad0726 0x8842e985128c73))) (q (q (w 0x14cc31285248a27 0x2540a985130a2a 0xe4c3158393071e 0x12ec0d683910c72) (w 0x54c0d7851a82a7 0x30404884cc835b 0x146c048c35b076a 0x54c1c88095031e)) (q (w 0x11c425d4153835a 0x54c1d98343035b 0x17f2266c3910726 0xd640d64513868a) (w 0x13341c98391076a 0xe441c981ac899b 0x6b60a984cd058e 0x143a266c5ed0c6d))))) (q (q (q (q (w 0xdfc29785190946 0xe4c1c8838f06fa 0xe4423a85088947 0x48c25144758726) (w 0x13e430284dc8a13 0xe4c1be84750a12 0x10fc28544f98946 0x109c2a985098a56)) (q (w 0xdf41bf851508ca 0xd0c26683930722 0x6b21d9c1530766 0x13e21d9c3b30b5e) (w 0xb1c22382c3099a 0x6b41d9835b02a6 0x163401f85608767 0xf74214822f0b2e))) (q (q (w 0x19421f81d108aa 0x1464276850f0946 0xe441c7837d0a5e 0xed416384470726) (w 0xd6c0a983b30376 0xe4c28a403f835a 0x174c29184748947 0xa7401f84a300ca)) (q (w 0xd6c1da82c70586 0x54c0d683b30376 0x54e0d783b4807f 0x142a0d6c03f0a61) (w 0xf540d643b386a6 0x166427e447589fe 0x147223ac1ad08ea 0xe6428a44cd874a)))) (q (q (q (w 0x13f61e8853309f3 0x69c2c74523835a 0xb0412584e90b62 0x9dc0088252834f) (w 0xf9c118803301ba 0x14ac0448247043a 0x1941d384e908fe 0x63c0e381ad0a46)) (q (w 0x11d41608095007e 0xe9c1d284cd034e 0x11c206ec475035a 0x148c14080dd0b22) (w 0x69e160834281bb 0x13fc0d683d101b9 0x37625d81ad075e 0x14ca0e3c53b0679))) (q (q (w 0x6b41e7821d8732 0xe9c0a543af8a4a 0x52e0d683af01ba 0x1514311857f0675) (w 0x65421384250aa6 0x81c1d6852b0112 0x63c1be837b06fe 0x52c15a806501ba)) (q (w 0xf3c2998591035a 0x6521d6c525035a 0xdfc04484b1091a 0x52c032818f06fa) (w 0xebe2928591075a 0x12bc17981ef0bc5 0xad41d683af079e 0xdfc0d6814b00ca)))))) (q (q (q (q (q (w 0xe5c29a414b86fa 0x85422243ad807e 0xe9c1cb8208875f 0xea423743ad875a) (w 0x69c28643e7807e 0x147c1cc85170136 0xfc29a852d07ce 0xb0419143e7875a)) (q (w 0x156401984df04ee 0x85c27384e10136 0xe9c1d78399042a 0xeb41f383a70412) (w 0x145a1d6c14b01ba 0x97a1d7c03f073a 0xb86190827505c2 0x11dc14e83430a19))) (q (q (w 0x2b417082e30bc6 0x109c21785530396 0x76c2a7851f083e 0x13ac27985590752) (w 0xdfc10a82130b2e 0xebc032837d06f2 0x3740a583ad007e 0xd0e10a84e885c3)) (q (w 0xb8617083a701ba 0xafc286809b0a2d 0xea428f831f0bd6 0xfc29684eb0ab2) (w 0xebe1d384e886f3 0x52c170821506f2 0x144427042e181ba 0x6b41d3807b042a)))) (q (q (q (w 0x8840a583ad05c2 0x17cc06e414b81ba 0x37601f814b097a 0x52e1b9805904bd) (w 0xb86295834d0a15 0x11d2185c30b04bd 0x6b41d384e9042a 0x13bc0ec84ac86f3)) (q (w 0xf9e0e984f4875b 0x12401e848106ed 0xf341cb832104ea 0x12aa07cc30901f2) (w 0xeb61d681e303a6 0xeb410c80f90181 0x2540c783990432 0x3e60e8837901ba))) (q (q (w 0x13ba1d6c3e70a05 0x63c1d6841d03ca 0x9c207cc0f90432 0x13cc0a5c3090296) (w 0x7840e984b3098e 0x9c601f850103c6 0x12a4261814b09b5 0x13740f181e103a6)) (q (w 0x3e41bc8271074e 0x14040f2853484e3 0x3e413885e1074e 0xe5c284403f807e) (w 0x37409e84c906fa 0xdfc23284270aa6 0x6b41cc84cd0a2a 0xf44299403f807e))))) (q (q (q (q (w 0x13fc0d6803f01bb 0x3e615a8504807f 0xd0c01f83af0359 0x2201fc1ad074e) (w 0xd1c2e1413d80d6 0xd4424441ad87e2 0xd6c0a9427186f6 0x54c2ce85a882a7)) (q (w 0x8cc155828682a7 0xfc252434786fa 0x7e00f803286f3 0x142a0e0c1c109fd) (w 0x9c628a852b04e2 0xdee1bd837f0b45 0x644212854504e1 0x12ec0c7808906fe))) (q (q (w 0x6c41c8823d0726 0x7041c7837907c6 0x8f604782988383 0x6bc0c783910121) (w 0x2441ad81528123 0x4f2048c5310382 0x27c12a413d80e2 0xe4c09f829b000a)) (q (w 0x91c1ac82c9076a 0x2441bc851b0722 0x27e1c7808c800b 0x16842fd82750ad1) (w 0x27c29480f50646 0x13cc1c785510592 0x7941bc851b03a6 0x8cc251409f8122)))) (q (q (q (w 0x18a4044852b06f6 0x12ec1c8818f0a16 0x1627f8005013e 0x128204fc1bf0ba1) (w 0x139209fc4990752 0x159c1da82d507a6 0xfc09f81bf071e 0x27c1bc413f86b6)) (q (w 0x141ad8091027e 0x15c42e885dc813f 0xfc1ad809f0936 0x17ea002c0050122) (w 0x14c2048c0ed0c12 0x11441a34005800a 0x3b610a851a813f 0x27a09fc3910a55))) (q (q (w 0x224292827105da 0x4fc30e84a30976 0xe4c1c8818f0c6e 0xb241da835906b6) (w 0x144c1bc81bd01da 0x6f407682c9076a 0xca002c00506f2 0x14c204fc0fd01d6)) (q (w 0x14941ea8005800a 0x133400240eb89fe 0x3ac1bc809101db 0x24406e80048123) (w 0x13ec11e84dc8123 0xe9c1d283790122 0xb142524091800a 0xfc04880ed01d6))))))) (q (q (q (q (q (q (w 0x141d384e9042a 0xfe0f18198800b 0x24608a823307e9 0xca075c5f502b5) (w 0x169a076c0b50856 0x4542d341538c0e 0x8ee131823a8383 0x6620a9c18302a5)) (q (w 0xee40a9423d8232 0x98e033854284ab 0x17e2138c2fd0615 0x1a42ff427580b6) (w 0xa6e03482390b26 0x11a42218613050d 0x10f412242fd891e 0xc341b983cc8617))) (q (q (w 0xc2e1858310868f 0x9d21b9c58b0089 0x6a213ac05b0c06 0x113424f41a980e6) (w 0x14dc2c243798576 0xdf617f862086f7 0x1621bfc35b088d 0x2c012405985fe)) (q (w 0x4ac08f80088017 0x47e16f85cc804b 0x4ae18884050131 0xa2203bc02d00ed) (w 0x6a216fc27b0546 0x48400441a9824a 0x740554121825e 0xe960138586825f)))) (q (q (q (w 0x2d605a856b018d 0x11921d6c2a10b01 0x15942c043af8302 0x221f1c2a10a86) (w 0x1472015c0cd0056 0xe0c08f43e78546 0x6a60db81a8823f 0xa321f8c07d0621)) (q (w 0x6d414543f5870e 0x9660fe82588517 0x162218ac31506f1 0x142194379800a) (w 0xdf60fd837c880b 0x1fa20ec0050c15 0xea414f407f800a 0x61e0c38274853f))) (q (q (w 0x15ca05ac1f70169 0x1422d4275800a 0x6b616481ac8857 0x2a076c1f701d9) (w 0x140a9400b806e 0x99c13483cc82a7 0x8461a6821084d3 0xfda12ac00504a9)) (q (w 0x4f401542c984fa 0x5c40b980ea8057 0xdbc1b4844881d7 0xd4420981c0827b) (w 0x4540cc436f822a 0x71e1c481c68333 0x153a01fc067007d 0x2d21fbc1830c0e))))) (q (q (q (q (w 0x1be03784c1074a 0x71205ac3df0679 0xb9c16441c5872a 0x7140cd42c9876e) (w 0x107c2d682908337 0x5a60428168838b 0x173a148c3d30a4d 0x6be0d7837f06be)) (q (w 0xe9625a83070a51 0xd341d8853b0671 0xede0c185e28673 0x1472037c56b00dd) (w 0x13a426a829f853e 0xfde1dc83f68827 0x136a06ac0d5043d 0x13a210fc1810306))) (q (q (w 0xef408f429f853e 0x73c299411f8776 0x36603080d8877b 0x42e1cd810b0a65) (w 0x1354032842b09d1 0x1f41a283b5034a 0x73c2fe82c30bca 0x135a0d2c1230216)) (q (w 0xe3c276443381ae 0x1794298444589d6 0x10cc222841d00fa 0x11162368534883b) (w 0x1116222838f08f1 0x143c0d78631097d 0xe3c29844478a6a 0x10740d384470893)))) (q (q (q (w 0xcac08584330502 0xaba20ec1a5088a 0x6960d2841d0892 0x11941c5843f09e1) (w 0x121423e84290a82 0x1415a82e10762 0xe5c29581a7055f 0x69408584d501ba)) (q (w 0x166a085c1a50b32 0x59c06bc43301ae 0x63c085841282cf 0x66425d41a582ce) (w 0x12ea0ccc065083e 0x91418841a78136 0xf7c2e280810862 0xa6c19382e705e2))) (q (q (w 0x13cc0c183f7076e 0x6642d681a70432 0x9ec152813f035e 0x42c0e781a50a3a) (w 0x48c0b38065000a 0x48e31b85308103 0xe6c26a40818102 0x2040ccc0dd02cf)) (q (w 0x69e085851c834b 0x42e085829f0349 0x47c1f9801b01bd 0xd3c19b81530b72) (w 0x11f42c183b1065e 0x109c29b829b0aa6 0xd427983750306 0x864157824b0182)))))) (q (q (q (q (q (w 0xefc13d83d5056a 0x69c06e83970a56 0x694085800500ca 0x79426a40818102) (w 0x73413780ca81bf 0x9c0bc816502d6 0xe7c0e881250b42 0x13cc0f384c700ee)) (q (w 0x35c0f484b303aa 0x32e1ca8081031e 0x66c090806f0521 0x86403b80950196) (w 0x12cc26381d509e6 0x63c06b81e903ce 0xe54110808103a2 0x1bc06f808080df))) (q (q (w 0xefc06b406f8a66 0xd1c12f407780de 0x78426381d100b2 0x78c25981d309e6) (w 0xe3c037808100ee 0x1534239405980de 0x2d203bc3b100df 0x32e17582e5050a)) (q (w 0xe6c06fc0dd00b1 0x13540f084c48217 0x47c0a58524823f 0x164040810b07aa) (w 0x78c258405981be 0x20402c810b09aa 0x74c26a405989e6 0x166040810b00b2)))) (q (q (q (w 0x1452040c1690a85 0x14c41c980df80b2 0x47e08c80448217 0x532090c179024d) (w 0x34c2024125822a 0x49e0b884ba81a7 0x52e1a682bd04e9 0x22c098806d0145)) (q (w 0xdda001c003000e 0xaf4205400784ba 0x28e2c581968117 0xec2098c06308b9) (w 0x8ec19e4165869e 0x5ae0f0823c82d3 0x18b20b8c3930a61 0x5520bcc44b0a96))) (q (q (w 0x16d20aac02106ba 0xb7a0cdc2650916 0x10404941a585e6 0x2bc02640318062) (w 0xd342f4814a809b 0x60c0ed81908127 0xfa41c2855c8297 0xac422941a786da)) (q (w 0x7361588618835f 0x109c1c385530519 0x9ac13c40a38146 0x79e15a83b083ab) (w 0x178a108c1130421 0x19c17982a304f6 0x8f631984f28477 0x147212ec4a30a61))))) (q (q (q (q (w 0x4761218247023a 0x13142bb8203089d 0x42c252426b8442 0xeac0dd81bf09fe) (w 0x9be0ec8196837f 0xa741a5810d04e9 0x74054815702a2 0x1f40998597013e)) (q (w 0x6e4002842b033e 0x11f411f837a82a3 0x6420abc4850852 0xec211fc18303b2) (w 0xbcc14a42798aea 0xa461f48196850b 0x4ba01dc03b02b1 0xe1414840fd81fa))) (q (q (w 0xa4613d8090825f 0x149214ac1bd0921 0xb2c292429b85a2 0x3ee07d8524853f) (w 0x1492157c2cd0a49 0xb5429242c38586 0xb3616785248597 0x1492167c3090a49)) (q (w 0xc0c29240f581ea 0xb56182852485a3 0x149216fc3070a49 0x9dc29242e58602) (w 0xb4e169852484ef 0x1492160c2c10a49 0xafc29242c5858a 0x4060808524857f)))) (q (q (q (w 0x1492173c2f70a49 0xbec29242eb85f2 0x3be077852485ef 0x1492074c0e90a49) (w 0x3fc29241038206 0xbe6192852481ff 0x149217dc31d0a49 0xc842924301863e)) (q (w 0xc1619185248607 0x3f208fc1e1023d 0x7bc11d40fd8372 0x3ae0b780ea8477) (w 0xbe20d3c111034d 0xbea183c2d30202 0xa5a023c301008e 0xc12184c2470582))) (q (q (w 0x94a18ec2770206 0xb5412f425384ee 0x38e01c80e2863f 0x95e0c182570325) (w 0xed2139c2730605 0xee42aa43218596 0x3bc08180328647 0xc9607d830281df)) (q (w 0x165c18d8103045d 0xa6c1da432f842e 0x99c182433786be 0xbac18f42678602) (w 0xd1e14e8300863f 0x186a14bc2c3052d 0x175a1a6c11903c2 0xfa42ab435d800a))))))))) (q (q (q (q (q (q (q (q (w 0x4641b6809286eb 0x5ec12884f28127 0x74411785970426 0xa561ac829484a3) (w 0x25e04b80e30131 0x5e00b81730249 0xc02071c2d30841 0x11c2c34173859a)) (q (w 0xe16175837b8602 0xdea1c5c0ff0b0d 0x1f41ae437b853a 0x15ec2c7835d8266) (w 0x37e06f84a4876f 0x168410d80f101d9 0xb9c12f40ed80d6 0xfa607a830085cf))) (q (q (w 0xd4e088835304e9 0x37a1f9c39701b9 0xb841fbc2d3053e 0xfcc1ea829d04ea) (w 0x3fc13b83048817 0x37418f837a8827 0x168406a437b87aa 0x88402383010182)) (q (w 0x3061ea80dd063e 0x5ac27981f90989 0xfdc06040d58bb2 0x14dc23e83b105c2) (w 0xf54002837b01aa 0x3061f9852b01ba 0x13cc08c81830815 0x37410581fb098a)))) (q (q (q (w 0x3560e883f30a56 0x17c28a82cd0949 0xf5406a84b100ce 0x19c27c40d58182) (w 0x30606080dd0962 0x145402c83e90949 0x35406082cf0732 0xdda060c0dd07aa)) (q (w 0xc7c1e682fb04d2 0xfcc06e83d502c2 0xc7c1e640d58182 0xf5406a83850b92) (w 0x172206ac0c101ba 0x31c1e680330166 0xb8c26280f50bce 0x19c143834d0962))) (q (q (w 0x10a42a0826500aa 0x9ec242847d04f2 0xb8428e82330762 0xa7416982c50a16) (w 0x145402c80d5094a 0xfcc29580c10732 0x2ce00283d501ba 0x9ba060c2e505cd)) (q (w 0x103418940c78306 0xfc206ac2e905b6 0x3fc12980a90486 0xc0207fc033003e) (w 0xdb4153416b85c6 0x5e40af41f9854a 0x5e6169841282bf 0x8ba0fdc2f105e9))))) (q (q (q (q (w 0x53c001420b81f6 0x5f42cb40038636 0x5f610381b9029f 0xc02129c4130b41) (w 0xc742cb40ef81de 0x165a137c2c104d3 0xafc14c4279806a 0x6be00281ae8533)) (q (w 0x9f613f827d0a7d 0x131213fc3dd045d 0x6ec0a742a7840a 0x6e404f827e829f) (w 0x9c61388300859f 0xb5612f82d50749 0xd642c7835d0691 0x4aa123c2c7048e))) (q (q (w 0x4ae0428065054a 0xee412a832d078d 0xc0412982e309e6 0x123c16b808d0716) (w 0x14cc0f280450a7a 0x4ac252829509fe 0x90c28e851b04f6 0xd242bd84d50a2a)) (q (w 0x142c1ca8393071e 0x50c1a58133033a 0x14c42958351028a 0x4ae1698268808b) (w 0x1140a2c3910a61 0x90e1698300808b 0x26604282a50131 0xb52129c39509a9)))) (q (q (q (w 0x1854185425585ee 0xe7c26a4269810a 0x1164214814b058f 0x47409584a485b7) (w 0xf3c27f823d05b6 0xe7428a83a70692 0xd2c0a185910766 0xefc06e80450266)) (q (w 0x11423f80450b22 0xfec20880e4823b 0x4ae09c837881cb 0x4e628e826f0a15) (w 0x14aa0a1c02f02e9 0x6d42204175873a 0x2a402780aa847b 0xd941b5827c809f))) (q (q (w 0xee40c1857d0846 0x112c087811b000a 0xc82054c443091e 0x3c274410f86b6) (w 0x7bc17980a2801f 0x142c29985c70466 0xd641c784bb0112 0xd2c033818f06b6)) (q (w 0xb2c1da832b0302 0x14c409f84e9037a 0xccc2be40a3842a 0x13cc1dc80a98152) (w 0x131410282130a66 0xb3c0e881970232 0x115421485c70976 0x514295818100ce)))))) (q (q (q (q (q (w 0x170414a850a8237 0x51429580a30a62 0x110c247811a8147 0x13fc18c84e90146) (w 0x46e0df85ae8147 0x46411982fd078d 0xbb41c8852b061e 0x142c08d829d0596)) (q (w 0x13140e884a50b2a 0xee41ca84d50406 0x7cc27982070a66 0x4fe1d5825d029e) (w 0x9aa0cbc1bf02fd 0x76c1918391061e 0x128c03281bf05da 0x53a0cbc19709e6))) (q (q (w 0x53e0cb8533040e 0x13142bb82030415 0xb0c08d41978442 0x65c0eb82570a3a) (w 0x5fc279837f09d2 0x6fc258814f066e 0x31a08dc4a300ca 0x110c214848f0152)) (q (w 0xee4179828f08aa 0xe4429582330c6e 0xcdc28582b300ca 0x2a6251811b037e) (w 0x115421483af041d 0x14cc17981ef051e 0xacc0328233071e 0x46c0df83370a16)))) (q (q (q (w 0x2a605484f30946 0x3a063c3ab0289 0x128c22a8429075e 0x3e08d81ef0176) (w 0x1474285835f04d9 0x6fc00780d90b7e 0x2a4251811b00ca 0x94c31b80c70a56)) (q (w 0x12c40518252801f 0x128c00784a5027e 0x43a007c3ab0442 0x129431b81bf07a6) (w 0x3c27f83ab0216 0x2a61cd8532801f 0x2cc0cc40c787a2 0x14c407984ff021f))) (q (q (w 0x2a426a411b801e 0x3c29883cf027f 0x11ec2a58404828b 0x3c2988145056e) (w 0x13fc0598144829f 0x142c0a784e9042a 0x2ac03e802105c2 0x3c298811b014e)) (q (w 0x2cc26a40218656 0xe8426a411b89fe 0x29e05f80a6828b 0x8407a80ab003a) (w 0x3cc07e80a68043 0x3c29880b309fe 0x86010852b058e 0x29e007810f0a61))))) (q (q (q (q (w 0x4b40128003080d 0x3cc0d481ff0516 0x67a001c0a709fe 0x2fe2a583490266) (w 0x64413a841f0696 0x43e0c083a7021a 0x165c00e835702b1 0x43c1d182cf044e)) (q (w 0xb3416280e30492 0xefc0798021053a 0x854274800f0a62 0x13540f680a709fe) (w 0x3c29883cf0006 0x15dc10184068007 0x29c27f8003098a 0x29c0be84fe8007))) (q (q (w 0x13fa001c0030a66 0x1cc26a80b3059e 0x7600785310006 0x64c20f854b02a1) (w 0x15400e81d1044e 0x13fc10a84e90302 0x135400785310166 0x46a001c00300e6)) (q (w 0x14c400181b70372 0x3c0e74003801e 0x129402c8515043a 0x8627f801d8006) (w 0x1ce00783cf0a61 0xb4407d86270199 0x1ce010820300e6 0x5d2053c2bf0601)))) (q (q (q (w 0x1314299850b0126 0x3c298851d0552 0x24c14f80ee8127 0x3ec0d984d5014e) (w 0x76c00184a505a2 0x1cc01081b309aa 0x14c41e784f30a66 0x1472039c533001e)) (q (w 0xb4407d80a708e6 0x64c20f854b079e 0x14cc0ed807300aa 0x3c2988003094a) (w 0x13540d584e90302 0xe6427980210366 0x24e109802080e7 0x167c0e5407380e6))) (q (q (w 0x8941dc8597007a 0x107c07d842f064a 0x1ec0ed854f079e 0x6ac27481810442) (w 0x1454032800f0a62 0x135400184a500e6 0x24c27980210366 0x2e4090800681df)) (q (w 0x324066805100f2 0xdda003c3cd072e 0xe5c00380270052 0x165c10b860f079a) (w 0x24c0d9800300e6 0x840778533040e 0x13fa003c021045a 0x145200ec01d01ce))))))) (q (q (q (q (q (q (w 0x1c13540218742 0x74003827e8053 0xd2c01d80c480a3 0x72c1d8810d015a) (w 0x14dc200847b0296 0x10ac216854b00aa 0x21411385970c5a 0x1474154821509d2)) (q (w 0x60c1e782d1014e 0x1440ff84d5000a 0x12941dc802903ba 0x14cc00e80070006) (w 0xa600785310732 0x1c014817f09e5 0xa427e84fe8053 0xa600785310502))) (q (q (w 0x16427f81ff04fd 0xc25280290a2a 0x10a01dc007003a 0xc942cb819f0266) (w 0x8541d884e90696 0xf3c03d854b08fa 0x176c299841f0a6e 0x13cc0eb82070306)) (q (w 0x140bf826b04fe 0xad427f803b09aa 0x74014851500b2 0xc252800f0a62) (w 0x3c1de4003800e 0x2cc0b3400789fe 0x3c29884ff000e 0x7640ef813e800f)))) (q (q (q (w 0x79a00ec0030962 0x1a014c5d50a72 0xa201dc4e9042a 0xb141804029800a) (w 0x7427940438202 0x1461e78532803b 0x1ce00785310736 0x12c429582e10509)) (q (w 0x14c428582b10006 0x13141cf8079801e 0x6cc28a825901c6 0x24e1cd85330202) (w 0x1e426281fd065d 0x2409d839f02aa 0x24c0368075004a 0x13cc1cd85330772))) (q (q (w 0x7400381b30a2a 0x904299402580e6 0xa3c1b182e305e6 0x8cc23e85410672) (w 0x3c29882b50116 0x1b600184b100c2 0x13140fc83090a39 0x14cc1dc832f03fa)) (q (w 0x14ac036850b0736 0x1c0d983a709e6 0x12c428a8073003a 0xec01284a50006) (w 0x761cf800f0a62 0xd429f812b07c9 0x165c0988369027a 0x9bc094850b098a))))) (q (q (q (q (w 0x7ec11883350a56 0x13404180b1051e 0x152c00382b50052 0xf3c2138553083e) (w 0xd8c11d851d074e 0x123c1dc82f3078e 0x19c0ec81930a7a 0xec0c480030962)) (q (w 0x3c298851509e6 0x1292012c01d09aa 0x1ec28e80250086 0x1c110823b079e) (w 0xc25881890a2a 0xec00e84d509e6 0x542012c00f0a62 0x152c00382cf044e))) (q (q (w 0x19c0ec8193083e 0xec0c480030962 0x3c298851509e6 0x1b6252801d09aa) (w 0xffc00d812b07b1 0x2f4126800d006e 0xbbc2bc80e10bbe 0xa4213855307da)) (q (w 0x152c1d38083009a 0x19c0ec8193083e 0xba41f0401b8312 0xf5c1c183bb092a) (w 0x6240cf816d0392 0x125413c83fa8053 0x6c014822107ae 0x1b415a80830162)))) (q (q (q (w 0x152c2178553004a 0x19c0c9841f084e 0x62400e84d503b2 0x50428a803b074e) (w 0xc258800f0a62 0x6e003822109e6 0x7615e82a90271 0x96003800f0a62)) (q (w 0xa614c807d0855 0xc0414f82490691 0xec400d834b0182 0x14dc23e800f0a62) (w 0x2040d180db0266 0x94014851d010a 0x107c2a583a70036 0xc25881d90326))) (q (q (w 0x3c29884f30312 0x5dc138820c804b 0x5441678101059a 0x64c20f854b031e) (w 0x6c0038025094a 0xc25881d90312 0x96007853109e6 0x129416680fd0b2d)) (q (w 0x15400184b100be 0x514003801b004a 0xe00383430036 0xf3c29983990035) (w 0xe00785310006 0x3c29880b30c66 0xe6c31a8532800f 0x3c298800709aa)))))) (q (q (q (q (q (w 0x184414440038006 0xfbc2a084cf002a 0x11fc0f3848508fa 0xad42a5839f0a56) (w 0x1841d380030976 0x142a003c51505e6 0x694229851d0612 0xf3c003844b08f6)) (q (w 0x12ec28a82b500c2 0x11fa003c3a70006 0x12ec0f3800f873e 0xf6a00ac3a70006) (w 0x9a421e80990026 0xc440c5818d048a 0x11ec2d6808500de 0x9ba009c48507de))) (q (q (w 0x92c009851d079e 0xe9c00184bb056a 0x16ca009c05909fe 0x9e4231401b8312) (w 0x6c00184bb074e 0x9ca00dc05909fe 0x8d4098824f05c6 0x13fc1e780fb0036)) (q (w 0x150423d854b00b2 0xecc24183fd08fa 0x12c4009850b0032 0xc25d8007002a) (w 0x842003c515056a 0xc25d852b061e 0x1c1a14013874e 0x2a428a805909fe)))) (q (q (q (w 0xe9c00783b0800f 0x37427f821509d2 0x1472007c0030976 0x9bc169823101fe) (w 0xc3c089850b0682 0x13a426283a70026 0x6d410a823d042e 0x12ec23f852b0202)) (q (w 0x16b4299839f0006 0x3c23e826508f6 0x3e31784a500a2 0x1474063826f09fd) (w 0x3c15882a30a16 0x1454003839b00a2 0x1312007c0b7000f 0x80c262401383ee))) (q (q (w 0x660bd84c4802b 0x131200dc1770989 0x11ac2624025804e 0xa601684c4804f) (w 0x1312015c02b0989 0x3b4262402d8212 0xee0b0825a806f 0x16f2026c23d0989)) (q (w 0x1da02fc23900c6 0xc25d4061874e 0x8cc155840e80c7 0xd2c1ac850b0b76) (w 0x10942a284270aa6 0x18a422b85ba80db 0x154c29580630a16 0x1be2128545084e))))) (q (q (q (q (w 0x91c252815f0a39 0xed414e806f05ae 0x14ac036841f0a96 0x185c28e406d85da) (w 0x12940af847100df 0x9442ab407380c6 0x1cc0de809f00da 0x18c1c8852b0112)) (q (w 0xf4c27f85150006 0x3e1c9800f09aa 0xf4c007831909d1 0x1b604381a0801f) (w 0x4dc092803907f1 0x152c1bc8223008a 0x10d421283eb083e 0xcfa01cc5570a7a))) (q (q (w 0xdac11b82f10702 0x1d6032825680e7 0x13a203bc2eb05a9 0x7141d740798302) (w 0xdb40f8819a8103 0xefc03b40878226 0x22e1dd843680ef 0x8fa026c1010099)) (q (w 0x12c2049c4f3022a 0x19c097409981f6 0x12c204fc1ef05e6 0xa425840a785a2) (w 0x2c616083b6815b 0x12c200ac0150961 0x13c01840b981ea 0x13e00281648063)))) (q (q (q (w 0x1452062c00508bd 0x31e26a853300f6 0x31a05dc0bb04a9 0x31e00384d50166) (w 0x32619383670675 0x87c25b82a304e9 0x36e26584e109c6 0x13da00ec2bb0039)) (q (w 0x143a00ec01d07a2 0x7607c801d0732 0x46a05dc0bb0961 0xbfc25840dd800e) (w 0x1fc0a3856e81c7 0x4740328085054a 0x334258407f8302 0x4e00984b0819b))) (q (q (w 0x13ca073c1e50a65 0xaa076c1d30b42 0xdc078802903a2 0x78c25880ed09e6) (w 0xdf430681e103a6 0x3b427980f1004a 0x74c0f184b101ce 0x164252402983c2)) (q (w 0xa41cc80de8057 0x2cc085402981ce 0x46c2984037894a 0x17241e6838f054e) (w 0x2ce01e81d480b3 0x22200ec2bd0039 0xc0ae40898006 0x39e238806281bf)))))))) (q (q (q (q (q (q (q (w 0x1fa036c3a900d9 0x6240cf407f8752 0x3be014837281db 0x182078c1ed034d) (w 0xc3425840618552 0x1ae03584b081eb 0x12c207cc2070961 0x3dc25840f381e6)) (q (w 0x1c603884b081ef 0x12c2012c0250961 0xb7c25840fb85ee 0x3a607484b081fb) (w 0x332061c0c30961 0x3a401940b38166 0x29a074c301008e 0xdd2043c2e3010e))) (q (q (w 0x151c23040ff822a 0x141d84109822a 0x43616283048217 0x43e11780190b2d) (w 0xc02021c2eb0085 0x486157811d814e 0x5407981bd021d 0xc841a2829681e7)) (q (w 0x1ac0044129837a 0x2b400f80a500e2 0x2616580b90436 0x34c20280d10591) (w 0x1a402d80b50a92 0xf141c38107051a 0x8cc00b846101de 0x107c2a5850b0c52)))) (q (q (q (w 0x1cc1f584270aa6 0x63c04484250a8a 0x18c2ab853d091e 0x30a00bc0290a56) (w 0x14c04e8033004a 0x2e4009821b0012 0x3ac20b80388013 0x22c0e4813502b6)) (q (w 0x13cc1dc80ed0b6e 0x147413d806d0012 0x5c1ac84910162 0x155c20f854b085e) (w 0xa4002852b00c6 0x2e408e40098302 0x2427440138596 0x10bc00081c88013))) (q (q (w 0x107c193832902de 0x60c0e0815306de 0x2ac008821909e6 0x2442d2805500d2) (w 0x9ec1508233030e 0x18c044851d0a16 0xa40c7852b035a 0xd640d883b50696)) (q (w 0x145400481b1076a 0x13fc16580b90026 0x2631480628003 0x2e4004816b0b55) (w 0x14ac1b680290596 0x52409b800a8023 0x1141bc400b829a 0x1474036800b0027))))) (q (q (q (q (w 0x123c123816300e6 0x152c1f5841b0a8a 0x60420f84250a7a 0x4641b68029023e) (w 0xd641da400b80c6 0x2c00bc4e90362 0x400881270596 0x14c4251852b09fe)) (q (w 0x405b84d48003 0x2ec180400186e2 0x4600081228017 0xac40d781c704e9) (w 0xa608a834f0466 0xce008818f0235 0x46008828101b9 0xe61d0839909b1))) (q (q (w 0xcc01c80110a29 0xac27f40018002 0xdc26a40118042 0x600084ff0022) (w 0xa4a008c38b0601 0x12140ab842906c6 0x8608a834f009e 0xce19883c10719)) (q (w 0x6040198013013d 0x107c2a58429000a 0xfc2138553051a 0x19c179827b022a) (w 0x154c1d6850b002e 0x147401f8531084e 0xf4426a811500ce 0x19c14840138a2a)))) (q (q (q (w 0xf4426a851f0a1a 0x7a414e82cb05a6 0xfa009c5150026 0x3740914017822a) (w 0x14ac00080130067 0xfd419e401389fe 0x14ac314850b0466 0xe61ac80b0806f)) (q (w 0xe4274808f0b1d 0x152c2a98545006e 0x14c420f8427084a 0x135408a8067002e) (w 0xf4417982c50a56 0x400980330a2a 0xac06e80b709fe 0x5c4000c4ff0a2a))) (q (q (w 0x18c00083a10236 0xd942fb40018006 0x407985308027 0x5ac07f4017894a) (w 0x145403a806e8057 0x13cc0ed853101ce 0xce26a80010426 0xa9404185b7012d)) (q (w 0x14842a58409010a 0x171c30b841f084e 0x146431880650a1e 0x13cc01984bf0a6a) (w 0x14ac26a80050426 0x2dc00b80010442 0x482002c0010686 0x5ca00bc0010132)))))) (q (q (q (q (q (w 0xce05380010132 0x5c01981c3021d 0x404c80150742 0x40028215002f) (w 0xc60208030800b 0x127c24e82330211 0xaa019c181092e 0xb2c031836d03da)) (q (w 0x404c80090066 0x14ac1b684d503da 0x129414a80008013 0x2600285330012) (w 0x20406480d301a9 0x147403f827b054a 0x152c0f681190c2e 0x15142138553083e))) (q (q (w 0x1940c0855b084a 0x185c23984b88057 0x156c20f854b0056 0x145429580050302) (w 0x1626a800901ce 0x18c4287829b0015 0x2640048005097e 0x2dc29884d50002)) (q (w 0x261a18000800b 0x404c8121000a 0x28c28a40058a62 0x13540008221094a) (w 0x185c06c851c8017 0x154c00580e70a2a 0x7bc2958557084e 0x41a184bb09aa)))) (q (q (q (w 0x4a41f185208017 0xa54000852b0a1e 0x129c10984f303b2 0xae00280670002) (w 0x13cc30b84870a41 0xac04d82130a1e 0x12fc000852b0b8e 0x1464104800500ce)) (q (w 0x135400280010016 0x14c41c98531072a 0x33405080e8800b 0x70c063800b804a) (w 0x85c2cb8027045e 0x5404c819d0756 0x40ce8017000a 0x6740028017000e))) (q (q (w 0x9613b8306802f 0x4940ad800d0025 0xbc2a481430832 0x16dc05780d1020a) (w 0x72c0e48379080a 0x152c21783eb0a8a 0x13cc20f84250772 0x13540f781810126)) (q (w 0x8841098597006a 0xc02006c34f074e 0x3400240138182 0x18c29580170002) (w 0x3402684a4801b 0x15b2006c5330002 0x101424980d105ba 0x15140e582610b6e))))) (q (q (q (q (w 0x13cc084854b085e 0x7b420f84250786 0xdb40c085cb01e2 0xd1c20140178226) (w 0xd3c07881ed05c6 0x404003852b09aa 0x404009402b8002 0x1401582cd0002)) (q (w 0x14cc031800d094a 0xc7400e40098012 0x17bc231400d853a 0x62404185b70286) (w 0x12142a5841509e6 0xe9c00683b108f6 0xd4109834f0442 0x14ac00084e90b2e))) (q (q (w 0x240028001042a 0x21c023401380c6 0x147423e8007057e 0x5c03083b109aa) (w 0x17a401a84e9074e 0x34089834f06da 0x14ac10982150b2e 0x4c00480050002)) (q (w 0xa6428c400780c6 0x68408b805f00fa 0x152c2a0826508c6 0x18423d847d0a42) (w 0xd400681890762 0xd3c109859709ea 0x14ac00084ed074e 0x240028007097e)))) (q (q (q (w 0x160018001042a 0x1dc00540078892 0x2f406780e48013 0x12c17c802305c6) (w 0x141c2db801f04ee 0x10ac2a583ed053a 0x107c21382750872 0x24c08a81d900ce)) (q (w 0x25401a84b909a6 0x2e2798189018a 0x11ea009c3ab01bd 0xec200bc189017e) (w 0x31428a801707ce 0x76401440178492 0x17c427084cb09be 0x7e1cc8016803b))) (q (q (w 0xc1401e83c90059 0x7400f82c50022 0x24279817906c2 0x8b42cb82130a56) (w 0xeac11283990456 0x6d400280070026 0x5c27940098002 0x6d400983990426)) (q (w 0x1400383ab06c2 0x5e000859702f2 0x36c26d81d70995 0xe641098017003b) (w 0x6d400280070026 0x97a004c0090002 0x2402182c504ce 0x260028001045a))))))) (q (q (q (q (q (w 0xeac004839b0385 0x410a8005000e 0x10a42ea84d48013 0x2200bc3b1090a) (w 0xe3c00240098006 0x8e03b8302803f 0xa74015c1eb09a9 0x40c004801d0062)) (q (w 0x4c00080190a56 0x40c252810d094a 0x13a2016c0490002 0x4c016800d0056) (w 0x7c10a83990a62 0x12401180190a56 0x165c0818009045e 0xe6c00080050426))) (q (q (w 0x119c26a4009800a 0x129417185150016 0xa42b1400b803a 0x9428a84d504ea) (w 0x74411081130016 0xa9c00e8189094a 0x7d410080f909e6 0x42005c39900c6)) (q (w 0x129400582c50796 0x2c00680168017 0x89c0038013018a 0x85410b85970452) (w 0x7d410080f909e6 0x14ac00280010012 0x13fc04680018006 0xbbc300810a800b)))) (q (q (q (w 0x1122003c2ad00ce 0x427f800507aa 0x260078532800b 0x14c2005c18f01ad) (w 0x3dc2cb400d80a2 0x242984011845e 0x16ca004c4490002 0x13c24284290abe)) (q (w 0x40028063055a 0x241cc85150a56 0x2402880008027 0x2c009c4d50026) (w 0x2c00785308017 0x2a4009400b8002 0x2e000800b079e 0x14d400d81bb0021))) (q (q (w 0x2c2248015097e 0x185c290400f800a 0x129c04d83170a1e 0x14d428c820901e6) (w 0x14ac26a800f0892 0x3e00580050002 0xb641b183df0675 0x97a009c059079a)) (q (w 0x8dc00980e301ea 0x9940658283050e 0x11f4034805b0a82 0x1354156810b0042) (w 0x5400085150112 0x14ac031834f0016 0x2e0078533000a 0x28a007c38f0a2d))))) (q (q (q (q (w 0x2c26a800f0442 0x1c28a4005800a 0x18c1a78001022a 0x2c00284d50a56) (w 0x135430f8020800b 0x42958063062a 0x1e224800b000a 0xae41c4818502d1)) (q (w 0x15c149819500ba 0x11f421483ef04ca 0x42c08a80e1090a 0x1c268849f0c3e) (w 0x112418a8063069e 0x2c000852b000a 0x16054821d0a66 0x5410b80270021))) (q (q (w 0x41e78008800f 0x161ce8001800a 0x2004c3910001 0xe7c000400b872e) (w 0x61aa8000801f 0x18a008c3b30975 0x32009c4e90876 0x284059400d8016)) (q (w 0x6604c8300802f 0x6e07d80fd04bd 0x6418182d3002d 0x5400381c30036) (w 0x1292003c00d0132 0xa8c13a807f0486 0x107c2a580b10a3a 0x44403c84e90026)))) (q (q (q (w 0x7b428a807b00c6 0x404c8221000a 0x73428540138a66 0x1454031811109d2) (w 0x13d2008c01103da 0xac41a9803b0426 0x13b428784bf0302 0x1c00980110a32)) (q (w 0x13540018005001a 0x1428a40038c5e 0x142c00080b0800f 0x11f4031851d035e) (w 0x8ec20f85370a96 0x1c0f7818104c6 0xc26a853309d2 0x14c4005800f001a))) (w 0x14c400280dd042a 0x12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2375672 : (runProg 5 (evenMask 217) (s2375672,get4 s2375672 0) p2375672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have good : Claims4 f s2375672 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1539,Z3401,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z497,Z2117,Z3862,Z497⟩,⟨Z803,Z2366,Z4076,Z803⟩,⟨(R u57 Z1239 57),(R u57 Z2923 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z187,Z1606,Z3564,Z187⟩,⟨Z588,Z2225,Z3952,Z588⟩,⟨Z895,(R (R Z2485 u111 111) u128 128),Z4145,Z895⟩,⟨(R (R Z1364 u28 28) u31 31),(R u122 (R u121 Z2982 121) 122),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1763 u97 97),Z3658,(R u71 Z366 71)⟩,⟨Z698,Z2254,Z3999,Z698⟩,⟨Z970,(R Z2567 u58 58),Z970,Z970⟩,⟨Z1441,(R u64 Z3160 64),Z1441,Z1441⟩⟩,⟨⟨Z453,(R u37 Z1910 37),Z3752,Z453⟩,⟨Z771,(R (R (R Z2325 u105 105) u111 111) u125 125),Z4041,Z771⟩,⟨Z1076,(R Z2699 u120 120),Z1076,Z1076⟩,⟨Z1511,Z3324,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1543,Z3437,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z519 u3 3),(R Z2140 u58 58),Z3868,(R Z519 u3 3)⟩,⟨(R u65 Z843 65),Z2371,Z4107,(R u65 Z843 65)⟩,⟨(R u57 Z1248 57),(R u57 Z2927 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z288,(R u95 Z1635 95),Z3570,Z288⟩,⟨Z597,Z2233,Z3963,Z597⟩,⟨Z903,(R u57 Z2497 57),Z4151,Z903⟩,⟨(R (R Z1391 u89 89) u123 123),(R u57 Z3015 57),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3670,(R u71 Z370 71)⟩,⟨Z702,Z2259,Z4015,Z702⟩,⟨(R Z992 u28 28),(R (R u115 (R Z2644 u113 113) 115) u123 123),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1469 u31 31),(R u122 Z3201 122),(R Z1469 u31 31),(R Z1469 u31 31)⟩⟩,⟨⟨Z460,(R u101 Z1934 101),Z3778,Z460⟩,⟨Z788,Z2336,(R (R Z4046 u56 56) u120 120),Z788⟩,⟨Z1127,Z2762,Z1127,Z1127⟩,⟨Z1516,Z3333,Z1516,Z1516⟩⟩⟩,⟨⟨⟨Z141,(R u95 Z1582 95),Z3472,Z141⟩,⟨(R Z541 u67 67),Z2193,Z3877,(R Z541 u67 67)⟩,⟨Z875,Z2381,Z4132,Z875⟩,⟨(R (R Z1310 u28 28) u58 58),(R u122 (R u121 Z2974 121) 122),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z1712,Z3591,(R u71 Z320 71)⟩,⟨Z609,Z2237,(R (R Z3976 u56 56) u120 120),Z609⟩,⟨Z915,Z2547,(R (R Z4162 u56 56) u120 120),Z915⟩,⟨Z1430,(R (R Z3076 u28 28) u58 58),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z418 65),Z1853,Z3712,(R u65 Z418 65)⟩,⟨(R u7 Z716 7),Z2266,Z4025,(R u7 Z716 7)⟩,⟨Z1017,Z2663,Z1017,Z1017⟩,⟨Z1500,(R u64 Z3277 64),Z1500,Z1500⟩⟩,⟨⟨Z477,Z1957,Z3823,Z477⟩,⟨Z795,Z2346,Z4053,Z795⟩,⟨Z1193,Z2798,Z1193,Z1193⟩,⟨Z1520,Z3351,Z1520,Z1520⟩⟩⟩,⟨⟨⟨Z161,(R u127 (R u95 Z1592 95) 127),Z3524,Z161⟩,⟨(R Z570 u28 28),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3943,(R Z570 u28 28)⟩,⟨Z882,Z2472,Z4138,Z882⟩,⟨(R (R Z1314 u28 28) u58 58),(R u122 (R u121 Z2978 121) 122),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z1732,Z3632,(R u7 Z339 7)⟩,⟨(R Z651 u69 69),Z2241,Z3991,(R Z651 u69 69)⟩,⟨Z928,(R Z2562 u58 58),Z928,Z928⟩,⟨Z1437,(R u57 Z3112 57),Z1437,Z1437⟩⟩,⟨⟨Z444,Z1870,Z3724,Z444⟩,⟨(R u95 (R u71 Z748 71) 95),Z2276,Z4032,(R u95 (R u71 Z748 71) 95)⟩,⟨Z1022,(R u115 Z2681 115),Z1022,Z1022⟩,⟨Z1506,Z3317,Z1506,Z1506⟩⟩,⟨⟨Z490,(R (R Z2060 u103 103) u120 120),Z3854,Z490⟩,⟨Z799,Z2358,Z4070,Z799⟩,⟨Z1220,(R u57 Z2919 57),Z1220,Z1220⟩,⟨Z1535,Z3384,Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1540,Z3425,(R u65 Z21 65)⟩,⟨Z499,Z2126,Z3863,Z499⟩,⟨Z804,Z2368,Z4077,Z804⟩,⟨(R u57 Z1242 57),(R u57 Z2924 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z247,(R (R Z1627 u28 28) u31 31),Z3566,Z247⟩,⟨Z593,Z2226,Z3953,Z593⟩,⟨Z897,(R (R Z2486 u111 111) u128 128),Z4147,Z897⟩,⟨(R Z1365 u28 28),(R u122 Z2998 122),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),Z1765,Z3663,(R u71 Z367 71)⟩,⟨Z699,Z2255,Z4000,Z699⟩,⟨Z974,(R Z2590 u113 113),Z974,Z974⟩,⟨Z1444,(R u64 Z3161 64),Z1444,Z1444⟩⟩,⟨⟨Z455,(R u37 Z1911 37),Z3756,Z455⟩,⟨Z782,Z2329,Z4042,Z782⟩,⟨Z1102,Z2753,Z1102,Z1102⟩,⟨Z1512,Z3325,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1546,Z3439,(R u1 Z36 1)⟩,⟨Z520,(R Z2141 u58 58),Z3874,Z520⟩,⟨(R (R Z859 u89 89) u113 113),Z2372,(R (R Z4110 u56 56) u120 120),(R (R Z859 u89 89) u113 113)⟩,⟨(R u57 Z1250 57),(R u57 Z2928 57),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨Z290,(R u95 Z1637 95),Z3572,Z290⟩,⟨Z598,Z2234,Z3964,Z598⟩,⟨Z904,Z2541,(R (R Z4154 u56 56) u120 120),Z904⟩,⟨Z1425,Z3052,Z1425,Z1425⟩⟩,⟨⟨Z386,Z1818,Z3707,Z386⟩,⟨Z703,Z2260,Z4017,Z703⟩,⟨(R Z994 u28 28),Z2647,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1470 u31 31),(R u122 Z3203 122),(R Z1470 u31 31),(R Z1470 u31 31)⟩⟩,⟨⟨Z467,(R u101 Z1935 101),Z3780,Z467⟩,⟨Z790,Z2340,Z4047,Z790⟩,⟨Z1128,Z2770,Z1128,Z1128⟩,⟨Z1517,Z3335,Z1517,Z1517⟩⟩⟩,⟨⟨⟨Z155,(R u127 (R u95 Z1583 95) 127),Z3512,Z155⟩,⟨(R Z545 u67 67),Z2194,Z3881,(R Z545 u67 67)⟩,⟨Z877,(R (R Z2406 u39 39) u63 63),Z4133,Z877⟩,⟨(R (R Z1311 u28 28) u58 58),(R u122 (R u121 Z2975 121) 122),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z1726,Z3613,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨Z629,Z2238,Z3977,Z629⟩,⟨Z917,Z2548,(R (R Z4163 u56 56) u120 120),Z917⟩,⟨Z1431,(R u122 Z3094 122),Z1431,Z1431⟩⟩,⟨⟨(R u65 Z424 65),Z1866,Z3713,(R u65 Z424 65)⟩,⟨(R u7 Z723 7),Z2267,Z4026,(R u7 Z723 7)⟩,⟨Z1018,Z2667,Z1018,Z1018⟩,⟨Z1501,(R u64 Z3280 64),Z1501,Z1501⟩⟩,⟨⟨Z478,Z2011,Z3830,Z478⟩,⟨Z796,Z2348,(R (R Z4061 u56 56) u120 120),Z796⟩,⟨Z1199,Z2799,Z1199,Z1199⟩,⟨Z1529,Z3359,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u127 (R u95 Z1595 95) 127),Z3531,(R Z164 u3 3)⟩,⟨(R Z572 u28 28),(R (R Z2220 u105 105) u123 123),Z3945,(R Z572 u28 28)⟩,⟨Z884,Z2476,Z4140,Z884⟩,⟨(R Z1335 u89 89),(R u122 (R u121 Z2979 121) 122),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1734 u33 33),Z3635,(R u71 Z361 71)⟩,⟨Z652,Z2242,(R (R Z3995 u56 56) u120 120),Z652⟩,⟨(R u115 Z947 115),(R Z2563 u58 58),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1438,(R u57 Z3123 57),Z1438,Z1438⟩⟩,⟨⟨Z450,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3733,Z450⟩,⟨Z758,(R u37 Z2278 37),Z4034,Z758⟩,⟨(R Z1046 u5 5),(R u115 Z2682 115),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1507,Z3319,Z1507,Z1507⟩⟩,⟨⟨Z491,(R u57 Z2067 57),Z3858,Z491⟩,⟨Z800,Z2359,Z4071,Z800⟩,⟨Z1222,(R u57 Z2920 57),Z1222,Z1222⟩,⟨Z1536,Z3386,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1541,Z3432,(R u65 Z22 65)⟩,⟨Z503,Z2135,Z3864,Z503⟩,⟨(R u1 Z823 1),Z2369,Z4105,(R u1 Z823 1)⟩,⟨(R u57 Z1244 57),(R u57 Z2925 57),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨(R Z269 u5 5),(R u95 Z1633 95),Z3568,(R Z269 u5 5)⟩,⟨Z594,Z2227,(R (R Z3956 u56 56) u120 120),Z594⟩,⟨Z901,(R Z2487 u128 128),(R (R Z4149 u56 56) u120 120),Z901⟩,⟨(R u95 Z1373 95),(R u57 Z3002 57),(R u95 Z1373 95),(R u95 Z1373 95)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z3665,(R u71 Z368 71)⟩,⟨Z700,Z2256,(R (R Z4013 u56 56) u120 120),Z700⟩,⟨Z980,(R u119 (R u115 Z2626 115) 119),Z980,Z980⟩,⟨Z1445,(R u64 Z3172 64),Z1445,Z1445⟩⟩,⟨⟨Z456,(R u101 Z1932 101),Z3763,Z456⟩,⟨Z783,Z2330,Z4043,Z783⟩,⟨Z1123,Z2758,Z1123,Z1123⟩,⟨Z1513,Z3328,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1551,Z3456,(R u1 Z39 1)⟩,⟨Z522,(R Z2142 u58 58),Z3875,Z522⟩,⟨Z864,Z2375,Z4111,Z864⟩,⟨(R u57 Z1251 57),(R (R u57 Z2929 57) u58 58),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z293,(R u95 Z1638 95),Z3574,Z293⟩,⟨Z599,Z2235,Z3965,Z599⟩,⟨Z905,Z2542,Z4155,Z905⟩,⟨Z1427,(R u64 Z3057 64),Z1427,Z1427⟩⟩,⟨⟨Z410,Z1834,Z3708,Z410⟩,⟨Z704,Z2261,Z4018,Z704⟩,⟨(R Z996 u28 28),Z2661,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u95 Z1487 95),(R (R Z3208 u125 125) u128 128),(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩,⟨⟨Z469,(R u101 Z1937 101),Z3782,Z469⟩,⟨Z791,Z2341,Z4048,Z791⟩,⟨(R u7 Z1141 7),Z2771,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1518,Z3337,Z1518,Z1518⟩⟩⟩,⟨⟨⟨Z158,(R u127 (R u95 Z1586 95) 127),Z3515,Z158⟩,⟨Z546,Z2205,Z3890,Z546⟩,⟨Z879,Z2435,(R (R Z4136 u56 56) u120 120),Z879⟩,⟨(R (R Z1312 u28 28) u58 58),(R u122 (R u121 Z2976 121) 122),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z334,Z1727,Z3616,Z334⟩,⟨Z631,Z2239,Z3978,Z631⟩,⟨Z919,Z2553,Z4165,Z919⟩,⟨Z1432,(R (R Z3103 u123 123) u128 128),Z1432,Z1432⟩⟩,⟨⟨Z440,Z1868,Z3715,Z440⟩,⟨(R u95 (R u71 Z739 71) 95),Z2268,(R (R Z4030 u56 56) u120 120),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1020,(R u115 Z2676 115),Z1020,Z1020⟩,⟨Z1504,(R u64 Z3283 64),Z1504,Z1504⟩⟩,⟨⟨Z480,Z2052,Z3833,Z480⟩,⟨Z797,Z2353,Z4063,Z797⟩,⟨(R Z1206 u56 56),(R (R Z2800 u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1530,Z3372,Z1530,Z1530⟩⟩⟩,⟨⟨⟨Z184,(R u127 (R u95 Z1598 95) 127),Z3550,Z184⟩,⟨Z575,Z2223,Z3948,Z575⟩,⟨Z891,(R (R Z2482 u111 111) u128 128),(R (R Z4143 u56 56) u120 120),Z891⟩,⟨Z1341,(R u122 (R u121 Z2980 121) 122),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z364 71),(R Z1735 u33 33),Z3644,(R u71 Z364 71)⟩,⟨Z678,Z2243,Z3996,Z678⟩,⟨(R u115 Z952 115),(R Z2565 u58 58),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1439,(R u57 Z3124 57),Z1439,Z1439⟩⟩,⟨⟨Z451,(R u101 Z1891 101),Z3739,Z451⟩,⟨Z769,(R u37 Z2285 37),Z4035,Z769⟩,⟨Z1054,(R u115 Z2683 115),Z1054,Z1054⟩,⟨Z1509,Z3321,Z1509,Z1509⟩⟩,⟨⟨Z493,(R u57 Z2070 57),Z3859,Z493⟩,⟨Z801,Z2361,Z4072,Z801⟩,⟨Z1225,(R u57 Z2921 57),Z1225,Z1225⟩,⟨Z1537,Z3388,Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1542,Z3433,(R u65 Z31 65)⟩,⟨Z512,(R Z2138 u58 58),Z3866,Z512⟩,⟨(R u65 Z840 65),Z2370,Z4106,(R u65 Z840 65)⟩,⟨(R u57 Z1245 57),(R u57 Z2926 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z287,(R u95 Z1634 95),Z3569,Z287⟩,⟨Z595,Z2230,Z3958,Z595⟩,⟨Z902,(R u57 Z2493 57),Z4150,Z902⟩,⟨(R u95 Z1384 95),(R u57 Z3003 57),(R u95 Z1384 95),(R u95 Z1384 95)⟩⟩,⟨⟨(R u71 Z369 71),(R u115 Z1799 115),Z3666,(R u71 Z369 71)⟩,⟨Z701,Z2257,Z4014,Z701⟩,⟨Z986,(R u115 Z2630 115),Z986,Z986⟩,⟨Z1446,(R Z3183 u58 58),Z1446,Z1446⟩⟩,⟨⟨Z459,(R u101 Z1933 101),Z3776,Z459⟩,⟨Z787,Z2335,Z4044,Z787⟩,⟨Z1126,Z2760,Z1126,Z1126⟩,⟨Z1515,Z3331,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u95 Z1580 95),Z3469,(R u65 Z69 65)⟩,⟨Z529,(R Z2143 u58 58),Z3876,Z529⟩,⟨Z873,Z2378,Z4112,Z873⟩,⟨Z1288,(R u122 (R u121 Z2973 121) 122),Z1288,Z1288⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1658 u128 128),Z3589,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z605,Z2236,Z3973,Z605⟩,⟨Z907,Z2544,Z4156,Z907⟩,⟨Z1429,(R u64 Z3058 64),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z415 65),Z1844,Z3710,(R u65 Z415 65)⟩,⟨(R u7 Z710 7),Z2262,Z4019,(R u7 Z710 7)⟩,⟨Z1008,Z2662,Z1008,Z1008⟩,⟨(R (R Z1498 u89 89) u125 125),(R u64 Z3276 64),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨Z472,(R u101 Z1939 101),Z3783,Z472⟩,⟨Z794,Z2342,Z4050,Z794⟩,⟨Z1187,Z2773,Z1187,Z1187⟩,⟨Z1519,Z3339,Z1519,Z1519⟩⟩⟩,⟨⟨⟨Z160,(R u127 (R u95 Z1589 95) 127),Z3519,Z160⟩,⟨(R Z569 u28 28),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3940,(R Z569 u28 28)⟩,⟨Z880,Z2439,Z4137,Z880⟩,⟨(R Z1313 u58 58),(R u122 (R u121 Z2977 121) 122),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z1729,Z3620,(R u7 Z335 7)⟩,⟨Z635,Z2240,Z3982,Z635⟩,⟨Z922,Z2557,Z922,Z922⟩,⟨Z1434,(R u57 Z3111 57),Z1434,Z1434⟩⟩,⟨⟨Z443,Z1869,Z3716,Z443⟩,⟨(R u71 Z742 71),Z2269,Z4031,(R u71 Z742 71)⟩,⟨Z1021,(R u115 Z2677 115),Z1021,Z1021⟩,⟨Z1505,(R u64 (R (R Z3288 u56 56) u63 63) 64),Z1505,Z1505⟩⟩,⟨⟨Z483,Z2055,Z3841,Z483⟩,⟨Z798,Z2356,Z4067,Z798⟩,⟨Z1219,(R (R Z2802 u117 117) u120 120),Z1219,Z1219⟩,⟨Z1534,Z3382,Z1534,Z1534⟩⟩⟩,⟨⟨⟨Z185,(R u95 (R Z1600 u87 87) 95),Z3563,Z185⟩,⟨Z580,Z2224,Z3951,Z580⟩,⟨Z892,(R (R Z2484 u111 111) u128 128),Z4144,Z892⟩,⟨(R (R Z1363 u28 28) u31 31),(R u122 (R u121 Z2981 121) 122),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1762 u97 97),Z3645,(R u71 Z365 71)⟩,⟨Z697,Z2250,Z3997,Z697⟩,⟨(R (R Z964 u67 67) u87 87),(R Z2566 u58 58),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1440,Z3158,Z1440,Z1440⟩⟩,⟨⟨Z452,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3746,Z452⟩,⟨Z770,Z2299,Z4038,Z770⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z2693,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1510,Z3322,Z1510,Z1510⟩⟩,⟨⟨Z496,(R u57 Z2074 57),Z3861,Z496⟩,⟨Z802,Z2365,(R (R Z4075 u56 56) u120 120),Z802⟩,⟨(R (R Z1233 u87 87) u120 120),(R u57 Z2922 57),(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨Z1538,Z3390,Z1538,Z1538⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2375672 ok2375672)
