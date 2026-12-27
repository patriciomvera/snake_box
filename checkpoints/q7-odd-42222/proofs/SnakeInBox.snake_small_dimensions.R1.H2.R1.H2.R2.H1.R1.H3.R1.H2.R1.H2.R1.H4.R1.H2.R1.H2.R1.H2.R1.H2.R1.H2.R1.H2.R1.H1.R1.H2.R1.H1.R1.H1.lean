import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 15033983072) (lf 56628540137507) (lf 56628540137507)) (lf 1630403) (lf 13134568226422340206628)) (node (node (lf 1302673) (lf 3539313) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 17047683192) (lf 7449468971) (lf 7449468971)) (lf 14832771277) (lf 1117020816129425576)) (node (node (lf 963857191810515078) (lf 12885426200) (lf 963857191810515078) (lf 963857191810515078)) (lf 99517749035156) (lf 103367511432038939215151126) (lf 8121147479)) (node (node (lf 18144022470681) (lf 102266661453876) (lf 18144022470681) (lf 18144022470681)) (lf 33538661785629) (lf 68725987057749) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 13422690376) (lf 1384489) (lf 1384489)) (lf 125907571875973) (lf 1892455)) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (lf 62126769446959) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 32437673631771) (lf 98966515908636) (lf 32437673631771) (lf 32437673631771)) (lf 3691421721) (lf 66526963769431) (lf 8389615723)) (node (node (lf 106113677893777) (lf 13087719478) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 139103322218709) (lf 3440925))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 2080975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 57729796874309) (lf 1071983720075411622)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 5704933395) (lf 13503516619794991923246)) (node (node (lf 18143888236557) (lf 138548935098396) (lf 18143888236557) (lf 18143888236557)) (lf 8120705049) (lf 119311441764553) (lf 17114710206)) (node (node (lf 15235080355) (lf 12482895930) (lf 15235080355) (lf 15235080355)) (lf 140200686117051) (lf 53332690001951) (lf 3391789))) (node (node (node (lf 900799099506311300) (lf 3424615) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 15033303136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 117110136283283) (lf 15301640199) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 12544200349672429731908) (lf 1007735)) (node (node (lf 8117288054694580748428) (lf 126455112319016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 8255152219) (lf 3187075)) (node (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 8657575999) (lf 123709555343520) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 1597552) (lf 100616656707747) (lf 100616656707747)) (lf 55530505183301) (lf 130307766132963)) (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 13758931085) (lf 7449960491)) (node (node (lf 1677910037) (lf 647192) (lf 1677910037) (lf 1677910037)) (lf 4228309031) (lf 119311441649815) (lf 7986667575)) (node (node (lf 53328528793625) (lf 109963242962996) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 68725987057693) (lf 3162383))) (node (node (node (lf 78582687194285503361908741) (lf 3539285) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 92919941079177) (lf 14227767375) (lf 92919941079177) (lf 92919941079177)) (lf 8412634141899923931268) (lf 108203214782563847118569510)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 53331750363153) (lf 59930162339885)) (node (node (lf 10404368998033204142098) (lf 10469531676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705079) (lf 66526426882073) (lf 8255135803)) (node (node (lf 1008894837821505680) (lf 116560447045686) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971885) (lf 139103322218653) (lf 3162407))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 95669055742114) (lf 14227996756) (lf 95669055742114) (lf 95669055742114)) (lf 99135754527527676485877768) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 12483354682) (lf 46731190509587) (lf 46731190509587)) (lf 864788446912512144) (lf 14698586323) (lf 139654017433774)) (node (node (lf 85835946946058649289785356) (lf 100066832859176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94905178124558541550665770) (lf 136903762043081) (lf 70926889590897)) (node (node (lf 55528088969251) (lf 123157785346106) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 1843297) (lf 3326257))) (node (node (node (lf 9887797112474236461060) (lf 3391851) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103915460059301) (lf 126459138850916) (lf 103915460059301) (lf 103915460059301)) (lf 12175328519692063703106) (lf 66527500509225)) (node (node (lf 117110136283269) (lf 16643981319) (lf 117110136283269) (lf 117110136283269)) (lf 12550824099) (lf 12544200349672429617172) (lf 1007715)) (node (node (lf 4228112411) (lf 17047027752) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 6107586587) (lf 3285391)) (node (node (lf 95119098552453) (lf 126456722931776) (lf 95119098552453) (lf 95119098552453)) (lf 106115691323553) (lf 7181475939) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 16913031292) (lf 127005875314855) (lf 127005875314855)) (lf 55531042021381) (lf 130307766132901)) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 663631) (lf 68727060930667)) (node (node (lf 2214797333) (lf 15301640216) (lf 2214797333) (lf 2214797333)) (lf 105015642742935) (lf 972895731106496662) (lf 8121032793)) (node (node (lf 53328528777233) (lf 123157382692916) (lf 53328528777233) (lf 53328528777233)) (lf 103916399665325) (lf 68725718491165) (lf 3358995))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957412) (lf 15301640271) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 127008023060679) (lf 131407277777063)) (node (node (lf 10403094675) (lf 3244417) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 101553901283135817486237712) (lf 139104127393965)) (node (node (lf 102814874558611) (lf 13892812828) (lf 102814874558611) (lf 102814874558611)) (lf 4362510377) (lf 66526426865737) (lf 14020102025499227422780)) (node (node (lf 2886000675) (lf 12214730806) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 139103053652125) (lf 3375401))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 123159664394326) (lf 26941055131685) (lf 26941055131685)) (lf 119311039013061) (lf 62129454243881)) (node (node (lf 46731190542357) (lf 13422362631) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 14698569875) (lf 70926084186193)) (node (node (lf 88521223397517) (lf 13087604776) (lf 88521223397517) (lf 88521223397517)) (lf 105016045559979) (lf 136904298930377) (lf 70926889525313)) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 106390194929471084095537232) (lf 3506485))) (node (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 17047519332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119860593524930) (lf 136904835915977)) (node (node (lf 30238247673875) (lf 2080775) (lf 30238247673875) (lf 30238247673875)) (lf 3557072917) (lf 121510599237781) (lf 811059)) (node (node (lf 6375858207) (lf 13087637548) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 14698569883) (lf 3416479)) (node (node (lf 125905424130181) (lf 17047224384) (lf 125905424130181) (lf 125905424130181)) (lf 869299194305052832) (lf 15504023779) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 116561655005256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747322053) (lf 1062977070778040484)) (node (node (lf 10805715081) (lf 3539321) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 1712335) (lf 68726792478765)) (node (node (lf 5972959257) (lf 16912449560) (lf 5972959257) (lf 5972959257)) (lf 100617260679318) (lf 48934106603593) (lf 2040024)) (node (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021037) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 16644694136) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 1071984270166999238)) (node (node (lf 14161207443) (lf 10470088732) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 941365585509941392) (lf 138554371571884)) (node (node (lf 981871590655615122) (lf 125354795368476) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120606761) (lf 53332287234073) (lf 16980476092)) (node (node (lf 12013838499) (lf 105565599039546) (lf 12013838499) (lf 12013838499)) (lf 11732417495893667069982) (lf 9298167940976811278492) (lf 3522857))) (node (node (node (lf 92918464454789) (lf 3506533) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723173) (lf 138552827412566) (lf 59927477723173) (lf 59927477723173)) (lf 7969930299079227113608) (lf 62129454227529)) (node (node (lf 46732801187861) (lf 14227767303) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 51132995624981) (lf 111225344864161882050265136)) (node (node (lf 121506840682645) (lf 116559507521576) (lf 121506840682645) (lf 121506840682645)) (lf 855787295844221082) (lf 1117015867454570696) (lf 70926620958785)) (node (node (lf 55528357404677) (lf 13087801408) (lf 55528357404677) (lf 55528357404677)) (lf 9371810785588483047582) (lf 123709890961569) (lf 3424567))) (node (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 16643981424) (lf 3288719403) (lf 3288719403)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 100615985488019) (lf 11543085080) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 990909030104334484) (lf 1859763)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (lf 68723839311925) (lf 53332555816989) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 14227767363) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 581699) (lf 1876069) (lf 3227973))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 15301640259) (lf 56628540203047) (lf 56628540203047)) (lf 1728707) (lf 13134550210374361710628)) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 17047715964) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 1049465172316979368)) (node (node (lf 963870385950048390) (lf 548888) (lf 963870385950048390) (lf 963870385950048390)) (lf 846776247694688404) (lf 103367511405016791359471638) (lf 8121147447)) (node (node (lf 35736342749213) (lf 105565196386356) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810925) (lf 53332555767837) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 136352864600136) (lf 57727649128487) (lf 57727649128487)) (lf 125908377247941) (lf 108203214782563847118798918)) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 32437539397651) (lf 100066027552796) (lf 32437539397651) (lf 32437539397651)) (lf 8120623157) (lf 53332287348761) (lf 8389615707)) (node (node (lf 123705863938193) (lf 109963377180726) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472877) (lf 123709890928797) (lf 3522845))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 10994736881380318601250) (lf 117661971955796) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 44535120437257) (lf 1908841)) (node (node (lf 15944596496403) (lf 12080701492) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 6107619411) (lf 140203773452463)) (node (node (lf 51129237069837) (lf 17046929436) (lf 51129237069837) (lf 51129237069837)) (lf 8120508441) (lf 136903762043093) (lf 2089150)) (node (node (lf 8338730055520019054755) (lf 13893058618) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691372719) (lf 52232909938719) (lf 3440941))) (node (node (node (lf 24740957921293) (lf 3457383) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 136354475212896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 647245) (lf 66528037642313)) (node (node (lf 99516339626117) (lf 15301927012) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 12544200349672429731860) (lf 974947)) (node (node (lf 8117414157133615939732) (lf 11275206696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 6241869851) (lf 3195139)) (node (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (lf 4362477601) (lf 1013430876934635680) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 16643981379) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 128108474425509)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 15906611405) (lf 109412288176133265261609002)) (node (node (lf 18143619768329) (lf 14227767320) (lf 18143619768329) (lf 18143619768329)) (lf 3691307031) (lf 118211661586583) (lf 2039929)) (node (node (lf 35736342732825) (lf 12080242740) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 68725718556749) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 14228774996) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 131407277777123)) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 62127843385361) (lf 68726792233005)) (node (node (lf 10404369013426501148690) (lf 13087506460) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691323417) (lf 53332287332425) (lf 2072701)) (node (node (lf 1008911880453079184) (lf 117659958689846) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 139100905971869) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 102266259734699) (lf 136353669906516) (lf 102266259734699) (lf 102266259734699)) (lf 99135754527527676485861384) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 12885426183) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 14295916691) (lf 70926084202605)) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665754) (lf 123709622493385) (lf 70926889590881)) (node (node (lf 55528357404707) (lf 125356808634426) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117023) (lf 53332690051153) (lf 3375413))) (node (node (node (lf 9887797121270329483268) (lf 3441003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130303739125925) (lf 15301738596) (lf 130303739125925) (lf 130303739125925)) (lf 1679555) (lf 136904835916005)) (node (node (lf 810733704834072708) (lf 16644104312) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824083) (lf 121510599237843) (lf 1007699)) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 104576584825608357357961242) (lf 3293443)) (node (node (lf 125905692598437) (lf 12885819456) (lf 125905692598437) (lf 125905692598437)) (lf 869299194305052832) (lf 6778806307) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 2080835) (lf 100617059360931) (lf 100617059360931)) (lf 97926090784102505085681668) (lf 128108474179749)) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 647239) (lf 62129722712109)) (node (node (lf 1677893641) (lf 15435874328) (lf 1677893641) (lf 1677893641)) (lf 855784546461073558) (lf 118211594469526) (lf 13872528070710259417176)) (node (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665309) (lf 123709890978005) (lf 3522835))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 15435874383) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7896134315035445444742) (lf 131407143526599)) (node (node (lf 12013707411) (lf 196615) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 123709085556937) (lf 138554371768524)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (lf 4362510361) (lf 48933972287513) (lf 14020088513050138345532)) (node (node (lf 87650737709102135901454371) (lf 136351656640566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 9298167940976811344076) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350181) (lf 125358687682646) (lf 33538393350181) (lf 33538393350181)) (lf 128107668906181) (lf 66527500755017)) (node (node (lf 46730922074117) (lf 13422878792) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 8043744303020015894674) (lf 62129722499121)) (node (node (lf 103914654638235) (lf 109962437656616) (lf 103914654638235) (lf 103914654638235)) (lf 105015911211163) (lf 1008925627905638600) (lf 70926889394241)) (node (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 106390194929471084095537184) (lf 3522869))) (node (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 15435956326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5436448837) (lf 136904835915945)) (node (node (lf 47830433718291) (lf 2080903) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 990910679573217476) (lf 679987)) (node (node (lf 10805829787) (lf 11543371820) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 120960977617050) (lf 3449251)) (node (node (lf 99517413499013) (lf 13422362691) (lf 99517413499013) (lf 99517413499013)) (lf 106115624206496) (lf 15369789603) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 117661166649416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112713432342661) (lf 1044961022799544484)) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 1695943) (lf 68727060930661)) (node (node (lf 84628054144109948558278664) (lf 2080792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104465886920854) (lf 66526426882133) (lf 16712007896)) (node (node (lf 106113677910173) (lf 17047126068) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138605) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 16912449615) (lf 32438747504683) (lf 32438747504683)) (lf 44535120453701) (lf 1071984270166999206)) (node (node (lf 12013756563) (lf 11274616839) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 1728595) (lf 1957999)) (node (node (lf 981886983952629915) (lf 126454307012636) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120606745) (lf 66526963769369) (lf 16980345020)) (node (node (lf 15235063971) (lf 12482797626) (lf 15235063971) (lf 15235063971)) (lf 106115691405495) (lf 9298167940976408625308) (lf 3195179))) (node (node (node (lf 110512261111941) (lf 3539301) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 17047404630) (lf 59926403915789) (lf 59926403915789)) (lf 8560226109437932765320) (lf 62129454227497)) (node (node (lf 46732801122309) (lf 14228185172) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 46734814781461) (lf 111225898279995991998988336)) (node (node (lf 103914654638221) (lf 117659019165736) (lf 103914654638221) (lf 103914654638221)) (lf 855787295844155546) (lf 1794139) (lf 70926084087873)) (node (node (lf 55528894275589) (lf 109964048269376) (lf 55528894275589) (lf 55528894275589)) (lf 9371806279240076607646) (lf 123709823844560) (lf 3359035))) (node (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 16912449648) (lf 3288719399) (lf 3288719399)) (lf 5167947789) (lf 128108474212521)) (node (node (lf 118209782145171) (lf 12080021528) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 990910679573102740) (lf 1728691)) (node (node (lf 12819095707) (lf 138550008840236) (lf 12819095707) (lf 12819095707)) (lf 35738221912093) (lf 68725718605909) (lf 3522821)) (node (node (lf 1368103) (lf 14228676692) (lf 1368103) (lf 1368103)) (lf 680003) (lf 59930162520101) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 15302418532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1859779) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 14832738501) (lf 7449960547)) (node (node (lf 963870386419851398) (lf 1597464) (lf 963870386419851398) (lf 963870386419851398)) (lf 103366241058964) (lf 103367511432038939215052822) (lf 7986798679)) (node (node (lf 53328528793629) (lf 12080144436) (lf 53328528793629) (lf 53328528793629)) (lf 68723570810909) (lf 68725987057741) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 89464347790445215167578120) (lf 138551887888456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377182341) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (lf 4362526761) (lf 66526426882121) (lf 8389615675)) (node (node (lf 123708011454621) (lf 12214460470) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 139103322218701) (lf 3359011))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485877828) (lf 62129454243941)) (node (node (lf 46730922074131) (lf 12214919222) (lf 46730922074131) (lf 46730922074131)) (lf 797232803100295312) (lf 5839151123) (lf 139654017630414)) (node (node (lf 51129505521677) (lf 94569274638376) (lf 51129505521677) (lf 51129505521677)) (lf 1531963) (lf 123709622509769) (lf 17114710206)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 12913153249393756454942) (lf 3457325))) (node (node (node (lf 24740957888517) (lf 3506535) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390292645) (lf 138553498501216) (lf 97318390292645) (lf 97318390292645)) (lf 745551) (lf 66528037642281)) (node (node (lf 117108525670533) (lf 917511) (lf 117108525670533) (lf 117108525670533)) (lf 12282388643) (lf 12544182333624451366932) (lf 974931)) (node (node (lf 8117414157133615939724) (lf 136350717116456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 8255168603) (lf 3227907)) (node (node (lf 125906229436579) (lf 123158187999296) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228421268288176160) (lf 1859683) (lf 3326271)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 16644595832) (lf 100617059377319) (lf 100617059377319)) (lf 55530236715013) (lf 125909316706469)) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 14832738445) (lf 1941613)) (node (node (lf 2214797335) (lf 14362001432) (lf 2214797335) (lf 2214797335)) (lf 93696104730988573316399126) (lf 118761685926086) (lf 8121147497)) (node (node (lf 53328528777241) (lf 116560312827956) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 51132995575837) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 14362001487) (lf 128104984289445) (lf 128104984289445)) (lf 56630687899719) (lf 128108608643239)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672337) (lf 62128917192721) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 109961632350236) (lf 87421711769747) (lf 87421711769747)) (lf 8120623145) (lf 66526963769429) (lf 14020102025499227553884)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (lf 139100905906333) (lf 121510330736797) (lf 3227943))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 102266259726498) (lf 138552693194836) (lf 102266259726498) (lf 102266259726498)) (lf 128107668906183) (lf 66528037642343)) (node (node (lf 15944596496389) (lf 12886007872) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 14698602707) (lf 62129856946257)) (node (node (lf 85837127663781805736230924) (lf 105564391079976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124558541550600218) (lf 136904298930389) (lf 70926889590849)) (node (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309471) (lf 53332555800657) (lf 3424565))) (node (node (node (lf 95117487743109) (lf 3162479) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 136354743648356) (lf 130304007577765) (lf 130304007577765)) (lf 1794253) (lf 128108608659657)) (node (node (lf 954848892909928580) (lf 16912449543) (lf 954848892909928580) (lf 954848892909928580)) (lf 6863008549520194945170) (lf 119311307530437) (lf 1007667)) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 14832853203) (lf 3326211)) (node (node (lf 99517145063557) (lf 136352327729216) (lf 99517145063557) (lf 99517145063557)) (lf 106115624304816) (lf 7181492323) (lf 3473729)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 2080963) (lf 127005875298467) (lf 127005875298467)) (lf 97926681079912863791333380) (lf 130307497435301)) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (lf 16040583343) (lf 778319) (lf 68726792478821)) (node (node (lf 2214797321) (lf 917528) (lf 2214797321) (lf 2214797321)) (lf 104465887019174) (lf 1777753) (lf 16712007896)) (node (node (lf 35736342700049) (lf 12080513076) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021045) (lf 139103322218715) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915957384) (lf 917583) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8486430125394151096454) (lf 131407143526567)) (node (node (lf 14161191059) (lf 1105944) (lf 14161191059) (lf 14161191059)) (lf 91880723694654925561987088) (lf 123709085556881) (lf 138554371768492)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (lf 8120705077) (lf 66526426865689) (lf 14020102025498287898684)) (node (node (lf 11208532131) (lf 138550679928886) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 8265136760400524181660) (lf 3424553))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 14362214486) (lf 26941055082509) (lf 26941055082509)) (lf 119310502109321) (lf 57731273269289)) (node (node (lf 46732801155093) (lf 1105999) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 1744981) (lf 111225898279995991999184976)) (node (node (lf 121506840682651) (lf 11274936360) (lf 121506840682651) (lf 121506840682651)) (lf 102816351084699) (lf 1117015867454570708) (lf 70926621089889)) (node (node (lf 55528088969221) (lf 17047175226) (lf 55528088969221) (lf 55528088969221)) (lf 7084410014100092207262) (lf 106390194929471083827036192) (lf 3359031))) (node (node (node (lf 918828892453707908) (lf 3375473) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8707709974640019669132) (lf 138553901154406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6241787981) (lf 128108608430249)) (node (node (lf 47830836387863) (lf 10469212184) (lf 47830836387863) (lf 47830836387863)) (lf 11363464594523139899412) (lf 990910679573217428) (lf 13651140118577370775602)) (node (node (lf 10805829783) (lf 116559775957036) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 1810525) (lf 3482023)) (node (node (lf 125906229502117) (lf 13423370312) (lf 125906229502117) (lf 125906229502117)) (lf 106115489988768) (lf 15504007331) (lf 3178821)))) (node (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447494) (lf 123158724870216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (lf 62125695688749) (lf 1958095) (lf 62129722662989)) (node (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (lf 4362526773) (lf 48934106603545) (lf 16712007896)) (node (node (lf 123705863954589) (lf 102266795671606) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 73735) (lf 3244383) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 16913129596) (lf 32438613270563) (lf 32438613270563)) (lf 44535120453641) (lf 1044962122311188646)) (node (node (lf 14161240211) (lf 11275395112) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 5839167571) (lf 62129856929895)) (node (node (lf 981886983952621714) (lf 10469900316) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362412057) (lf 66526426767385) (lf 139104060407996)) (node (node (lf 11476983971) (lf 13087752250) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 3359079) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307651620) (lf 125359358771296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 99516339626131) (lf 14362001415) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 51133264076869) (lf 111225898279995991730552880)) (node (node (lf 121508719763613) (lf 123156577386536) (lf 121508719763613) (lf 121508719763613)) (lf 846779546229620890) (lf 6376104027) (lf 14167680478939081080896)) (node (node (lf 95119098552483) (lf 12885549120) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 123709823844512) (lf 3391803))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 2080880) (lf 7449485359) (lf 7449485359)) (lf 100344827939109294114897932) (lf 136904835670185)) (node (node (lf 118209782210711) (lf 12214255640) (lf 118209782210711) (lf 118209782210711)) (lf 103366241173668) (lf 1761367) (lf 15168323762)) (node (node (lf 12819095703) (lf 17047060524) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 51133398294557) (lf 3547567)) (node (node (lf 56627600613411) (lf 14362001475) (lf 56627600613411) (lf 56627600613411)) (lf 811075) (lf 59930162274341) (lf 3162439))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 15435874371) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 13134568226422339960868)) (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 15906480325) (lf 8255299691)) (node (node (lf 13745439023113) (lf 13422362648) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 119311441748119) (lf 7986798647)) (node (node (lf 35736342749209) (lf 13087703092) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 53332555702301) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 17047289928) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 108203214755541699262988326)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 105563585773596) (lf 50031738707987) (lf 50031738707987)) (lf 4362526745) (lf 48934106505241) (lf 8255266875)) (node (node (lf 123708011454609) (lf 13893025846) (lf 123708011454609) (lf 123708011454609)) (lf 103915996946589) (lf 123709890863261) (lf 3391779))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527523827993837576) (lf 66527500755045)) (node (node (lf 29139004465171) (lf 12482723847) (lf 29139004465171) (lf 29139004465171)) (lf 864788446912544912) (lf 14430150867) (lf 131407076245678)) (node (node (lf 51129237020685) (lf 98967321215016) (lf 51129237020685) (lf 51129237020685)) (lf 94902964506261946789871642) (lf 136904298930391) (lf 17114710206)) (node (node (lf 24741763391523) (lf 117660227125306) (lf 24741763391523) (lf 24741763391523)) (lf 140200686117047) (lf 12913148743045081579550) (lf 3522861))) (node (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 17047486560) (lf 97318390292621) (lf 97318390292621)) (lf 876623) (lf 62129453998121)) (node (node (lf 117110136348821) (lf 1106032) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 12544200348022960848916) (lf 974899)) (node (node (lf 8117414157133615890572) (lf 138549740404776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 6376087579) (lf 3252619)) (node (node (lf 99517413531813) (lf 125357211287616) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421873) (lf 6913040483) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 16912449603) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 130307766132933)) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 8707854109071898083468) (lf 62129722712165)) (node (node (lf 1677910025) (lf 15033171992) (lf 1677910025) (lf 1677910025)) (lf 105015642841239) (lf 118761685926038) (lf 8658034777)) (node (node (lf 35736342732817) (lf 117659824472116) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472891) (lf 68725718556701) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 792726454291169416) (lf 15033172047) (lf 792726454291169416) (lf 792726454291169416)) (lf 98530627489893313900199942) (lf 131407277777095)) (node (node (lf 10134659219) (lf 3211649) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 101553310987325458780586000) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 10469629980) (lf 102815008792731) (lf 102815008792731)) (lf 8120623129) (lf 53332287332377) (lf 14020102025499227553852)) (node (node (lf 6644080675) (lf 125356540198966) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401632412) (lf 139103053717661) (lf 3326247))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 17047388244) (lf 1417261) (lf 1417261)) (lf 128106595147913) (lf 62129454243913)) (node (node (lf 29139004497941) (lf 1597575) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 14430134419) (lf 62129856913489)) (node (node (lf 88521223397525) (lf 11274838056) (lf 88521223397525) (lf 88521223397525)) (lf 94905178115550791936065562) (lf 136903762026697) (lf 70926889525345)) (node (node (lf 29140078370853) (lf 12483166266) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 53332555735073) (lf 3473717))) (node (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 138553766936676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1794243) (lf 128108608659625)) (node (node (lf 1237015) (lf 16912539772) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 119311307530389) (lf 811091)) (node (node (lf 6375596055) (lf 105564659515436) (lf 6375596055) (lf 6375596055)) (lf 33539064438813) (lf 14832853147) (lf 3350935)) (node (node (lf 125906229469349) (lf 138551351017536) (lf 125906229469349) (lf 125906229469349)) (lf 106115624304800) (lf 6913024035) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3457357) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 13422420040) (lf 127005875364007) (lf 127005875364007)) (lf 97926681115943859833552900) (lf 1062977070778040516)) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (lf 8781505959783715651750) (lf 909391) (lf 59930565189677)) (node (node (lf 48930482233353) (lf 16643981336) (lf 48930482233353) (lf 48930482233353)) (lf 104465887019158) (lf 53332287348821) (lf 2040040)) (node (node (lf 53328528744465) (lf 136351522422836) (lf 53328528744465) (lf 53328528744465)) (lf 103916399599773) (lf 123709890977949) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915941000) (lf 16643981391) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 10403111059) (lf 10469212167) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 123709085524113) (lf 130307430383788)) (node (node (lf 837756402579759250) (lf 123155772080156) (lf 837756402579759250) (lf 837756402579759250)) (lf 3557105689) (lf 66526963769417) (lf 16980476124)) (node (node (lf 11476967587) (lf 17047142454) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 9298167940976811344028) (lf 3506473))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477755949) (lf 136353804124246) (lf 59927477755949) (lf 59927477755949)) (lf 8560262142083443769540) (lf 66528037642341)) (node (node (lf 29139004465157) (lf 1695879) (lf 29139004465157) (lf 29139004465157)) (lf 3959840803) (lf 48933972369477) (lf 111225898279995991999184944)) (node (node (lf 103914386186381) (lf 13892911144) (lf 103914386186381) (lf 103914386186381)) (lf 855787295844221098) (lf 1117012018962530504) (lf 70926621089857)) (node (node (lf 55528894341157) (lf 12885450816) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751483038) (lf 106390194929469984315408416) (lf 3408183))) (node (node (node (lf 139271) (lf 3408241) (lf 139271) (lf 139271)) (node (lf 8707709976289488437388) (lf 17047535718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436448781) (lf 136904835899593)) (node (node (lf 47832447000599) (lf 11274616856) (lf 47832447000599) (lf 47832447000599)) (lf 103915996995733) (lf 972894631594852500) (lf 1859795)) (node (node (lf 12819112095) (lf 123156845821996) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 68725987057755) (lf 3490053)) (node (node (lf 125906229436549) (lf 1597519) (lf 125906229436549) (lf 125906229436549)) (lf 565315) (lf 1035953273856082082) (lf 3195205)))) (node (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 125357748158536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853765) (lf 1062977070777794724)) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (lf 62125695688745) (lf 1712209) (lf 62129722662957)) (node (node (lf 17044376608787) (lf 94568469331996) (lf 17044376608787) (lf 17044376608787)) (lf 3691421737) (lf 53332287348809) (lf 16712007896)) (node (node (lf 123708011454623) (lf 105565330604086) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 123709890928845) (lf 3326235))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 2080847) (lf 58827831877675) (lf 58827831877675)) (lf 48933703852101) (lf 1071984270166769830)) (node (node (lf 7748434236364146507923) (lf 11543830572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 6107603027) (lf 62129856897071)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (lf 8120705065) (lf 123709622509781) (lf 2089198)) (node (node (lf 12013854883) (lf 109963645616186) (lf 12013854883) (lf 12013854883)) (lf 106115691405471) (lf 53332690034719) (lf 3326251))) (node (node (node (lf 756683911430455428) (lf 3408231) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90673421238059478307651596) (lf 126458870415456) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8560262142083443769480) (lf 66527500738601)) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 51133264076821) (lf 111225898279994892218925104)) (node (node (lf 6936696433977169445004) (lf 125355600674856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 855786745484361882) (lf 6241869907) (lf 3162371)) (node (node (lf 99517145063587) (lf 13893107776) (lf 99517145063587) (lf 99517145063587)) (lf 4362592305) (lf 123709823778976) (lf 3440955))) (node (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 1117020816129425608)) (node (node (lf 819742003734659206) (lf 12482723864) (lf 819742003734659206) (lf 819742003734659206)) (lf 103366241173652) (lf 103367511432038939215151174) (lf 8121147495)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 68725718605853) (lf 3211529)) (node (node (lf 56628003282983) (lf 15033172035) (lf 56628003282983) (lf 56628003282983)) (lf 1614019) (lf 13134568226422340206660) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a1618e832711f5 0x2a1e18e8329132d 0x2a2632b864714e5 0x2a24534864d14d5) (w 0x2a2e20e84f29513 0x2a36290853b1219 0x15e62bc85bd0ba5 0x2a3e25285870bad)) (q (w 0x80e10186bf0c49 0x272c4e2840b09c1 0x6740454a91937e 0xd4c1394a938346) (w 0x228c4474353872e 0x1cba54bc8a1152b 0x1dcc3e64a998e4a 0x2a761cf87389537))) (q (q (w 0x204254fc5a10e6d 0xc23487651116 0x20404183d49543 0x2a9645188209547) (w 0x144a3f8c77d0fe1 0x21f442b4aa7899a 0x1d92555c7cf1553 0x1e2a3b2c0030ece)) (q (w 0xc03f8763113a 0x19409181210ecf 0x17da556c14d0296 0x440fc4aaf8376) (w 0x2bc18c4ab1800e 0x1f5645687d49567 0x214455ac8ad10b9 0x2ae645188a0956f)))) (q (q (q (w 0x228c3f44abb8fd2 0x1de63bc8826957b 0x1e3a55fc5890ba5 0x9da3b7c07f0ede) (w 0x220c37a478f80de 0x2b062c787309107 0x227a561c7790fa1 0xf1c3a14ac5915a)) (q (w 0x2b26263850c958f 0x286a3e9c77d0fa5 0x165c2384acb8a52 0x1a3439c45978b4e) (w 0x2b3e26486fc959b 0x1cf23ecc8930fb1 0x19bc31d473d8b5e 0x132c37e4ad18be2))) (q (q (w 0x2b56449889095a7 0x218256bc2db062d 0x38417f48619126 0x2ae443b4ad985c2) (w 0x2b76263851095b7 0x228456fc8a31089 0x212a571c5d315c3 0x1fbe3f7884b909a)) (q (w 0x1d0a572c66b0e2d 0x16bc39d4ae78766 0x2bae2f986fc95d3 0x13b637b84ed0c35) (w 0xc5418c817d0201 0x2bbe24586b895db 0x11a43c5889d101d 0x1afc35e8af180fe))))) (q (q (q (q (w 0x2bd6456887495e7 0x1cea57bc1bb0df9 0x150c38c4af989e2 0x2bf633c871e95f7) (w 0x1c7a57fc39f0e75 0x232400b4b018cee 0x224c42a49bd937a 0x2fa581c7c310ab)) (q (w 0x27ec00b4b058996 0x2c1e33e871e93f7 0x1eea584caa5111d 0x1abc39c47bb913a) (w 0x2af655e88529617 0x2c3615e81e7045d 0x175c56fcadf1041 0x1f0e44987c2961f))) (q (q (w 0x2c12588c39f05fd 0x1f0c3e64b1381c2 0x1f0645187c08f87 0x1cca58ac4310c79) (w 0x1cd258bc3850b1e 0x12f42724b1986fe 0x1abc1d187389637 0x2c7e3b98846963b)) (q (w 0xbf2590c3c10e85 0x2c0c3034b2385be 0x274a581c6a704c6 0xd62592c38706de) (w 0x77c17e4b278782 0x2cae45188529653 0x1b7c3038b2d90ee 0x2cc615d808a965f)))) (q (q (q (w 0x1f1254aca9510a5 0x21da3e2c8a710fa 0x1e8a599c8211146 0x83411a47a38efa) (w 0xb9418c4b358576 0x5dc0454b378412 0x22a259dc2871673 0x21f44124b3d909a)) (q (w 0xefc0454b3f90ae 0x2d0642285d6877f 0x1d025a1caab0c05 0x191c3014b45878e) (w 0x107430d4b478bce 0x1c7e2a7871e9693 0x1cba5a5c87d114d 0x1cc23e2c2630f8a))) (q (q (w 0x2adc3134b4d8e4a 0x14462188510969f 0x1dc45a8c88f0e25 0x2d561d482fc96a7) (w 0x2d5e24384850e6d 0x2d525acc3d3062d 0x1abc30c4b5b83c6 0x2d7e0f1830296bb)) (q (w 0x1cea5b0c5f10c2d 0xa340454b638746 0xbac174801696cb 0x2b0e56182f496cf) (w 0x2da61ba837912f5 0xc5a5b5c3791231 0x2bd442e4b6d8776 0x1d3c2c085d690bb)))))) (q (q (q (q (q (w 0xf241e5808a95eb 0x1cea5b8c3ef16df 0x2d025b9c5af074a 0xeac39d47718ee2) (w 0xdf435387349683 0x2dde1e7831696eb 0x2a025bcc5750e75 0xadc0454b7b8e86)) (q (w 0xd740bb8b6496fb 0xefa5b2c17306b2 0x91c1ae43bf877a 0x2e060f7830096ff) (w 0x1c5a5c1c36313a5 0xe441ac4b858cfa 0x203e4078468970f 0xd5a5c4c4310a25))) (q (q (w 0x224c4114b8b848e 0x4da5c6c8a51047 0x12b436f4b8f82f6 0x18025c9c2b31723) (w 0x20342344b958bce 0xa2404547618ec2 0x78430c480d813e 0x2e6626484f2972f)) (q (w 0x1432562cac50fb5 0x109430d4b9b899a 0x131c37e4b9d83e2 0x1074336861a973f) (w 0x27c0454ba18be2 0x2e960f882329747 0x1a6c3898a970e5d 0xb7417e4ba78cae)))) (q (q (q (w 0x4e25d5c3891753 0xeec1ac4bad8ade 0x22b44154baf85c6 0x1804374872e9057) (w 0x214e42988a11763 0x18f25d9c66f0461 0x2ed62f884310cda 0x2ede33384a70891)) (q (w 0x186c243802f084d 0x2e740f882330c32 0x17c43378b969773 0x1ccc3748600972f) (w 0x1dd445288571777 0x1dce3e687cf0ee6 0x1e62210c4210c35 0x5e409e4775909a))) (q (q (w 0xa2c0de824c8f33 0x11a43b488128f9b 0x1f3e10483148ed3 0x1392409c3a312f9) (w 0x19bc30c4bbd81aa 0x2f0620584e8977f 0x2f025e1c40b1635 0x1bbc2724bc18a56)) (q (w 0x1a7c3004bc58c06 0x2f025e4c5e7178f 0x2f3606c8bcb8b06 0x181a3ccc0b70f31) (w 0x17fa5e7c40b0cb2 0x1d5c53e4bd18bce 0x2046408846897a7 0x175a5eac0fb0631))))) (q (q (q (q (w 0x7bc17e4bd7894e 0x1ed644987b497b3 0x2f6e3898a951729 0xf925eec2110629) (w 0x226c3c44bdf8fe2 0x1c623c4c07f1032 0x19c438a4be18aa2 0x2f9607382fe97c7)) (q (w 0x1fa5f3caab05e9 0xccc4f8478b8f16 0x1df63be879a97d3 0xbf23cdc69b0e5d) (w 0x14e45eb4beb8736 0x215e5a5885697db 0x17fa5a5c18d0bad 0xae40454bef90ae))) (q (q (w 0x10b43134bf18582 0x2fd634d8a7097e7 0x1b7a5fbc20915d9 0x2fee3978bf995b6) (w 0x2fd633c8bf514f9 0x1c625fec8550bfd 0x2e342714bff8a8e 0x1872601c7331803)) (q (w 0x2f42602c4070d1a 0x1bac2714bd18816 0x30262a8871c980f 0x17fa605c58109c5) (w 0x102c2728c0d967e 0x1802607c4bd0a32 0x1bb4378873310ae 0x304e1ce83049823)))) (q (q (q (w 0x2a6260ac33b1235 0x1bec1814c1786ce 0xdb45a64c1989ee 0x302c5c687309837) (w 0x307e1068314983b 0x2ce2610c32f136d 0x2ce618c83170522 0x15ca254c4a90891)) (q (w 0xcac4db4c238b32 0x309e19b899a984b 0x3092614c33712d1 0x228c4294c2b85b6) (w 0x30b6198899a90a7 0x30be16e83910605 0x11a2618cb8512d1 0xd0448d4469902a))) (q (q (w 0x30ce1bc89f0902b 0x30d639285890e61 0x18261bc327136d 0x228261cc0990056) (w 0x2c7c41747718ee2 0x2c7e4158802905f 0x1bf261dc44509fe 0x222c3c04c3d8bea)) (q (w 0x30fe07785028f03 0x3106448889310f1 0x1c4a621c323133d 0xc12622c7010cae) (w 0x222c3fc4c47838a 0x226c3af80028ff3 0x1c043a587128ebf 0x130c2de84fe9893))))))) (q (q (q (q (q (q (w 0xb341b682f49897 0x313e02e8234989b 0x9ba628c2470385 0x1d0a629c1dd048e) (w 0x1d244f54c55879e 0x31661088bb498af 0x16da5d2c05b1749 0x26b22dbc5bb08da)) (q (w 0x129c36f45bb8646 0x317654b873498b7 0x317e35386a314d5 0x1382630c4bd0a05) (w 0x20843988c638dd6 0x223c44988a3114a 0x2cf439a48219122 0xe341ac4827904e))) (q (q (w 0x3164483489185c6 0x1b8c3894b3d9226 0x180262cc6570c02 0x1d0a386c6e30e1a) (w 0xc8c47e4c6596de 0xf4c0454c678676 0xb0c5984c6987a2 0x31b6563890098d7)) (q (w 0x2522637c0d911e9 0x22a638c3230672 0x2282639c3c50786 0x12f427148a196a6) (w 0x1bbc26d860296a7 0x1c0438189aa89b7 0x31de2b7835898eb 0x31dc0af807116cd)))) (q (q (q (w 0x14d44874b678ade 0x29041df4c778a5a 0x235c2384c798782 0x2a5c39848cf919e) (w 0x20c04083da91af 0x26844d3859687b7 0x31ee0f5861e8b2f 0x1d1263ec56f02bd)) (q (w 0xdb44924c7f8782 0x19343894c81870a 0xcec4804c838dfe 0x321e1e38a66990b) (w 0x2442644c1a107e9 0x23da645c8f703a6 0x1cb2646c33b0672 0xf1c4ea4c8f952e))) (q (q (w 0x23cc5208c729923 0x1241894c93878e 0x1d0c4ea4313808e 0x325e3a1891a992b) (w 0x29f264ccc010e61 0x12341394c9b8e92 0x3f418b448d8916 0x146c29a890c993b)) (q (w 0x3286563897c993f 0xd62441c8ad1105 0x3ec18b4ca38262 0x329e3788600994b) (w 0x1f6a59dc09f1675 0x1fcc3f047db915a 0x306c08e88ab0696 0x197c3328a6a8fc3))))) (q (q (q (q (w 0x32ae02c822e9953 0xa656c24d04dd 0x3dc28047638ec6 0x10c431c4caf897a) (w 0x32ce60387309963 0x30e265ac5e70c49 0xa3c1244c39808a 0x40e0238102996f)) (q (w 0x10ca21ac4010869 0x100421b44338802 0x17de20285f6886f 0x1b22557c405155d) (w 0x127436246c9893a 0x10a61ff84288d8b 0x87a269c40309a5 0x12410c421f8092))) (q (q (w 0x1b1e24e86c68433 0x87210dc0490435 0x11c082421d8092 0x3fe02380fe820b) (w 0x12e2080c0470201 0x11403044998932 0x17e022805e80c3 0x2d6a213c3ff084d)) (q (w 0x127440644b985be 0x12be24884ae901b 0x152217c043085d 0xf402b4055807a) (w 0x15e1fb8412807b 0x1712209c3f7082d 0x12542e34417892a 0x171e24b86c08b8b)))) (q (q (q (w 0x12c220ac3f70829 0x10410344b18922 0x8160208204840f 0x308a360c6471729) (w 0xeec4484b5b8992 0x80e38382029123 0x31225c9c75b1725 0xf4c3a14c238a42)) (q (w 0x32be28e8cae9893 0x2ee2044c08916c9 0x11bc5b34b658016 0x2ab61b78aac96cf) (w 0xa3b6c76d0005 0x1ddc01440038ed6 0xa63bd80288ed7 0x2b203fc78d00fd))) (q (q (w 0x1e4c05647778f22 0x1dee3d381b2815b 0x11f20d9c7a50365 0x20e42b5447d902e) (w 0x15ae41b856a8f1b 0x1a2a3c8c8690d15 0x21ac345479390ce 0x1e9644286f48d17)) (q (w 0x1bd23d3c8890de9 0x22b43bb46f5910e 0x6ce45681b28eef 0x1e4a2b5c8ad0ad5) (w 0x21f44044793915a 0x205e43e88629013 0x11f241bc87d10f5 0x2134405447d90fa)))))) (q (q (q (q (q (w 0x20ce42688329017 0x1e323b5c84d0ed5 0x228c3ee478d909a 0x1dee451877a8fbb) (w 0x201a3c8c8a30f21 0x224c3d248079126 0x1f1e3f987c68f4b 0xa23dcc7f30f71)) (q (w 0x1fcc05640298fe6 0x1fce44d87fc815b 0x21b23d4c89b0f51 0x22743c247fd9136) (w 0x1fde44e87f68f0b 0x203a3b1c89d0ec5 0x222c3ff480f913a 0x1eb644587ac8fff))) (q (q (w 0x1e1a001c83f0005 0x1f9c3cf47878fce 0x1ebe3f387ae8f3f 0x1f223dfc7e70f7d) (w 0x1f9c3f247c98fce 0x1db63f3876c8fcb 0x5a202c405002d 0x11ac00b43ff87fe)) (q (w 0x100e201801688d7 0x5a200c401002d 0x27dc00b446f88de 0x20e64fa80168fcf) (w 0x5a41fc971002d 0x285400b484d92a2 0x219e502801690c7 0x5a434c92b002d)))) (q (q (q (w 0x276400b486b930e 0x21ee4d0801690db 0x5a43eca0d002d 0x284400b4885920a) (w 0x22265008016910f 0x11c200bca09002d 0x2c23840138026 0x5600a84708017)) (q (w 0x10be24983f9085d 0x10ca21ac49b0869 0x126c21b44338936 0x10060258400886f) (w 0x20e2238c8d50fcd 0x22fc41f449b91a6 0x20e645e884c8fcf 0x219a41fc8f310c5))) (q (q (w 0x22e4434484d91c6 0x219e46d89fa90c7 0x21b2434c8c310d5 0x231443d486b919a) (w 0x21ee475887c90db 0x221a43ec8b51109 0x237c444488591de 0x5e4738016910f)) (q (w 0x222444c709195d 0x1d245d34085810a 0x222e1cb8b668113 0x219a449c3ff09f1) (w 0x4d4237489b8026 0x4d4175835c826b 0x1bec27c413588de 0x4d4174835c913b))))) (q (q (q (q (w 0x4bc1ad41358ade 0x258a451c3bf0116 0x228a456c95f0d36 0xae61c582b90582) (w 0x22e617183cf06ad 0xf3609783cd06b5 0x22f6245848709f1 0x11ba448c1331121)) (q (w 0xd7a45fc2eb05d2 0x241a469c2e3079e 0x287246ac53b0a6e 0x235646a890f0a7a) (w 0x236e292853d1219 0x236e46d8acb120d 0x237e48d853d144d 0x2a345288529121d))) (q (q (w 0x239e359827691c7 0x23ce4aa894f0ecd 0x23da482c0810589 0x1b7a495c325064e) (w 0x7445e449518556 0x261e15386de92e3 0x268600a801310f5 0x2eda44dc0151135)) (q (w 0x218a4ecc0530a72 0x26f24fac0150026 0x28924fbc0150026 0x9024fdca590a92) (w 0x2bc2001c0030f7a 0x37417f47bd894a 0x28164438a0185c2 0xb7c504c1e305f9)))) (q (q (q (w 0x19c42a48714941b 0x285634f8bce9423 0x2b2e07180dd10f5 0x54009800b10d5) (w 0x2e9e26084e296cf 0xa96152806304c5 0x3c626080f10eed 0x1dde11e85ef0365)) (q (w 0x2dc24d0c00b1341 0x245a5b8c3f50582 0x2c4fb4bb78656 0x19842058bc493ef) (w 0x2f162a48b009773 0x98a5e4c5e70c4d 0x1d0a657c8f5028e 0x32e610d873f052a))) (q (q (w 0x1b1a65dc40b0c05 0x129c5974cbd8512 0xbf2597c2a70d3e 0x240764cbf85b6) (w 0x1862661c0111983 0x1bf2662c5f10cd6 0x160c2714cc78172 0x21aa664c52f01a2)) (q (w 0x212c43f4ccb81ba 0x333e59686d6999b 0x54005801310d9 0x1aec39f4cd1934e) (w 0x3356057810099a7 0x335e18a831902fa 0x180266cc1d10c01 0x216c3014cdb967e)))))))) (q (q (q (q (q (q (q (w 0x2094554860299bb 0x3386595880499bf 0x27d2671c4470c06 0x14cc5dc49f58016) (w 0x27942a389e29773 0x277e4ef8b6699cb 0x2d9e33885e71399 0xfd41f783c517e1)) (q (w 0x8fc3b0878299cf 0x1d86131825d00d2 0x226a674c743149d 0x204164489b8016) (w 0x17a43004ceb810e 0x2b1c5404ced8d1e 0x265a678c9b319df 0x2b1c5414cf3866e))) (q (q (w 0x32fc1cd897a99eb 0xc0267bc1c503a2 0xcf44f74cf981da 0x54009883899f7) (w 0x203a4abc9570016 0x33f66768607081e 0x7242f584db1105 0xfec1fe888299ff)) (q (w 0x340e23985d69a03 0x11e6271847909c9 0x341620184050df9 0x341e1d483ab123d) (w 0x11d623a847309d1 0x342624884970db9 0x249a685c2db05fd 0x23d2686c39f0756)))) (q (q (q (w 0x38c43e4d0f8756 0x6442eb4d1181ba 0x344e07189bc8323 0x7243004d1581ba) (w 0xa9c157896e9a2f 0x346e64688fa9a33 0x242a44dca2b1135 0x2b1c4d44a2b8686)) (q (w 0x2c00988849a3b 0x12ba51eca3d002a 0x1b5c36f82830f12 0x347e16c87648f13) (w 0x1db426080c509c9 0x1a7434785fd08d2 0x34861e383168d1f 0x348e16d83c70629))) (q (q (w 0x203a692c86f0b8d 0x1a766768cfd0d3a 0x246267ec6ff0c45 0x10bc3134d278686) (w 0x239e23688e69a53 0x188a695c3c707dd 0x133437e4d2d8d7a 0x280c4708af09a5f)) (q (w 0x19b430c48e19462 0x17ac68b4d318be2 0x124424b86d49a2f 0x34d6170886c9a67) (w 0x34de24884950ba1 0x24dc06e80e3110d 0xfac64e8bf09a73 0x34f629e8a189a77))))) (q (q (q (q (w 0x34fe1b3836d1305 0x2faa6a0c2e110f9 0xb7c6894beb83ea 0x344e17e830505c2) (w 0x22de45b892915e1 0x24a640885eb0ec9 0x17942f88cfd1465 0x189a519c4970926)) (q (w 0x17a42ff4cfd8dde 0x1c941b98ac09a87 0x38c06e88669583 0x351e19688fc9a8b) (w 0x13926a4c5e919b1 0xb043c74d4b8982 0x35361a189148f1f 0x353e452882309c1))) (q (q (w 0x3546452882309d1 0x354e26882e10df9 0xede1db83b500fd 0xfba6aac52f1815) (w 0x78c6654d5798e6 0xb6c65f82ff006e 0x12b42528af29997 0x2bd2579c6df0dae)) (q (w 0x356629984a7031a 0x60609081810295 0x2bd2342c6851105 0x65e29784ad032e) (w 0x21ea5a9c51d16a5 0x35626adc2e105be 0x267a6accac115c2 0x332a6aec32b067a)))) (q (q (q (w 0x20244124ccb874e 0x358616d83009abf 0x144258dc51d1635 0x21b2288c0fb099e) (w 0x1f9a6b1c92301c6 0x2dc26b2c91f1402 0xa9c5fd4b718736 0x5f41f74d678d46)) (q (w 0x1cc26b4c51301fe 0x35ae25f857b1a9e 0x35b62ff86ef09c1 0x8626b7c40b0cc2) (w 0x18f431c8d718526 0x35d61ce82fe9ae7 0x2b026bbc6a719b1 0x3546068858f1aa2))) (q (q (w 0x11a467f81d50ed9 0x1bcc37284c109b6 0x35ac27086a50d2a 0x102c3308bc11ade) (w 0x229442a8823113e 0x136e29585810e62 0x33fe3978adb0da9 0x35be55488a70e5d)) (q (w 0x188a6bccd770d4e 0xb8417f4d7b8d76 0x78c4de8d151afb 0x25b44928d1303e6) (w 0xde41be837f1302 0x2b6c36b437986c2 0x34561ce89249a27 0xb7c30e80391379)))))) (q (q (q (q (q (w 0xe6c18286f905c2 0x13da6bfcbeb03ea 0x360620e861b0dee 0x1dfe02b87f70efd) (w 0x1d9e07a80f30ecd 0x1d9440885c300fd 0x170e2818505098a 0x1fde26184c51541)) (q (w 0x10a26a4c6971a91 0x27ea6c1c4f50072 0x3fa4fdcb531782 0xf1c54140ff82ea) (w 0x1d6c67a89ee9b0b 0xc5a67aca7b0bae 0x1df408d80ef1b0a 0x14c2538cf5109e))) (q (q (w 0x2bc2427ca7b0a5e 0x15e431285c103fe 0x1b4436684ad0ba6 0x33b43008cf5081e) (w 0x2ad455488470c06 0x1c1440f88251046 0x29642f389fb19ee 0x19dc2a48a7514de)) (q (w 0xb6c4278a250ce2 0xcdc19e899913de 0x190c51d8a0f11da 0x160c0c6852f01a2) (w 0x2b7c67a41ff94f6 0x289453784a713f6 0x29ec297867d0cf2 0x174c0ff89668ba7)))) (q (q (q (w 0x29942c1818d01a2 0x18940fd8b0c83ff 0x13434f86cb12f6 0x27bc22585ff0bae) (w 0x202455488471332 0x208c1908327156a 0x27ec205881f104a 0x29bc25385e70e0e)) (q (w 0x19cc33c8a2514ea 0x26d419589670cfa 0x3443218a7b03fe 0x29942c1818d0a5e) (w 0x72434741ff8e32 0x1e143c541c98bfe 0x52c0a6816900d6 0x18845f0868282d3))) (q (q (w 0x174e2fc822103fe 0x2c6c347cbff14b1 0x722365c0d10ef2 0x2ee42be86ef03aa) (w 0x14cc06884e909ca 0x2acc57641c98816 0x8941cd81fb1a16 0x2f3c34f86d312f6)) (q (w 0xcac4da82db19ee 0xcf422589ef17fe 0x21640e488251012 0xcdc4cc86cb0f6e) (w 0x289429980530816 0x23b42e98a750ce2 0x190c4778a3b141e 0x2b5a0e4ca7b03fe))))) (q (q (q (q (w 0x15d42ef45d39b0a 0x20b455280d116a6 0x1c1425e80ef0a06 0x20c44048449093e) (w 0x3bc08d850302fe 0x190c19589b50ba6 0x14c29981ff01a2 0x296421684bd0e0a)) (q (w 0x19dc512866b14ea 0x26d2365c1c914de 0x318407780f70ba6 0x10b436587951056) (w 0x7fc5ff8a590e0a 0x2894299866b14ea 0x26640e48a6f0cee 0xb8c5b641c999f6))) (q (q (w 0x72619b81c88ba7 0xbf2365c03701d9 0x1b4e0f382dd0722 0x202431186cd0889) (w 0x2c6c40f8825156a 0x14cc382842d181e 0x1a3c3cac40b0bce 0x19e45128a7514de)) (q (w 0x7244b3867d0ce6 0x190c06881ff14f6 0x7fe2a18ac88393 0x922347c3cb0e85) (w 0xbac6514831837a 0x213e1748b8a85d7 0x181a418c28b1061 0x102c3308bc1167e)))) (q (q (q (w 0x27ee149874091df 0x25ba53ac1ef0c35 0xdc44938b6d9996 0x2e2e4dc83731a7e) (w 0x1a8c1f28abb0e5d 0x30045604abb8556 0x1fb25dcc0d10b1e 0xf9436f87ed906e)) (q (w 0x332e15586a31947 0x22921bcc36706f1 0x1c944da4cf58f4a 0x7bc1824cf7933a) (w 0x16642d589f699f7 0x36162f8863c9a7f 0x361e4e186ad13ed 0x1cfa6c4c0bb0ae5))) (q (q (w 0x1b7a6bdcab51af6 0x26f2666c5d7199a 0x361a6c5c1ed03be 0x363639d87390b2a) (w 0x34fa6c7c6790e2d 0xb7c5fb4d3f9386 0x364e1cf8bd89b23 0x333269fcd3f0e75)) (q (w 0x129c295875b0326 0x153438c4ccd8b06 0x38407489bc9b2b 0x366619e88fe9b2f) (w 0x36763398d9b9296 0x13544df85191521 0x16544fb4a91897a 0x270c39b89f78b4a))))))) (q (q (q (q (q (q (w 0x18045b389be9b3f 0x23fa5b3c643179e 0x202c2818447020e 0x17fc42888591056) (w 0x12f42f3840b181e 0x368628c842d0e0a 0x36844e586791b35 0x1a344dc8be1137e)) (q (w 0x27145ff89c70c86 0x27325f0cd9f1b2a 0x2f864dc8be11b3a 0x1b1a6cdcb3f09c1) (w 0x36763a1873f052a 0x19246d04d9f93aa 0x2f865f087169b43 0x26026d1c69f139d))) (q (q (w 0x369647f839f066e 0x363438b86791296 0x27dc5b14d8d97c2 0x368c4b649f79386) (w 0x36344e58be113ee 0x1de42ba8a909b47 0x2d9c4c0885915fe 0x252c4e781d1066e)) (q (w 0x368c6d089cd0ce6 0x1c642a888ff137e 0x2ffc4e38d95138a 0x27dc4b68d8d1396) (w 0x27524fbc71717c2 0xe7c6854a91958e 0x2f8606080d51302 0x342c1158ab31b15)))) (q (q (q (w 0x2ace1cf8cbf05b6 0x6846c6c2c307e9 0x66c59883ec9b43 0x2cc66d08d5718e6) (w 0x20945548acd0bfd 0x2cc449285831782 0x272432189c31192 0x19cc4e685e713ee)) (q (w 0x272c33e89bf0816 0x270e5f087170cf2 0x160c0eb8cdf1781 0xe941d1892512da) (w 0x2f8455989811386 0x179c32189f71392 0x26fc2058673139a 0x1c5c33c89cb0cfa))) (q (q (w 0x1cfc1e486c69387 0x355e4ea8ab38e86 0x1bf44ce82db1301 0x252c266832b066e) (w 0x133633c8d870c12 0x202c22584a7139d 0x32fc0e2860710b2 0x14c4ce8981073e)) (q (w 0x27244a5832b066e 0x102c38b864313ee 0x361c3398d569b0f 0x145438b84cd1396) (w 0x15244df8afb138a 0x2a744c044cd8e32 0x270c4ce83211aaf 0x361e38c85151b0e))))) (q (q (q (q (w 0x355e4a583371aad 0x361c4e58da38cf2 0x2bec4e28717099a 0x133638c8549137e) (w 0x1ce26c3cda30e2d 0xc844b689810736 0x270c4e7899d0d3e 0x1a346c389cb1aae)) (q (w 0x23fc57d89c5099a 0x25b45aa8980899b 0x180466c81c503a6 0x355e31086829387) (w 0x1aec1908b451339 0x18044288ab50c46 0x75c34f85e7085a 0x19e433e89cb137e))) (q (q (w 0x1c5c3218da51296 0xe7c4c083a312da 0x13344e3870511fe 0xcdc4a54d8793aa) (w 0x361c4e64da38ce6 0xe7c4c087171b46 0x1c626c3c9cf11fe 0x369621c8da38aa6)) (q (w 0x20945548acd1385 0x1cec16d857516a6 0x23fc4e3864317c2 0x27342f389c51b0e) (w 0x13346d289bf0ce2 0x270e4e5871713ee 0x270c5f0c32b1339 0x2b345b349c391fe)))) (q (q (q (w 0x361c38b88251552 0x2de45a94b67939e 0x26040e980d516ce 0x13344e389cb1386) (w 0x270e4e28d8711fe 0x27dc4e186771b45 0x368a4e1c4cd0e2e 0x1c5c4e1894b0cfa)) (q (w 0x188a266c4cd13ee 0x34fc266485d90ba 0x36644dc44cd9b0e 0xcf44dc44cd899a) (w 0x27de245873a9387 0x34fe39c8b678d6e 0x1b5a5f1c54f17c5 0x19cc38b4d878d3e))) (q (q (w 0x367e4a58d9f1b33 0x12b43de44cd899a 0x368e37786228f7b 0x200a6d2c4c709e5) (w 0x369e2228623156a 0x10d256fcadf09c1 0x2d526d4c4370a92 0x129c2ea4dab83ce)) (q (w 0x186435684269b5b 0xfb2213c5f30c36 0xe6c65f4daf97e2 0x7140e989811b63) (w 0x274c6bb860112da 0x5b41f24db3899a 0x173c375850115e6 0x1cbc2e585610b9a)))))) (q (q (q (q (q (w 0x1fac45283790e6a 0x1c1446389bb1382 0xf920b6c7510dbe 0x22ac3f887a302d2) (w 0x24940c985890e6a 0x32fc1bc80c1074e 0x9c0e989811ac2 0x35dc300896d038a)) (q (w 0x5a646389c10bfe 0x214442a882b02d9 0x179c5c984a502d2 0x1d4436b86bf0dbe) (w 0x101c2ff4169855e 0x215c39a416d88b2 0x7141b086010ac3 0x172e16d8d6105fe))) (q (q (w 0x1b8c3748c8f0e25 0x193c21684488b9b 0x1fae2a48b068b9f 0x231e34d865917f5) (w 0x1e3c30f802f00c1 0x19e415e81eb046e 0x112e6af844a805f 0xf9231fc6730c7d)) (q (w 0x35fc4e549bb957a 0x1a34351869b12da 0x2afa4e0c4cd13a6 0xdc1194abd831a) (w 0x2b843984b078056 0x2b8e571873095c3 0x307625e85811839 0x35d2647c67d0e3d)))) (q (q (q (w 0x26044928d5f85b6 0x35d606080d501a2 0x271c2c085471391 0x13344e98b1b09d2) (w 0x1ba43964d7f8a2a 0x2fe65fc87349b6b 0x6840cd8c731b5d 0x36de19988fe9b5f)) (q (w 0x2e52548ca911372 0x36425cac69b03a6 0x23264648d9701c2 0x1d3c1bc81991995) (w 0x332c1e389b89997 0x79c18a896d0766 0x27544648d610456 0x153447f89c9094e))) (q (q (w 0xb6c26689d315f6 0x19f44df86430e32 0x232654889810e2e 0x1bac4e3842d0a05) (w 0x1cbc07780fb0dc2 0x362c1b087510632 0x358417f89b90456 0xb6c6bf80c11aea)) (q (w 0x20ac20587190a2a 0x229442c877910a2 0x23244e28bd110aa 0x13344e9869b0c86) (w 0x19f44df8d8f1396 0x26046cc89cd0e2e 0x2fe2464c8ff1522 0x27044e14ccb854e))))) (q (q (q (q (w 0x23244a58a911302 0x2fac4e149c191fe 0x23fc464894b05b6 0x252a6baca911302) (w 0x35fe47f88c9067a 0x27245a98bff138d 0x2fe445284a71046 0x13344e9858f0e6a)) (q (w 0x270447f87170c86 0x129c2c48bf89b17 0x362c4e2854d1392 0x190c38c84cd13a6) (w 0x33526c5c9c10e2e 0x2ffc1e38ad70d1e 0x362c3a789c913aa 0x35fc4dc839d124a))) (q (q (w 0xd846ba896d054e 0x274c6b08cbf0182 0x273c464894b099a 0x2b5a347ca911302) (w 0xb6c4ea83c7198e 0x26f44e18a911302 0x1a3c0f281f70c16 0x23fc54889810e2e)) (q (w 0x1a3e4e788c91296 0xc524dec6e90bfd 0x27541e38b450c62 0x1a3c3418d7f1372) (w 0x260438b82db0872 0x1a0e4e788c91522 0x20dc6d981691371 0x3045a988251552)))) (q (q (q (w 0x1d3c2c085e70b96 0x27144e589cd138e 0x19dc33885491392 0x1a0c4df85510a9e) (w 0x23244a588ff1382 0x1c6426689d3139e 0x2a444c087170c86 0x17042de8af082d3)) (q (w 0x1a0e55c882c899b 0x30ea347cb1f0a09 0x2a9427048c98816 0x2706339871c937f) (w 0x1c8c62586830e61 0x17fc67084449387 0x27360618764938f 0x34e06280d30ec5))) (q (q (w 0x1c1c07b842d18c1 0x2c7e37886269523 0x105a5a2c6710aa5 0x5a45f04c3b9076) (w 0x5fc1fa416991fe 0x131c2a184f497c3 0x33862a1871a998f 0x30e41e4821f045d)) (q (w 0xbf418283ed05be 0xaf45b881e70736 0x35d638b867d1b32 0x367a3b8c7710e69) (w 0x1d244e7416982d2 0x1cba4e7c16913a2 0x6c20949bd937a 0x2ed46b88cb09aff))))))))) (q (q (q (q (q (q (q (q (w 0x66c0454cb18be2 0x9ec3124d8b8342 0xf243a0462584fa 0x2a543004d978d86) (w 0x1d7c3fa80569b3f 0xc8c648899c8ebf 0x36dc4dc816913a2 0x17a44944c91992a)) (q (w 0x139437785fe9253 0x36ce603872c992b 0x1cfa60cc41f1831 0xbb46824db7893a) (w 0x54009800b119e 0x36e61b7834a85db 0x3b26ddc1e51645 0x4457f85990b3a))) (q (q (w 0xa440e14dbd8012 0xdcc4a14dbf851a 0x5cc5d14dc193aa 0x28e435689a082e7) (w 0x2b7e56f85d09747 0x2e1a498c93113e9 0x2f344cd49f585ba 0x2e1e5388a27149e)) (q (w 0x7c40f084010c79 0x1be418c4bcd8be2 0x19cc31f863b0a12 0xb9c5ea463b8422) (w 0x370e2c48ae297ab 0x371606c80cf1215 0x371e118809b0465 0x2d4a6e4c2e50801)))) (q (q (q (w 0xc7c4cf4dcb8b1e 0xc744a44dcd8662 0x24026e7cdcd129a 0x374e1988dd1866e) (w 0x25346eac33311ed 0x5e40804dd79ba6 0x376602e823682f3 0x24026edca8512fd)) (q (w 0x13826eec9830642 0xccc6ed4ddf8b02 0x376c6ee899e9bb7 0x26ac190898e9bb7) (w 0x2fa65f4899a9bbb 0xbd2542ca8511f9 0x31be1b083a518de 0x37862f386450c01))) (q (q (w 0xeec1f64de38d36 0x379e56389429bcb 0x11602280490469 0x37a64db83211335) (w 0x37ae4c883211359 0x37b64d483211319 0x27c26f7c36d1335 0x3841ff4df1986e)) (q (w 0x362a6f9c4f509e6 0xfaa14bc3eb052e 0x36ca6fac38d1b16 0x216442a8779114a) (w 0x248a6fbc69b1bc6 0x37e62ba85831682 0xbf417f81df1ac5 0xc126fdc9231402))))) (q (q (q (q (w 0x37449c4dfd83da 0x209c2714dff909a 0x37f2413c0d10b1e 0xb7c5944e0181c6) (w 0x77c0f6883e9653 0x381639281689c07 0xbfc0ef81ed1a81 0x7c411b4d41860a)) (q (w 0x2b6c3964e0780b6 0xb0c12488a29c13 0x8341048df5057a 0xb8c1dd838d062a) (w 0x8d402e8c729147 0x5e2022c045062a 0x84418c4179816e 0x33f667e85029beb))) (q (q (w 0x382e26580af09f1 0x2fda706c2e50f9d 0x35bc6f14bf785ca 0x7141804e0f8d36) (w 0x8341e883149c23 0x8c46e382c69c27 0x234e0bc88d2858f 0x38560c685890ee1)) (q (w 0x385e02380490631 0x13dc27a84850851 0x15d42b085fe890b 0x386627b84f5080e) (w 0x144a702ce050e5d 0x1dc270dc7470622 0x100a3b8c5890326 0xc0270ec1df03da)))) (q (q (q (w 0x387e2658e1d0df6 0x367242ec85d0da9 0x75c17a4e219b32 0x21546b64e238706) (w 0x389639988a51046 0x14e4253874f1c29 0x11c024831a9c4f 0x75c5f38de08637)) (q (w 0x1b1c39f4be78d3e 0x6642538ca29c53 0x20cc42c4ca38eb6 0x38b67098e289c57) (w 0x102c253844b1781 0x2f061d487388897 0x300a6acc74f1ab1 0x38be25e858f01a2))) (q (q (w 0xfd41f683c91b15 0x1af411f868a9c63 0x140c41987a68d17 0x189c3bd885e8f4f) (w 0x1c1c100823d0396 0x38123bdc2d30bce 0x37fa702c3610726 0x1cba6ffc93901c6)) (q (w 0x102c7124e338d06 0x376c54289009c6b 0x2c6c0848c60950b 0x217c4328aa51066) (w 0xc640be83148213 0x179c08486269637 0x426216840b0c92 0x376e204840d1541)))))) (q (q (q (q (q (w 0x2fce32485e717e5 0x1c6a417c82f0a09 0x8fc3c9463b8c76 0x1e4e0088bf68e37) (w 0x2f3a5e4c6491791 0x3445e54bf7967e 0x6342c18b0f1c6f 0xa142f8821e961f)) (q (w 0x2c1c01c82370c36 0x37c2583c0090056 0xc7c4d74e399c42 0x252271dc95f1326) (w 0x38fe1908e3d866e 0x38fc4bf832b128d 0xfbc15d8d8a9c83 0xcbc4bf4e4387da))) (q (q (w 0xcec4d94e45932e 0x8da722ce450642 0x2cc202cc2c300b2 0x1a7c6f04e47874a) (w 0x5e418b4e4983ae 0x392e1c782e3175e 0x39366e380610465 0x31ce6398c9d0115)) (q (w 0x18604180611669 0x2bb2041c04b0865 0xeec72544339c2e 0x184016823095db) (w 0x18659a820d0576 0x29ba725c6f918e5 0xcec4a34e4f8d46 0xd0c6794e5192ca)))) (q (q (q (w 0x36163378d8499e7 0x1be410886750089 0x2e9633d8ba4808b 0x84433a80451629) (w 0x144c226850e808b 0xb0c15d8e4a889b 0x84421880450c7a 0x7a465540458cea)) (q (w 0xeec1718314962b 0x139620584e49957 0x36126ecc2c31bb1 0xb9c43d4e4b8422) (w 0x2ad46d185029ca7 0x193c2168da39056 0x123c0aa81389cab 0x9941358359014a))) (q (q (w 0x1c01d802d04d2 0x1924300426980da 0x380441f426b8bce 0x20fa72bca011652) (w 0x396652080150026 0x1cca20bc841082d 0x193c2224e5b90ae 0x1d3c39a4e5d894e)) (q (w 0x398620e84f69cbf 0x201202fc09d00bd 0x7b418049bf937e 0x2f260fd8bc89cc7) (w 0x34b2732c39d1cad 0x34b64008469085e 0x34b2733c1bd0435 0x34b625f84c10eda))))) (q (q (q (q (w 0x3966520800b1cb1 0x58c0388131107d 0x27420b1c39702ce 0x12c21a49d182d2) (w 0x10de0258436886b 0x2682025c04b1b51 0x39c6a249a19472 0x33ce6798e509473)) (q (w 0x1e3a042c0810109 0xde45c5478f8742 0x351633d8e069717 0x2c525e8c64917a1) (w 0xb540784b15857e 0xb5616b877681e3 0x32c23bbc7231ad5 0x14645484cb18cda))) (q (q (w 0x30d61b98c349523 0x2f323c9c00f0f25 0x2e945b24bcd8cde 0x2ce670b8b3896cb) (w 0x22da479c8bb11e5 0x193c3ca48b7925e 0xfee1fd87f68f2b 0x109a3fbc0111b21)) (q (w 0xfdc3af44278012 0x2e563288b948ebf 0x1dc25d2c5171839 0x14cc587477186fe) (w 0x30763828da2961f 0x1d9a55dc7511575 0x1254266403f807e 0x1d9e24887bc899b)))) (q (q (q (w 0x112a3dec3a11b5d 0xfdc6ed444b8cb2 0x42629381089ad7 0x3192597c667165d) (w 0x34245794c659b6e 0x1e26684878895e7 0x18ea078c0c501e1 0x3c3fb463b8ce6)) (q (w 0x1dc63a987708fef 0x112a55dc37d1575 0x1c14084444b8a56 0x2cbe0e88b2e8213) (w 0x1e22017c3a1005d 0x166439b47898082 0x185e37b86169b23 0x31426d1c1330ae5))) (q (q (w 0x314617485f503ba 0x36a60f181f31109 0xc540e1828d07ad 0x146464c43d79636) (w 0x9ba6d7c58f097a 0x78c4364db7848a 0x2ae46d94ddb81ba 0x1a9c71a4e07954a)) (q (w 0x39461a189489c6b 0x23f269ac2df1a69 0x7443e24e698686 0xb3471147c58d4e) (w 0x39b62c084e89cd7 0x39be20585311929 0x191c3894e718cba 0xbf416f8d629ce7))))))) (q (q (q (q (q (q (w 0x102c5974e75860a 0xf2c09e815e965f 0x66c4064e7787d2 0x59a73cc74107de) (w 0x39e41f48e7718fa 0x23144d389b71c62 0x34d401982dd05f2 0xfa609f8a011cea)) (q (w 0x16046bc86ef1805 0x196c34f87250e9e 0x23bc2a489a2934f 0x36f437e8df909a6) (w 0x31f638c80c109aa 0x26ca4d3c371134d 0x269c4da8c7d1cd2 0x4fc6b180c10a5e))) (q (q (w 0x269e47e899d0d3e 0x269c4d685970bbd 0xfbc14382c50146 0x36ec4d781bb07ea) (w 0x38c6ed896b1ac6 0xfa417f8dfb1292 0x4fc5008e75038a 0x269c4d642c59362)) (q (w 0x6ec0e282c5034a 0x39d40718ddb12d6 0x26bc6fd89491362 0xfa417f8d631b76) (w 0xd6a162c13f1402 0xf041ab4597877a 0x6dc16289b7134f 0x39d41f482ff1ac6)))) (q (q (q (w 0x26ca162c13f1402 0x129c2e689a30a9e 0x1d3c1b88d671af2 0x14544d689b519ee) (w 0x196c2ba85a30b5e 0x227427b89490d3e 0xec0f6896b135e 0x34d44ce81f303ee)) (q (w 0x39d417f86fb05ba 0xb144d48ad901ce 0x2e9a162c9b1027e 0x35427140c5818a) (w 0x26762a78a8a87d3 0xe5c09988bf16fd 0x16642d58cd09517 0x2e9e16e82fe96ff))) (q (q (w 0x1ce263ec6e10e5d 0x39427b49f793ee 0x375c4c14dbd883e 0x37e634d86069bb7) (w 0x28826fdc33111f5 0x287a734ca6b0cc2 0x39a6734865b0cce 0xf6273bc397109d)) (q (w 0x19144b043d98572 0x29ca73cc95f12c6 0x29aa539c64b0cb6 0x39e45398a690ca2) (w 0xf6614383d894d3 0x3c0048a8b0029 0x2a2c039801494e7 0x257a545c00f0012))))) (q (q (q (q (w 0x1c6273cce690cb2 0x30b44f84e7b8a9e 0x1a6c53f4c2d92d2 0x180273eca6d14f2) (w 0x9cc137868d038a 0x314c15f8b7c9cff 0x22e46e74b7d801e 0x31461058c509d03)) (q (w 0x3a0e4bf83251305 0x592742c3371229 0x1d444f84e878916 0x37366e68e829d13) (w 0x374c4c1833d11f5 0xef44274e839956 0xef61cb800f1b16 0x91c1cb82b907e9))) (q (q (w 0x26ca1dec3bd001e 0x25a2745cc71063e 0x8540e181e31d06 0x91c45c82e90bea) (w 0x381a741cc51072e 0x10446fc4e8d8182 0x245a747c65b03aa 0x22e44b44e91867a)) (q (w 0xba40e18dbf043a 0x3a044b4421d848e 0x91c10e81e3128e 0x38a41ec421d87ba) (w 0x9bc6758357050e 0x2a2c1748dcd03c6 0x8841cb800f048e 0x25340dd821c87b3)))) (q (q (q (w 0x314e1238c5304de 0x6ec6e782fd128d 0x25341cb82e9043a 0x3a1a10ece7707b2) (w 0x7745be8275025e 0x39dc6298b3b043a 0x3c1238a8b07b2 0xa5a10eca73072e)) (q (w 0x3c15c826f036a 0x9d612383971516 0x1b1413a8c89077d 0xba410e82b9134e) (w 0x8761cb800f048e 0x9d214bce8914f9 0x78c65f42758776 0x22e43628275185a))) (q (q (w 0x91c10e83cd16fa 0x29e210ec3971516 0x2592123c9631952 0x9d64a689490652) (w 0xf364a6892b1291 0x3a0c1e68a091b99 0xe5c10e8c51077a 0x1c7c041421d85d2)) (q (w 0xefc72143bd99c2 0x333a1dfc38d1b42 0xf3634f8e490c8a 0xf6624e873f1481) (w 0x179c2168b4f17a1 0x32fc3658d0a893b 0x39c6af46c5873e 0x1c7e0f383048d97)))))) (q (q (q (q (q (w 0x10a2504c0c1188d 0x13d4309803b08a6 0xe5417f461389f2 0x29ce1be8d789483) (w 0x1cb20dec1bd0431 0x1a6c2708219971a 0x3046b04a8b8816 0x7dc2658402969f)) (q (w 0x1a8c3974b7d83ca 0x311e21684fe985b 0x2ba20c8c4ad0321 0x10b472e4ae9875a) (w 0x314e1cc873898a3 0x364a644c3950e75 0x102c5de4ca985b6 0x16642d58930977b))) (q (q (w 0x1ff440c4ccf8b5e 0x24fc2d78a7e9033 0x12cc22b4ceb9496 0x16544d0441b8836) (w 0x196c66c4dbf8b4a 0x196c3004dcd8d3e 0x37363718dcc9b9f 0x39de339867112a5)) (q (w 0x3a06339866b12bd 0x3a0e04e80a30469 0x393210cc2191aa9 0x35562f88bcd16ca) (w 0x3a1e32c869b19fd 0x3032744caa90bfd 0x16ac4d04c0d8d1a 0xe427a4e938b32)))) (q (q (q (w 0x106c43d4e9589e6 0x2e6c31e85f51342 0x19d42a285110862 0x19bc6aa441b8422) (w 0x2e6e5e68bb28a23 0x25ba5d9cc331505 0x2da65b489ef0706 0x9bc246803702cd)) (q (w 0x15bc09e448d80e6 0x2a0a619c15f02ce 0x2a4a6aac97d0706 0xf640454a9387b2) (w 0x2ce61ec8b388117 0x31a25b7c3d916dd 0xf6459d4c6987b2 0x561ec80149677))) (q (q (w 0x2fc215cc3d90571 0xf640094bf187b2 0x2e1ec800a8027 0x2dc269dc3d91a75) (w 0xf646734b7187b2 0x362e1ec8d8a99cf 0x35d23dec3d90f79 0xf645984d7587b2)) (q (w 0x31ce1ec8c729663 0xbb2451c3d91145 0xf6472342ed87b2 0x390e1ec8e429c8f) (w 0x38c20b9c3d902e5 0xf646354e3187b2 0x1161ec804498d7 0xefa10ec3d90439))))) (q (q (q (q (w 0x1d6c53e43bf87b2 0x107430b899c87b3 0x26763828a508c2f 0x3a5e4b0870512b5) (w 0x24ea74cc4ed0df9 0x27a249dc9350e0a 0x277a74dc9e30e0a 0x6d474c4e9d8b56)) (q (w 0x14cc5de41bf837e 0xc5c0bc8358977b 0x3a7e3828a5a9d33 0x1d6c5eb4ea194ee) (w 0x29745e88a5e97af 0x3a8e563896894bf 0x19cc19b8e3f1bae 0x2b1c6eb4ea58e2e))) (q (q (w 0x2cfc5de4ea79c7e 0x29c45278ea997a2 0x19f44b44eab94ee 0x152474b4ead944e) (w 0x3abe7568e2112a6 0x1b944b48d8f1d55 0x3ac65638e3e9d57 0x1ce23dec7bd19cd)) (q (w 0x29c4346869f1026 0x8846c78eab14fa 0x2bec2a48a271852 0x27c453b870514b6) (w 0x204e75283330e32 0x204e4098e211d4e 0x3a867508e211d2d 0x2a0c4b48bf51d55)))) (q (q (q (w 0x1c5c38c8eaf1026 0x3a9419b8ea115f6 0x3884758894c9027 0x204e19983371026) (w 0x862604c6711811 0x38fa10cc5810e9e 0x16644d04ea19d46 0x3a962a0850c9d47)) (q (w 0x10ca729c2e51ca5 0xb8c5bb4ea7842a 0x1cec4fb8ea296ef 0x27dc2cc8e589d47) (w 0x1ab439b4eab8e76 0x541ff4eaf8b56 0x3ace4678eb18026 0x221a75ac4250846))) (q (q (w 0x3ade009800b002a 0x372275cc36b1281 0x133c37e4dc985ce 0x3af62ce873a9d77) (w 0x36161088dc91b09 0x18126e4c5ab1d6d 0x361437e4aab9556 0x3afe33785f1173a)) (q (w 0x32aa5bfcb7f0e75 0x29e2451c8a30092 0x14d469e4ec18ea2 0xbbc5638e449a7b) (w 0x204c19989ed1502 0x2dac48048138676 0x3b0e409891a96d7 0x32ea226c44d0869)))))))) (q (q (q (q (q (q (q (w 0x2d92762c6e30cc2 0x19645f74b658cde 0x344e689872e9d8f 0x3b2648687051225) (w 0x3b0c765ce211bad 0x3b3e62a89d09d9b 0x3b364098ecd122d 0x256a5bccb7909c1)) (q (w 0x3722768c9490e12 0x2a7e54f87371b22 0x2132445c88b1b45 0x368e0058013002a) (w 0x3b4e47e87091219 0x3b1a76ac01310f9 0x1c1c4894ec78d36 0x7ac5ae491391fa))) (q (q (w 0x7c40f0887a83d7 0x3b5e04a816096bb 0x204c7618ac71da5 0x31bc28a8b789da7) (w 0x204c37286e70e32 0x14546ef890e96f3 0x242c372871917fe 0x1de45bc891915f6)) (q (w 0x102c42d88590fa6 0x23dc64589071d8a 0x242c38b86730ce2 0x204c4888ed315f6) (w 0x2b1c48d4b7995ca 0x204c5bc891318df 0x88474549139d9a 0x322e01b887a96f3)))) (q (q (q (w 0x244e4098913122d 0x377e00580151da9 0xcd44894e8b8b56 0x3b0e761881318da) (w 0x1be41088b651b09 0x361619a890096cb 0x1c0c761881311f9 0x3a468248139226)) (q (w 0x44753491381c2 0xb401d845a9d4f 0xbfc64582fc805b 0x3ec2874c8b9652) (w 0x7b42424ec3899e 0x7b443d4ec58602 0x7cc41f4ecd83be 0x5400984049da7))) (q (q (w 0x13ac37e88cf0016 0xc12275c5990b56 0xdfc6e14ed586c2 0xec27c4dc38326) (w 0x3b6e32f87129db3 0x398e2fa8e630809 0x3b76619817b02bd 0xd5c18a828b1ccd)) (q (w 0x167475b4e6785c6 0x102c6cd86029d6f 0x7141194d9b8bce 0x224e20188928467) (w 0x3b7e0ef81ed10d5 0x3b860ef81ed110d 0x25f2771c20d045d 0x22a772ca7d1c92))))) (q (q (q (q (w 0x77411782b7057e 0x3b9e450873083bb 0xbf2119c1fb0465 0x192c6bb4ee9872a) (w 0x15c42694eeb8bce 0x15c62cc8e9c89a7 0x17cc1eb83510385 0x292a1a8c2091c1a)) (q (w 0x22521ebc5210a2e 0x113c21a4e9d9012 0x121401d84f6889f 0x7dc0f288389ddb) (w 0x180e20886029ddf 0x3a2641286e91d11 0x1ce2778c2dd0df9 0x6d46b84ef38c22))) (q (q (w 0x290231cc63d0c72 0xcfc4d94a4185ba 0xcb44f64d71864a 0x9d613a8d71133e) (w 0xbf201ac0350851 0x37226b8c2dd03ea 0x7543014dc98b32 0x180e0bd813883ab)) (q (w 0x11125ebc52b17ad 0x26fe32c840b137e 0x25b64bd836712d9 0xd761ab860306b9) (w 0xd72301c43503fd 0x1a345e74ef58b32 0xeac5008e749def 0x7b44364e759246)))) (q (q (q (w 0xeac5008ef983be 0x352a73ac9231cea 0x129c4a840cb8196 0x36924a8c6590d3e) (w 0x7bc7624d4b9b06 0x2e9c1bc4d838602 0x7b44424ec586c2 0x3b141828ad91652)) (q (w 0x19bc30d4efb86c2 0x2e845be84f69dfb 0x145438c4b7d883a 0x3c0619289689dff) (w 0x3c0e29d8c771215 0x3c162d8859d1bbd 0x21f2783c6b113bd 0x3442784c1df03da))) (q (q (w 0x280a785c3ab1652 0x280e1fe83f70c0a 0x1f9a786c2db1b55 0xbfc0f681e705c2) (w 0x3592787cb29060a 0x2ca465f8f0d006e 0x38c41c4f119e1e 0x87478ac0dd1e27)) (q (w 0x39d278bc91d128a 0x3c546854f119e22 0x25144a4891d0972 0x38e44a44f119e22) (w 0x3c662538b0e9e2b 0x28165948e011409 0x359278dc0e31109 0x1c6278ec6d31652)))))) (q (q (q (q (q (w 0x3ec41c4f1f8a92 0x252401b81e3062e 0x1b4c17e82ff12b6 0x3c72790c2dd0722) (w 0xde417e8f17006e 0xd841be837f1d8a 0x3b16565893e86f3 0x3c7619e833f122d)) (q (w 0x29fa774c2dd1dd1 0x2742791c9190682 0x3c8c77488ff0682 0x3c6e78d89409e4b) (w 0x20e2793c1950f15 0x3ca64a281f303c6 0x79c0ef81ed0fcd 0xe4447c47e79e52))) (q (q (w 0x192c66c4f2991fe 0x7bc7774f2b8bce 0x252c1c9891c9ddf 0x3cbe76689649e5b) (w 0x21a643d833510d1 0x290405a80370805 0x1cc2774cef11dd2 0x14646234ef18af6)) (q (w 0x14c43894f31897a 0x63c15483e49e67 0x35bc6fc418f86f6 0x21ea154c40b0d36) (w 0x140a79ac1f303c6 0x2f7c44c46838d06 0x3cde1558d8697bf 0x208c42a80c11929)))) (q (q (q (w 0x1cbc0e288a51ac2 0x22b473c840b0552 0x22b64a9896312be 0x229441188551929) (w 0x39e634d840b0e5e 0x3412154c6590551 0x30473c4f3981c6 0x3cee32c83790602)) (q (w 0x2fa79ec2090461 0x8ba05fc0f9025a 0xa466e40f98056 0xa603281d9009e) (w 0x3c4a096c5e714e5 0x1f9c17e830505be 0x29ce4a283a71402 0x33761fb83fd0bfd))) (q (q (w 0x30be4a28f17185d 0x3c6a0d8c1b1040d 0x335a103c94101ba 0x3a9c5208ee90c5a) (w 0x93c35b4ee985b6 0x3cec0e282a89e27 0x2f0a1bcc3790a66 0x61c7934bc38a32)) (q (w 0x162c352872c9e2f 0x11c07e808a9e37 0x245c33288f69e4f 0x7ae2f881ea9e77) (w 0x6f269ac2db1a69 0x122401a41bd8516 0xa2e1cd871e806b 0x3722244c39f1651))))) (q (q (q (q (w 0x172478145a18b42 0xb161ce82c48e3f 0x2fca30bc6770c2d 0xe446b84bf38e0a) (w 0x37263828f309ae3 0x3c5277ec5f11df9 0xb9c05f4f039aba 0x3a9e1728ea6817f)) (q (w 0x2c1a0eec00f03b9 0x1c9c3454b0783e2 0x58e10e81628d17 0x127272ac7051ca9) (w 0x1be4731449d8c92 0x370e3a98dc29cc7 0x3c421fec3fd1251 0xc6c69d49299a0e))) (q (q (w 0x270e2bb89c29a0f 0xa21a8c2e506a1 0x2041344029881a 0x9a63728d2c8103) (w 0x1272345c6930d15 0x19246cd449d8e0a 0xd460f083508d27 0x202014c0cd0051)) (q (w 0x12f4134408188da 0x7ae33781ea819b 0x2f5a134c4bf0f19 0x160c0c983e50fde) (w 0x34123f7c3650f1b 0x134a696c00b002a 0x280464540bd817a 0x3cbc18244d38756)))) (q (q (q (w 0x2ca45008acb1a77 0xccc4a34acb92ca 0x1a942ff4d9b867a 0x10c02086269e23) (w 0x10e325812c8083 0x4b607480e110f9 0x37e06f80e510f9 0x28e2072c03b07fd)) (q (w 0x3c5618282fd05be 0x2ad4798c1fb17e5 0x3d0607985029e7f 0x5e07480e1002d) (w 0x3d0e16e839317c9 0x25ea6f9ce951be5 0x12ac463497b9b52 0x132c24242b38566))) (q (q (w 0xf741938f02890b 0x3d162f686229b53 0x221a7a3c32b1359 0x322a7a4c0e901c2) (w 0x12fc64c4c8b95b2 0x68c59c4f4b8af6 0x1aac34c84689e9b 0x3a4070887a8d33)) (q (w 0x3d3e19589228d57 0x2be61ca8af91481 0x322a708ccd71c21 0xe4448f4c8b85b6) (w 0xaac4b14f518726 0xa4466a8ad69ea7 0x335616d8cd7010e 0x3d5637b85f51be5))))))) (q (q (q (q (q (q (w 0x3a5427984191d65 0xb6c50084329d2b 0x36042f989129d67 0x107433d81ef0c36) (w 0x259478689789b03 0x18127abc2af0556 0x6d466b46058de2 0x25b41be8b829eb3)) (q (w 0x2e0e3918ef092db 0x247417587e7185d 0x380448f4c2f9ea2 0x3d443698b291aca) (w 0x3d2c23c8af0923f 0x1c8c2bd826888f3 0x247e48f8c2e84d3 0x25f44bc8e211289))) (q (q (w 0x208c5a98f20985f 0x27d408e814b0f42 0x476617858f01a2 0x26ca3d0ca0512b9) (w 0x27d61a083271b52 0x3cb44a18e21127d 0xc52502c3450726 0xb7450283571062)) (q (w 0x97400f80689acb 0x11ec270401f84be 0x23745784da98b16 0xc4c68248dd93fa) (w 0x11e24fec0e31ac6 0x1c9411f823d01a6 0x97c6d4801e81a7 0x65478b878501a6)))) (q (q (q (w 0x229441188ab0f8e 0x7e39283670e5e 0x27f4069c1ed1ac1 0xb6c1898e0d1a0a) (w 0xcf44b44195827e 0x140c3518e3284bf 0x258448e842d14e6 0x12f45728bb91d2e)) (q (w 0xc4e4ad8953115a 0x24744ad84bd1771 0x1e1651688dc88f3 0x39e2456c333132d) (w 0x19642998ea90dd6 0x258659986d691bb 0x52a4fece211b35 0x169c5324b338b06))) (q (q (w 0x7f416a4d639282 0x4c69641c7838e 0xb561d48b0a83fb 0x1b1a0fec8cf03f9) (w 0x16740fe4d9b851e 0xb6c1d58b4113ee 0x3c8c71089669b53 0x38ce4fe89969c03)) (q (w 0x39e65ab86ad16c1 0x2a0261bcae7186d 0x296c5ff8e978682 0x3c645384ef195ce) (w 0x363c53e89431d5a 0x2a0407d81950e2e 0xd041f0831712d2 0xb6c7788a67067a))))) (q (q (q (q (w 0x296c61b83070766 0x2b9c1ee8be915ce 0x37470182fc832b 0x3a5a1f0c2db1a16) (w 0x363c5384c3795ce 0x289c0fd81091de3 0x36645c2831514ee 0x2fa44fa896905b6)) (q (w 0xecc1ee8c37067a 0x3b02084c19515ce 0x14bc53141958e9a 0xb6c70b4c378a6a) (w 0xb6c0f382fc9d83 0x247e127891e9e2f 0x86a790c3cf0629 0x6dc79c4cd599aa))) (q (q (w 0xd5c1758cbf1a16 0xb6c70b83cf0726 0x25c632889709e5b 0x288a1eac17707a9) (w 0x15d42a284e90882 0x1b6c24f85df0bc2 0x20dc45288231a26 0x2a4c669872f114e)) (q (w 0x8ec12e46db91d6 0x12f4180801f038a 0x1b6c3fb8a571d8a 0x44439788ab0f8e) (w 0x1a8c15581870232 0x1c940ca8a791576 0xe9c70989d1185e 0x282c56582db0726)))) (q (q (q (w 0x259449f88e9146e 0xccc19e8109132e 0xc4a00fc9f50682 0x258c3a88abb021a) (w 0x14542a889d10e4a 0x2ffc48e8a731e5a 0x7c71089fd0e32 0x27d41a0833d0212)) (q (w 0x1c9455d8a78803f 0xe4c1d389d1185e 0x24fc5318acb0332 0xd0419e8109115a) (w 0x2aec4b1410d803e 0x3cb40cc89d10e4a 0x27f448e895d14e6 0x42400f810d1c42))) (q (q (w 0x7e4fa8341067a 0x259449f82db09a5 0x36a448e410d932e 0x38040868e2113fa) (w 0xd04199833d003e 0x1134289401f93ea 0x2cec04c8234821b 0x265c16d8e2c8223)) (q (w 0xcf44b289f50666 0x2f5467c41198682 0x30bc52b81e7162a 0x1c945dc8abb097a) (w 0x4fc08484d5032a 0xb6c19e89650316 0x29e44fa8333132e 0x141c2ed41878682)))))) (q (q (q (q (q (w 0x1adc31584b50dfa 0x1cfc7978511058e 0x37d4709841b17aa 0x3c344758bdd18d2) (w 0xb6c1088dbf0e6e 0x303c511419592ca 0x177a189c6430cea 0x179425a83130222)) (q (w 0x7bc37e8a6d0d6e 0x335c21983010172 0x1cdc346819514ae 0x61c7008f0d1b7e) (w 0x37d41e78c6913a2 0xf7408c821117ba 0xcf44b2801f01a2 0xccc4cb82db11d6))) (q (q (w 0x155208cc9f50682 0x101c766846101f6 0x19d427482c71d06 0x1fa45118aa500ba) (w 0x3c347ab83e50fde 0x29e40c3875b1c02 0x37d41e78c6913a2 0x160c6ce821117ba)) (q (w 0x13541ee811914c6 0x7c068818b0212 0x265c16d8e1311d6 0xcf44b289f50666) (w 0x106c71441198682 0x147461b8a2314ae 0xb6c70981190a66 0xd044fa8965132e)))) (q (q (q (w 0x47208cc33d0666 0x2ee441389d10d46 0x358208ec33d0316 0x4400481b501da) (w 0x2b5c18c83d10436 0x3446e5418785b6 0x1c645a28716832b 0x2c3c74087168627)) (q (w 0x36745088953094e 0x2ffc4ae89630eb6 0x464710833d003e 0x4741e781688837) (w 0x12f4193870b08f2 0x106c4ad851d12c6 0x7c09f89f513fa 0x1d4408c8e21067a))) (q (q (w 0x464710833d12c6 0x1ce40e28ef6823b 0x23ca226c3a916aa 0xd2409081230476) (w 0x76437886e90696 0x1a7c50a8c0f035e 0x3ba44e8844d185e 0x207c41287db1552)) (q (w 0x254c3218e811786 0xb6c3858c090e2e 0x31a40468e2112b6 0x38041898ec10e86) (w 0x106c4b18d9d023a 0xcf44fa8e2113fa 0x135400f80d10232 0xccc719401f8212))))) (q (q (q (q (w 0x188436341098682 0x4761d58e568233 0x27544a18a0507c1 0x1a6c3758725104e) (w 0x2fa44fa82db06f2 0x2e14513853314fa 0xcf44b483dd052e 0x3bc400f83411502)) (q (w 0x2a0419e89691506 0x299a0d7c01f0682 0x1e546668a5b17fe 0x193c6c78a710d3e) (w 0x366415580d114ee 0x3c3408e897d1286 0x2e1453e8a27035e 0x2fa44fa89691502))) (q (q (w 0xf7400f833d0682 0x1cb43748dce803f 0x2ae46da8600823b 0x16745a041af9656) (w 0xde62d88eb68627 0xf861e7891f1ac9 0xd9c1b189291c01 0x3b3a1f0c3e113a2)) (q (w 0x27d408483e106ca 0x7c193833d0682 0x38c06e883e87c3 0x25f41bd89428837) (w 0x342c59481e70836 0x2fa44fa8969197e 0x7c1b083e1067a 0x393c36b401f87ba)))) (q (q (q (w 0x12c21f0c2ab1e6e 0x3974503443d887a 0xfe61fc83f713e6 0x11e6522854314a1) (w 0x389a269c54f1601 0x13bc37e45558d36 0x6d40e08d6109df 0x70616d80110866)) (q (w 0x172a2d8c59912ad 0x172e2c485e70c92 0x291a363ceb50c39 0x79c6b046db8d36) (w 0x1fa61738ca48de3 0x150c3f589c10c05 0x1fbe56c87e68c07 0x16c64fb85b10e75))) (q (q (w 0x22b67578d9112ad 0xc52479c55d0a01 0x194c313491f85b6 0x32e2494c701085a) (w 0x6e418a49c195ca 0x235c64141b9836a 0x132409e48d78e92 0x8a405249fd8996)) (q (w 0x31a40da81f9044e 0xe9c18b83191c2e 0xb6c0b081670f32 0xc640da846a8453) (w 0x1d0a3ccce17160a 0x26422982350622 0x3ec0d58559013e 0x224c58280bf1c42)))))))))) (q (q (q (q (q (q (w 0x7b40ef84f509f2 0x54c0ae8a931c3e 0x342c7098ec10602 0x114e07386cb05b6) (w 0xe9c0ae8ed903f1 0x224e07382ff0602 0x7f22b9c5730025 0x114c44945ad8b5a)) (q (w 0x123c0fe489385b6 0x2ce2247c0a10d6a 0xec24781ab02ea 0xe9c0ae815b0806) (w 0x342c6b08e170756 0x132c07386cb05b6 0x3cba0adc8930992 0x23da0aec9ed1d22))) (q (q (w 0x123e1a081ab867e 0x123c4a683431201 0x28160ba81009127 0x2e840f281f70801) (w 0x166c16d85ac8803 0xb6c70b8d048b37 0x25bc1b889b88b5b 0x3d4a4b6c96d13de)) (q (w 0x7942014a078546 0x576449815c9527 0x8a422981f90022 0xd4214846d08fe) (w 0xe9c1c9859b0d96 0xb6c180803b05fe 0x131c0804abb81ce 0x6d457b83d30632)))) (q (q (q (w 0x39c18080110372 0x5e476b41b985b6 0x15ca11ac319046a 0x8d411380a502ae) (w 0x22c2a0845508a2 0x387c05f84f50c26 0x7e40728e1308a6 0x166c55d84190372)) (q (w 0xec17f83a71c2e 0x2fe07382db0602 0xe9c64781b903f1 0xb6c180803b05fe) (w 0x28120abc0bf01ce 0x54c0fc87990022 0x11b423f822908a6 0x331c0ab80350852))) (q (q (w 0xe9c1c9859b017e 0xb6c180803b05fe 0x2b4c07240bf81ce 0xc0405f81e50c1a) (w 0x2fe16d8e1701ce 0x4f20a9c1f71525 0x56c0b0817916b2 0x132426383931b2a)) (q (w 0xbfc1d381f90066 0x13e426581531c3e 0xc0470b859b017e 0x5820abc0e705b6) (w 0x56e0ce8b5902f2 0x27f40808f4d02c1 0x132c263855902b6 0xe9c0fc803302ae))))) (q (q (q (q (w 0x385c26581531c3e 0x2fc27d84f90602 0xb6c2cd82ff0726 0x153c0ae403381ce) (w 0x13ec70f86cb0066 0x166c05f84f90996 0x39c16d83011c2e 0xcc0da84328067)) (q (w 0x2fc27c84c70996 0x39c16d859b0602 0x25bc0e8894c8067 0x1a9c5d840bf93ce) (w 0x26e43538a9882af 0x56e4f389ef12de 0x245a0aec32911f9 0x1fbc65f41b9864e))) (q (q (w 0x8d610481dc8453 0x2f0a228c6611aed 0x38476f4453967e 0x8ec14d825c88ab) (w 0x1e8c3e382a5155a 0x1a9c39287331156 0x4d41ae429b86de 0x6342c4829a826b)) (q (w 0x224c6ca89ec8537 0x275c4f7829b13ca 0x279c48088cb13ba 0xd764b7829b929a) (w 0x15c3fa87fd0b8d 0xbec39d835c88ff 0x21ac0d681e503c6 0x39c493803701c2)))) (q (q (q (w 0xd760e280c108aa 0x24044f888b91ab9 0x11b435b4559929a 0xd742ac89b88ae7) (w 0x38443582fb036e 0x4d21aec455006e 0xa6c4dc4135919a 0xd7409a857112de)) (q (w 0x6b40f281e3036e 0x39c22a886b124e 0x71417d82f901c2 0x376c09ac0370182) (w 0x27b471089f0835b 0x260c480833b0537 0x1cea09ac1ad026a 0x32144c141ad8ae2))) (q (q (w 0x293c00f891a86bb 0x18743568d2c88ab 0x335466b45599a5e 0x2b946ce457185b6) (w 0x183633c8c7a8b37 0x2e02309c6571bf1 0x9142cb466185b6 0x3d122cbc3971b16)) (q (w 0x166474546cb8d7a 0x22e662087128f33 0x37ca466c7990e75 0x27f626386fd05be) (w 0x32ca549c6211b39 0x27aa55dcaa51572 0x143c2a489db094e 0x278c25d852f0bae)))))) (q (q (q (q (w 0x33434d8d169597 0x29a44f3894d13d6 0x28445e287eb13d2 0x3bc08d844313b6) (w 0x232c4ee89d71596 0x175c3cb885f01a2 0x63429788450b1e 0x110e42a86ef13c6)) (q (w 0x134230850908b5 0x2072534c0ef0236 0x12c420a8acb8ff2 0x37d44f488d70c8e) (w 0x267c4ed82db14d2 0xcbc44986430882 0x1e5c22189ed0e26 0x278c23a849f111e))) (q (q (w 0x101c66486e5032a 0x21142eb808f114a 0x1e8c0a680211576 0x63460387311156) (w 0x344297858f09d2 0xa6e14d8dd68043 0x1a8c21e44158676 0x2a4035811b0a06)) (q (w 0x20ec09585c50002 0x203c3c3879f1036 0x1b84375872108d2 0x1cc40b5808f08ee) (w 0x5345608b830e6a 0x208c3d188a51666 0x10544c180211052 0x1e5c42285d7157e)))) (w 0x27744eb8abb105a 0x634297858f01a2 0x3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3894539594333688692896864510648345),(1,2150098839976533167854894152990724),(5,14631403653),(9,14631403667),(10,14631403683),(11,959366237305086064),(15,5704785945),(20,257522057164194992526507319301),(22,8560226109437932511365),(23,616565474636986251820003565725),(25,1148535015250239645),(26,125357748953229),(30,9740205152083120300036),(31,1764762774112797123438590556241924),(32,13208400238713586335751),(33,316950433490389787812334772265),(34,69823399088026170202333318),(37,136904634474695),(42,9740205143287027277828),(43,11953868503918762827780),(44,8560158537849054044293),(47,114910240514180),(48,8560190076241860485289),(63,14610172612439680614406),(64,34564086254850300066267488124841107589),(65,14362935495),(66,846779546229547167),(68,309521886523486867637536489532),(69,95668115996806),(86,130869245464505973024653331),(94,117661972979867),(95,8412580083309285474341),(98,12544200349672429264915),(101,12544182333623511719955),(102,267897727131297793740453417331652345778334388377927684),(105,824258248953725061),(111,959355791609077784),(114,887299847174111366),(120,15237393441090730926099),(124,6494015113553259962501),(127,100066363891858),(128,117658348609682),(129,117659959222418),(130,117659959279767),(132,140199812669465),(134,1049465171444646038),(136,70124744955084256478109830),(140,16040444007),(142,63145550654552837115972673070285791268),(150,959366237305085976),(154,959372284820365376),(169,8449559144797226287238),(171,7708197101385844333972135254269988),(173,7707939640083290698280769354727484),(174,100063678832664),(177,76774906955189633609343124),(180,16711630906),(182,59155027327946957275708018381730652258),(185,797232802361991302),(188,14362566807),(192,703177749821822150881258446868),(195,631418941092415526877835526294),(199,96718788228421267281387537),(200,871548477452536442068228349969),(202,12544348967910376710169),(203,106390084321065884673318929),(213,92367097438232),(214,1139527816599535680),(215,1032480683002407281767987511332),(216,10847144907794861588519),(217,124825206662251983023669283),(220,136347495440439),(222,100067035119783),(223,70126147164367078200500387),(224,8006850815420473450659),(227,15237474508084322050083),(228,76171514163677233965932569),(234,107598235323386772274356229),(238,6383334649110935617672),(245,1139537714687090857),(254,14631403698),(255,136903627808966),(257,108203030288100962167349295),(258,10846928735012546469922),(259,9297974253752610160668),(268,2535603291982183773509575847911444),(269,1035923583082487970),(270,102815948365981),(271,1035927981531652258),(276,7859159752747675648040),(281,1044928031409627173),(282,6752287546632903573640),(291,1117018063188656233),(303,139649251549209),(308,15827869416879370706970),(309,13134568225872584187940),(314,136352328237224),(325,869294245496037524),(331,139650862686333),(333,105561169854517),(338,742796666782169733297973993489),(340,2596457951153642076651117640908836),(345,2596457951153642076644520034271249),(348,58337570675921678262050950),(354,869294795788623926),(355,70124781871093701105991844),(362,139103590326445),(373,855787295844049043),(374,981896881436541108),(393,139102919237789),(397,12752183431),(424,76775239019109756154749091),(425,584365431650461100515561529484),(430,105565196853312),(444,1139533865859391584),(475,119686534117683002794442758),(478,136904768659655),(479,869297543762387078),(486,316946806270209086154976133165),(490,7084410014100092207265),(491,1117009262330716247),(492,139646634565697),(493,1144019321196298385),(496,7464550724837109141155108247576621),(500,102762089264516544363667481),(508,99140403611455553110999107),(509,262469585527588075253608267780),(510,250093812170447533423001124868),(511,887298196832829572),(512,69823915650907828718575762),(513,950348591616016516),(514,1022406185653944452),(521,11953940565911115702276),(522,105557411667993),(523,1837521430901375006),(525,1144013822027341973),(528,8560320698774203957381),(531,76473118411316372855619747),(532,1026932878649892996),(535,179226167279687),(537,963870937517965458),(538,15436677319),(539,15436792007),(549,279804977834523939713377796104),(550,7221164271270334230981395891265609),(551,128108541304969),(552,107599010086637867270250537),(553,13171430180025444933652),(554,17047388225),(564,15053020595190753755202),(565,923326993851793540),(567,986377388634980484),(568,89070240825423),(572,9187487474327342465108),(574,128452353245149422426816524),(575,2251609940124371713167009396408324),(578,68916741670850387210559620),(580,1139516820744904867),(582,507612242114560930430376452229),(583,11275280449),(588,114912656949392),(589,900808995714924616),(590,32644797613785568709779494),(596,812120101421584147896101642248),(599,12396644407632368042000),(604,139100369035427),(614,2150175607069896720337866078683142),(617,136904567333065),(621,1427417854162196049566013710300546121934905350),(626,102762421305909871135760404),(629,1139532216323973298),(630,8560320693827207323812),(631,1017932827092992149),(648,8523427196330986225810),(682,309519165702428374188352053273),(684,5132016674574107112406196358889606),(688,13171551798107648524348),(693,124826092304153396034289690),(696,69521130658562974120427669),(697,130307430506668),(700,871548476862213607912668135453),(715,58337570657900681810362502),(717,17114800357),(720,139103053717600),(726,824258248483946628),(728,1139527816330936360),(731,1135030266232471708),(733,1008906380210077749),(737,2096542207670886640602117310564065585510080379310240219140),(738,1576312102422495262),(739,1648378493627318318),(741,249116769371645160750235764972736978952221),(742,316950433453518819314602049624),(743,812122821726039217393512292360),(745,106115422937238),(763,126459139874978),(769,136903627808937),(770,13134568224770857787428),(774,9187541524126652276905),(777,107599010176718108034105380),(779,9187541524128263217353),(786,108203214755541699262816303),(796,70126220951332925597876389),(797,9187550532426693796009),(799,9187550532425552830630),(816,1031424932129874068),(833,115154538146259425812856854),(834,124826092412250233525387314),(837,126941380505638513257439277),(839,99438502518291394397257750),(841,255046176864330879080394727460),(844,123315045777652445849600045),(846,65305546110558776927524043133746167844),(853,9150544426797242687608),(864,13134626775416653520932),(866,76472380379407893694480530),(867,8707894651365021622436),(868,17047609518),(869,108203214796076295335501894),(873,102816485318825),(877,8412670129459619012692),(888,824258249222332564),(890,15643388478538002350130),(902,13134626781464303018020),(909,1022575348745992497062811754541),(911,116556353511513),(926,1139540462392541341),(943,207996898847158477818741964804),(944,224496517633718386492145986908729745885438107503951876),(945,14499438098204019703812),(946,14647012050793696116740),(947,2292174757820739162940200003551238),(948,14794766178158820032578),(949,129659803073003585993244677),(950,15089733908562725355524),(951,15089787958356128956422),(952,37782916796574630708518941),(953,765084727195193116863389728804),(954,3514649),(955,38690238323562511285649468),(956,3514709),(957,257522661737771761182796259363),(958,3547417),(959,9777152703221035737092),(960,3252489),(962,529870376669163829950157144080),(963,3350797),(964,4103511359879034376755541690397597659153285136),(965,14462598659850004201478),(966,21269940085029926593766806030534443037),(967,8707732492637753811089),(968,126035018195834416413818922),(969,117660026478755),(970,279805582444985181619504750612),(972,139103053717528),(973,114852675792889672457035836),(975,3350811),(976,8264988121268163969064),(977,3547421),(978,15532708014095745040434),(979,2474746155116704740840080767598614),(980,3186983),(982,3252519),(983,3350823),(986,3449129),(988,3547433),(989,3219755),(990,7121289989798757638278),(991,3350827),(992,3416365),(993,2531629),(994,2596457951153199170125421045161996),(995,3547437),(996,3350833),(998,12483649703),(999,855784546461098147),(1001,3547445),(1002,3383607),(1004,3449143),(1005,3383611),(1006,3416379),(1008,25756388876283897904649007684469039154),(1010,3350847),(1011,815242252061605928),(1012,118210252169363),(1013,136903627710633),(1014,3023169),(1015,7859159751647090278440),(1016,3547457),(1017,3187015),(1019,963870937719316643),(1020,3252549),(1022,3187055),(1023,3252551),(1027,3449161),(1028,3481929),(1029,3514697),(1030,1076457628526428294),(1031,14499618272979467206722),(1032,14610298737421724516418),(1033,974901),(1034,17046642753),(1035,3481959),(1036,3006801),(1040,933445479859504793384852684860),(1041,3449173),(1043,2596457946921479298736985873817625),(1045,3383639),(1047,106692057435979169445494806),(1048,11544125607),(1049,3514711),(1051,3481969),(1052,756693807639068712),(1055,139648849559684),(1061,3514721),(1062,1026909785281298532),(1063,855787295844180131),(1065,1032480683002407281767987249188),(1066,3449189),(1067,3121509),(1070,21270041536699583187071434083579592774),(1072,3449191),(1073,729668911339962396),(1075,954852191243370580),(1076,9150395797563105116225),(1077,864780198695960640),(1078,819744202422255670),(1085,1116981777828708472),(1086,89070240825368),(1089,15237560108916392214578),(1090,1134996176338190460),(1091,1008895386771816544),(1092,12617996332616766644249),(1093,4442367695447091975749065837281414),(1096,986394433817075869),(1097,12886278265),(1101,119860996178004),(1102,990909029164671124),(1104,14056995511447354933336),(1105,869297544702009501),(1110,9335115476717469499432),(1115,386269332112014665571836854288),(1116,13614273653678325694552),(1118,1067470223769706644),(1119,986391134744920196),(1123,2596457951153642076648368861839408),(1124,160630559199384287956843076351652633583686),(1126,139102516641816),(1127,14631403655),(1129,9408803350728748122263),(1130,123158725075033),(1133,117661166936153),(1134,1427417852666956546035325347934166358295781396),(1135,139651399491673),(1136,564532698138107373520033136656),(1137,123159664599129),(1139,623990696652070370195480543372),(1143,2190750330402161762012256058769428),(1145,846786653614383013252072882198),(1154,797232803100295327),(1161,7859128224800230776966),(1167,104465887043750),(1172,108203325431499792375685158),(1173,11274821687),(1176,119860458913820),(1181,1035945572509343772),(1192,911162558709686628011282538541),(1195,119860459012136),(1200,103065648997597245069918256),(1206,1135012671697289277),(1208,13134590743870720811049),(1213,9297974255401676275756),(1219,911162558709718157057434427433),(1230,1008923972261961824),(1232,136354073247864),(1235,9408708775686597656746),(1245,107901352059856588154208288),(1246,7708197101385844351988185782845500),(1247,2292162376909115265666066590277702),(1248,9408960999804443615394),(1249,2596457949944125916191783693893692),(1251,2190757759251544668352068463411268),(1254,982944339723124794798035222532),(1255,102263239450682),(1256,12483231802),(1260,99136086609449551411879961),(1263,119860459208768),(1274,12214345753),(1275,16980222140),(1277,140200484659367),(1278,68312426348514711881293958),(1280,103366241001619),(1281,1603406818917769252),(1282,117658549936274),(1283,92363339210797),(1284,103366240018453),(1286,103366241132707),(1288,136904701567177),(1290,107598567364772951415431204),(1301,116556353404969),(1305,13208900205893397577807),(1308,815240603533221972),(1310,138553096503420),(1312,139100771754132),(1327,881482829618542760213879627849),(1337,815243902067245096),(1338,8560320698773868552361),(1346,12886393012),(1347,136351521972279),(1348,126459139006569),(1349,21270183535850635891957489159732084809),(1350,117655865139289),(1351,871548477452536439868466921501),(1352,103366957998189880329822233),(1353,2089063),(1354,3088741),(1355,3121529),(1356,14020102025498287636539),(1357,3449141),(1358,139104060186805),(1359,139104060350560),(1360,2150158270771006118228631549427716),(1361,864796144299327633),(1362,3416405),(1363,120410953269398),(1364,3481957),(1365,11400574281844173340708),(1366,25942680003081725013854013281011702741382419578886),(1367,126459139874981),(1368,1026915284316102803),(1369,17114644673),(1370,3383655),(1371,2941285),(1372,3416445),(1373,1032480683002335215376782557204),(1374,871548477895258300936769216537),(1376,14020102025496744124445),(1377,12580949703387970306068),(1378,3121467),(1379,17114341559),(1380,118761685950662),(1381,2761029),(1382,16980082797),(1383,124259512524978),(1384,1071983720276500646),(1385,124259109585043),(1386,3449209),(1387,104465887043734),(1388,117110606307475),(1389,3121521),(1390,972895731307823254),(1391,2596388618048186536255428714168388),(1392,13023977845518911635516),(1393,2596457951153051749319410840993824),(1394,16711999717),(1395,2089023),(1396,139102516519069),(1397,125908175700131),(1398,1139528366422450359),(1399,138554371711148),(1400,2150158270771006118235229424582662),(1401,4103511359879034376757658085426249045511487494),(1402,871547570758171728897123156000),(1404,1139530017032069301),(1405,16711868629),(1406,136904567357609),(1407,139102986444981),(1409,2535558722512516134796365530431500),(1411,8560320674582800539781),(1412,3088725),(1413,139103590383789),(1414,7121258459103539544200),(1416,1139516820744978580),(1417,7859128224799693914259),(1418,779215655408902277),(1419,114852565098906732856778781),(1420,114852675792881974466060317),(1421,100617260679327),(1422,139103590424749),(1423,108203214755541697383784486),(1424,17114341563),(1425,103366241058979),(1426,1135009364772757533),(1427,9408708775686597656730),(1428,103366241099939),(1429,3416421),(1430,3023205),(1431,316946805938140662435689111593),(1432,7121289989798489202822),(1434,8560158545546373832840),(1435,100616656674966),(1437,105015240040582),(1438,69218936097140862746165272),(1440,139102986346653),(1441,11400556267445663858724),(1443,13134626772667739963428),(1444,8560320698775009566884),(1445,871548476862218111511825719321),(1446,14020102025497213894715),(1447,100617461989397),(1448,15348267596607023546456),(1449,12544200349122673451028),(1450,1139510223473844388),(1451,16980222149),(1453,139102919499930),(1454,9150616477794412150904),(1455,6936791021115491508372),(1456,1062977070912282820),(1457,139102986444973),(1458,1040457420286353577),(1459,1139541013154988204),(1460,1135012670756855861),(1461,1135012663307706392),(1462,7084373982552615551020),(1463,1148524020670529670),(1464,9408708771837367287942),(1465,139102516682909),(1466,114852675792878126175363117),(1467,140200283398294),(1468,136351656091689),(1469,16644554872),(1470,571997517122971441599870042246),(1471,1139527816331051062),(1474,16711753897),(1475,841876001916274286579799564317),(1476,1040449725517078678),(1477,864793395318464573),(1478,3121493),(1479,860289793879400594),(1480,911162558709718157058575302673),(1481,111225344855152483302383633),(1482,107599010140683813456879657),(1483,1062976521021759651),(1484,990912329042010308),(1485,8523427183136846692498),(1486,8560320698775009304709),(1487,124259244089522),(1488,1040457422299799716),(1489,9335169524312118607992),(1490,316950433490362758519331454996),(1491,103366643851412),(1492,103366643851428),(1493,106115422920868),(1494,995382389537726610),(1495,869298094726373530),(1496,7708197101385844351988185782779940),(1497,1144052856702607413),(1498,1040457422434017446),(1499,136347495358505),(1500,316950432235930115561029345305),(1501,7708197100478522779962659396091940),(1502,102762421292397422382063641),(1503,8707903660214080315556),(1504,139104060088493),(1505,12544240881519320178708),(1506,136904567349449),(1507,107598567378292548068286500),(1508,108205022599511317783584838),(1509,102762421346442267177754644),(1510,8523427179288354660498),(1511,107598567396306945705582628),(1512,13134568225872584286281),(1513,139646634762305),(1514,118209782268051),(1515,871543943390394555002683662368),(1516,1031427680909017257),(1517,2596448046424217520074248543731748),(1518,1040435979809603753),(1519,113945981157929734027739168),(1520,106115489988641),(1521,136904701550793),(1522,959370086871089309),(1523,279805582444863566835836362772),(1524,139650863104025),(1525,1031430429688086701),(1526,871548477452536442067221741593),(1527,14056905430107817787460),(1528,869292046472691846),(1529,13208332683068834390054),(1530,9372067513856114532461),(1531,103065095572752086300434468),(1532,2596457948433374528592112544874544),(1533,2596457951153642108186760862728240),(1534,15532644956004581916740),(1536,14056833363716612964372),(1537,2535603290470436162648534027829268),(1538,1031448570488528965),(1539,12544339963460102823956),(1541,102763306790159455309414420),(1542,12581746868562984452164),(1544,309517654655852345188011106340),(1545,869294244891959444),(1546,17046642741),(1547,14020102025498287677499),(1548,534854479687616651637969551493),(1549,14020102025497213886517),(1550,1022571721747150195846537592854),(1551,855784546461147305),(1552,139650191532057),(1553,13872514559910437724247),(1554,139650190876697),(1555,139650056658969),(1556,139649251450905),(1557,1144013823167242265),(1558,114852675792889672456699949),(1559,94566053412904),(1560,139654688481320),(1561,465521675725584822268471689356),(1562,14020102025497549430813),(1563,1117015858863579161),(1564,109961968525449),(1565,1765463836863447070),(1566,127007687327907),(1567,103368729025234195102449734),(1568,3088753),(1569,864791192133959733),(1570,113643749955255696165109847),(1571,846786653983331405525146026057),(1572,17114259615),(1573,103367511445551387431854150),(1574,11363757331797655191572),(1575,8560194570494699421841),(1576,812122821726079750340384202820),(1577,139104060137645),(1578,17114292407),(1579,864762055344726080),(1580,7627067462971090118860004261560356),(1581,911162558709718157058575507504),(1582,13909421561056030588988),(1583,125352715067437),(1584,103367511405016791560798230),(1585,12544339963460102824004),(1586,140200685731974),(1587,12214804533),(1588,1148522920622030982),(1589,869292046204256390),(1590,140200013987864),(1591,12953509912),(1592,100066833408053),(1593,64986884071755370049175686),(1594,117659958976631),(1595,123153423212629),(1596,869299743993495686),(1598,14020102025499026227260),(1599,140203706032315),(1600,837755300986986549),(1601,13872528070709923864664),(1602,105561236963381),(1603,1008912432222363744),(1604,139102986395829),(1605,74961259975859756508455032),(1606,11275280437),(1607,136903493492905),(1608,12482723893),(1609,106115691372688),(1610,7221379650771543236786418746949652),(1611,1556504),(1612,2596457951152867254853227287904276),(1613,139646634795129),(1614,968378385771675807),(1615,117655865073749),(1616,106115154411564),(1617,18777536198219978401174215792364224537),(1619,13134568226422339821604),(1620,9335083931726855446697),(1621,106115422937254),(1622,465521676315952699018382164108),(1623,49849214165255673119252566406924009493),(1624,69823915659915026832359586),(1626,108203214782563847118823462),(1627,131403183644834),(1628,1148544360092328098),(1629,107598235323386772274618404),(1630,16040902833),(1631,103366375415972),(1632,954852741670412434),(1633,116559172567189),(1634,1121526065091354788),(1636,12544222866021097381913),(1637,21270183513566204138226585967612239913),(1638,2292179711696774761222180664901661),(1639,139103053717532),(1640,119860459126838),(1643,963870937517965461),(1644,107598382910851810972770345),(1645,12581165904211053658148),(1646,1603340847951945795),(1647,12581147888163075162148),(1648,136904768676053),(1649,2109620692289638907222691686940680),(1650,9187455935386055524416),(1651,7121289989798757662854),(1652,14228635732),(1653,9150580424255361155100),(1654,13134590746069945851940),(1655,136352395354232),(1656,136352394838070),(1657,136351522816025),(1658,14056968488198980911154),(1659,1135009372893569078),(1661,1031427680908943508),(1662,59489889687644719326815724927050891286),(1663,2596457951153642117196160751501372),(1664,1860053724232704050),(1665,871548476862218111511624720416),(1667,532372554574119449421138993312),(1668,13577380161131920351280),(1669,103366375415956),(1670,1139514621720789020),(1671,1139514621720494104),(1672,815240603533221912),(1673,2596457951153642117196160751337520),(1674,7121294495048188510236),(1675,13134568226422339739683),(1676,864785694038827049),(1677,98967321780248),(1678,1148534466164719670),(1679,119988322832710093093519364),(1680,1148524020133937302),(1681,1148524020133961894),(1682,1765472083938951214),(1683,138546787590185),(1684,7261909810680061145035885890830374),(1685,1148524020469522592),(1688,1062976521022021796),(1689,13577380161132188991567),(1690,99517815881782),(1691,12987084341976316444751),(1692,8264956585624875040796),(1693,74960337607111629836582952),(1694,954873080286224409),(1695,139103523274924),(1696,846776247090577432),(1697,13134568228071808999492),(1698,1031434827398979717),(1699,100063678636056),(1700,13134563722822712401961),(1701,564567156804174040833103331528),(1702,8121090089),(1703,14056833363716612964420),(1704,316950432235930107864447950873),(1705,124259512262803),(1706,1144052855360430133),(1707,1049464070926041191),(1708,309519165554800378403080085529),(1709,1116992225403764856),(1710,105565330415641),(1711,869295345544437908),(1712,100617461989524),(1713,9298154421375527026716),(1715,2596457951153642090159166871412777),(1716,532377692804023237521668571282),(1717,2150185509078721673959301611405318),(1718,7221379650771543236788617971671108),(1719,13171551798108588179516),(1720,125906632220845),(1721,70126220951332925597876386),(1722,631424682789077917966160699526),(1723,107599010100150317097525289),(1724,2596457951153310035264936822022185),(1725,124830999246169991707115590),(1726,103366240927891),(1727,11953940565911115702281),(1728,567041827846181654322352562310),(1729,534854480019712088161209622676),(1730,105561236873240),(1731,911162558709727164258098479149),(1732,990912328639078547),(1733,869290396399935622),(1734,869298093518225553),(1735,16711983273),(1736,139104060399829),(1737,9335083931726721204393),(1739,140203236270255),(1740,16711999657),(1741,16040902827),(1742,2089190),(1743,13909331477518141374500),(1744,869298093518200977),(1745,125358956970084),(1746,990910679707459780),(1747,19608344260406572436250161416688418884),(1749,1139510223473844393),(1750,871548477452536443167740338208),(1751,2596457951152682773895092763861012),(1752,869295345544568996),(1753,7708157487304587219812791068827668),(1754,14020102025498287956060),(1755,56826413396900891879309452),(1756,777463219196379063835288641562),(1757,125906699329699),(1758,7969952822025367298181),(1760,1144016570403495997),(1761,37783433305411993647718429),(1762,116551789551637),(1763,1044928033423917201),(1764,12618036868861838139465),(1766,13134617770966043172905),(1767,107598567396306946577735716),(1768,105557411668009),(1769,12885336105),(1770,92363339243560),(1771,12886278197),(1772,8560194579840548241553),(1774,963870387895713817),(1775,14631403544),(1776,13134590746619634556964),(1777,13134644792563942072356),(1778,869298094726373552),(1779,106115154280476),(1780,139650192015385),(1781,1008906384169500697),(1782,954863188640956441),(1783,1144013269787713595),(1784,139650863120409),(1785,66498890031626628634001542),(1786,1040432131183288470),(1787,21270183513564692870271607638610706452),(1788,107599010140684363212816420),(1789,98960408911896),(1790,846776247090577541),(1791,8412530538214551486492),(1793,1144013822497169554),(1794,940909692462844517304478179436),(1795,1032480683002407275170045272084),(1796,13614273655877617418332),(1797,990909029164441747),(1798,104465886945443),(1799,316950433490434824910536146980),(1800,7896030721797245943845),(1801,1148518522240229545),(1802,2596457946921811353640012016230425),(1804,294039359974751091526189386406822727663676),(1805,77077802619001077528715431),(1806,7785341243557791547526),(1807,7859263334438789087366),(1808,17114800297),(1809,93091900251237576618647572),(1810,20771662155537440301522509057554415676),(1811,309519165960682791220285775897),(1813,2924887),(1815,2535603290470288584192343247396889),(1816,9408708775685859287174),(1818,20771662145633012960815346511126167597),(1819,102762421346442267177754649),(1820,1121501872546717721),(1821,1026920782679572580),(1822,819747494782476313),(1823,100066832850969),(1824,100067639099417),(1825,7121298999746523013254),(1826,136351657132057),(1827,9334921796641772249222),(1828,13134590743870720876589),(1829,1040457421293019305),(1830,8560190063046580011140),(1832,819747499278778393),(1833,1116993324915392632),(1834,1022572628662875835702933266454),(1836,17047437516),(1837,13171538285659498971196),(1839,114852565058374337016070204),(1840,8449581680390569533588),(1841,69823841719798750195630214),(1842,1144020420372275357),(1843,8486358061202238005416),(1844,125357748199465),(1845,93091900251240875354857492),(1846,102763306790159455309299732),(1847,7221379654700699738004498948890644),(1848,881516071130456509336536031252),(1849,113643749955258445078503512),(1850,9334872255946358702108),(1851,1121524415822626856),(1852,1139538264577581261),(1853,16711852233),(1854,1135043460841013357),(1855,7221003337553885376090680167538786),(1856,1121524415822856232),(1857,1044950023857815697),(1858,7516626985),(1859,2596457951153642117192310850134076),(1860,12581233460404688822340),(1862,1032487029973717286405496569941),(1863,107599010140682712871411717),(1865,1139547059999383672),(1866,8117549295912521187529),(1867,139654620258329),(1868,7896062250843532353714),(1869,1035945574925262912),(1870,3088713),(1871,139652338999399),(1872,869287090616336409),(1873,1139547059462307960),(1874,968391031967523014),(1875,127007955804323),(1876,267426182052122370021991555097),(1877,139654957015228),(1878,1144051210186719272),(1879,139103590588621),(1880,981896882174345348),(1881,7896053240895095750813),(1884,9297861642865298858037),(1885,124259243802771),(1886,139102919295133),(1887,8523427203480563409065),(1889,118761685704851),(1890,9150400301162933714972),(1891,115154796513274146086002756),(1892,126458199466008),(1893,140204444221493),(1894,9150400305012298367096),(1896,963870387090677800),(1897,9371761236095836373138),(1898,99516809379901),(1901,113643749955258444944179241),(1902,472949921383446610264605212812),(1903,7084364968756828586048),(1904,8264956589474239889504),(1905,6752301060730723270792),(1906,13135225789351465885749),(1907,2596457951153937301127937294794812),(1909,13134644787066249257001),(1910,68916741670855888258506900),(1911,1031423831544315944),(1913,1139538814198841509),(1914,5131996863603473467861876595720338),(1916,6715430087282637553718),(1917,76170185763941489494728765),(1918,1040457421158686884),(1919,2039897),(1920,139649251549239),(1921,1121501872545775641),(1922,139103053258776),(1923,9335119974268373672000),(1924,815244452360765464),(1925,9334867745748857036824),(1926,1139511323186798761),(1927,846776247090577452),(1928,107599010100150317097787460),(1929,130307430383661),(1930,846776246755106900),(1931,846777347407716521),(1932,316946805938140662435688980505),(1933,114852675792889671651598413),(1934,16643530793),(1935,16711868617),(1936,1148520721599053990),(1937,138555109113921),(1938,9150400302260767170618),(1939,968374536876777616),(1940,851279839268012056),(1941,13134568225872583958569),(1943,9150400302811999830056),(1944,13208620914545437368393),(1945,113643749955258445145481289),(1946,9150400307211321622648),(1947,911162558709727164258098618413),(1949,1116985074148778008),(1950,8560113505701406736547),(1951,15237762762653488046153),(1952,846786653429897554816791683091),(1953,117110539198621),(1955,1008906378531905561),(1956,8265100711259184210016),(1957,316950433490335737471323045908),(1959,819740896840089625),(1962,69823841895464978548695174),(1963,626472620031542074596320092209),(1964,7896030720147106062485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8639086950e59 0x1ae35183870e69 0x2a6158829f15e1 0x1cca095cbef0e59) (w 0x215c775429f99ea 0x10f61c989268563 0x110e71c8d5d1299 0x2d7a058c0b106b1)) (q (w 0xdcc000447585be 0x2d0c17a4477924e 0x206e66f8bc28963 0x22a4068877909d1) (w 0xc6241dc58f0e5a 0x235e37d84bb187e 0x1aa4131847b0c0d 0xffc20184f288f7))) (q (q (w 0x233c00a800b0026 0x27a637b8e94919f 0x24864cc83731241 0x24864908c811d71) (w 0x29a620f84191d61 0x40a07fc0af01fd 0x3846c14103815e 0x2adc1354abf85c2)) (q (w 0x35ac7884ab797e6 0x2bde26284c307f6 0x1144580c6a71cb5 0x2c065808eea88a3) (w 0x2c162c4874f00d5 0xa9c17a87c304c5 0x7c402c47c3839e 0x2c3e2f88bbe80b3)))) (q (q (q (w 0x224a599c5cd0c01 0x2ae45dd4b398442 0x19642ff4b3f9656 0x7440ab4b438d36) (w 0x1e6a0abcab91656 0x165c0b24b458e92 0x2b143974b59872e 0x367453b4ac58696)) (q (w 0x6d457d843294ef 0xdf435389bc96bf 0x4e44738248937b 0x38343f48baf06ae) (w 0x32e209ccc9d18d6 0xf1463542498022 0xc12473c3f507de 0x2fdc71b4b8181d2))) (q (q (w 0x114e2298a149707 0x269a078c12301e1 0xdc461649a785ba 0x2efe35189869777) (w 0x2fde39185770e59 0x9ca589c2e11625 0x362c2cb824502a2 0x30261c78de497ff)) (q (w 0xba617483bb0f9d 0x3d2a3e7c6a31995 0xb0463c4c0f8e46 0x165a616c3f507de) (w 0x1a6c6d9414f829e 0xbcc39a4c3f8b02 0x160434d8c3f1666 0x223c55c8b2b154a))))) (q (q (q (q (w 0xbce40987550e26 0x2fb261fc5811699 0x216408e4c7b908a 0x1c945dd411d9152) (w 0x329642b879a9903 0x3cca659c32b1361 0x3b2c4614cb98cc6 0x3c00688c50b5a)) (q (w 0x3441f88eb000a 0x21a22d6c00f000a 0x16b4385831905b6 0x21ac4628049008e) (w 0x11e007800d000a 0x11c41f83c70635 0x23140078005001a 0x11c19788b4808f))) (q (q (w 0xc6e34d86d48093 0x16b616e8389164d 0x1382023c32b008d 0x160454588699d12) (w 0x22d6205852b0e9e 0x29da461ce21107d 0x188421a48c595ca 0x19fe310867e886b)) (q (w 0x10da340c6210d01 0x17c453b44378c42 0x17de31085f68be3 0x29da557c621155d) (w 0x18d453b462d8c5a 0x18ae3158a768c6b 0x2a2231bc63714ed 0x18f453b4a898c42)))) (q (q (q (w 0x19063208a768c7b 0x86a10fc621043d 0x19b453b421b8c42 0x19c63388a768cdb) (w 0x29da33ac67514ed 0x19bc53b46738ce6 0x19ae3358a768cdf 0x29da317c62f14ed)) (q (w 0x17d453b42118422 0x18ce3198a768beb 0x29da361c6c314ed 0x10c453b46318c62) (w 0x85610a8a768863 0x29da105c20b14ed 0x85c53b420f841e 0x2b965da8a76842f))) (q (q (w 0x29da593cba114ed 0x30f453b4b97972e 0x28465088a769743 0x29da5daccc514ed) (w 0x35cc53b4c3d9a62 0x331e6cc8a76998b 0x29da31fc63f14ed 0x32c453b4be397c6)) (q (w 0x2d865b08a769963 0x2aca025c6210095 0x365c53b4ab38c42 0x2f365e68a769997) (w 0x29da31dc63b14ed 0x11453b4b899712 0x14462888a76808b 0x29da5cdcb9b14ed)))))) (q (q (q (q (q (w 0x39dc53b4cd39d02 0x337e75f8a7699ab 0x3b2249dc6211275 0x188452f4cf98c42) (w 0x2d965b28a7694bf 0x3a6a568cad114ed 0x3a9c53b4d058c42 0x18e631c8a769a5b)) (q (w 0x399a697ce6314ed 0x18842274d318c42 0x357677e8a76889f 0x29da5becb7d14ed) (w 0x392c53b41eb83d6 0x2f765ee8a769acb 0x29da6b9cdf514ed 0x39e453b4d959eaa))) (q (q (w 0xfe631083f89b2f 0x4320c3c621030d 0x100453b410d8c42 0x15c631085708803) (w 0x366a53bcb0f14ed 0x18841244b0f8c42 0x18863108cbc8493 0x20e2024c04911d5)) (q (w 0xcac41c4047808e 0x3c006804691d7 0x14006887d000a 0xcac43e4047801e) (w 0x144618046997b 0x16024800f001a 0x4aa006c7491971 0x1a6c45a86eb0dde)))) (q (q (q (w 0x16043a786590816 0x1bb43798c02801f 0x22946038732808f 0xbd43e88a9b0ef2) (w 0x163c06c8385008e 0xcf47108838808f 0x1261a0887b107e 0x9141aa80810115)) (q (w 0x2fc4246827706a6 0x122c038812f02aa 0x20600283970902 0x186a095c6db1491) (w 0x22a0aac5f10cd6 0x1463c408b800a 0xd56002880c86a7 0x31a2240c00516dd))) (q (q (w 0x1459d46db800a 0x11ae002846a901b 0x100a15cc0050571 0x142374403800a) (w 0x1016002840488df 0x2fc21ffc00507fd 0x1445f48b5800a 0x230e0028b70917f)) (q (w 0x362a59dc00519cd 0x146ba4b6f800a 0x2cc60028b3096e3 0x31ca5f8c00518c9) (w 0x1470e4c07800a 0x31a60028e4698cb 0x5ca639c0051c85 0x147184173800a))))) (q (q (q (q (w 0x31ae0028c6a98f3 0xefa022c0050089 0x1448943bf800a 0x222e002888a9227) (w 0x387a65cc0051a5d 0x145be4ce7800a 0x34be0028df296fb 0x36026bac0051b29)) (q (w 0x140884d81800a 0x156600285588223 0x29a2072c00501c9 0x144fe4a69800a) (w 0x165e002859693fb 0x2d620a9c00502a5 0x1409c4b59800a 0x2ffe0028bfe8273))) (q (q (w 0x30b23dec0050f79 0x140a74c2d800a 0x1600288e6829f 0xa140ba809f0115) (w 0x2ad467e428587de 0x2b1c53e48e79056 0x14602884a899fb 0x2f42254ccfd1361)) (q (w 0x10b43828c611c56 0x32c06d83fc98c3 0xcdc710895c8197 0xbd21feca67121e) (w 0xd4c1ac436b86d6 0xff419a8a629b17 0x17d417286fc9b2b 0x366e5638a669b33)))) (q (q (q (w 0x16ee53189e50b76 0x84466f84cb1735 0xff46ca85ba9737 0xfbc15d817287fb) (w 0xe3c60483bb175e 0x26b4197890e82e7 0xd0448742bb9b36 0xaee15d89e50b77)) (q (w 0x1d5c1558bdf0e25 0x30262f886fc97bf 0x29926cac5a114c9 0x36761fe899115fe) (w 0xe7c6d4c24f1a7d 0xde61bc8a649b67 0x2d026dfc343121d 0xff44c88a6506f2))) (q (q (w 0x7e45af86c486f3 0xbf458880371562 0x36546ce4dcb873e 0x18440f986b69b2b) (w 0xb8439c89f7110e 0xe7c588830505be 0x2c461fe899114ca 0x376e38b810d1189)) (q (w 0x29844128aa90899 0x2974558840b09d2 0x3b405780b51bb6 0x36742ba803705f2) (w 0x24dc52280d10a2a 0x154c38b8b1106f2 0x298c53283fd1322 0x243c6ca8a1d0576))))))) (q (q (q (q (q (q (w 0xbe465f8f4685f3 0x2644487839f12ba 0x2f4217cca6507fa 0x13a44128aa9159a) (w 0x19e43398a5d0816 0xe7c50e871705f2 0x264415d8a6314ca 0x14546ce857507fa)) (q (w 0x243c6ca8a4501a2 0x298a17cc379126e 0x342a226c2bb0e2e 0x12e419589ad0ae2) (w 0x19c4530897112ee 0x2d4c4128aa9089a 0x3442ba839f14ba 0x3c7c5288937148a))) (q (q (w 0x365417c8b8512ba 0x298c6ce8379121e 0x29941fe89910576 0xde433b871686f3) (w 0x1c6415d8a6305f2 0x285217cc2bb14c6 0xcf44ae437983a2 0x2794533890f1c42)) (q (w 0xaee15d8a6305f2 0x100417cc0e116f9 0x40448283f28803 0x27041098011140a) (w 0x299c1e38ad7123e 0x2792226c2db17d6 0x3d1c22689c1867a 0x113638c854312ba)))) (q (q (q (w 0x1132528ce2114cd 0x54c276444d9b1e 0x331c66244ed8996 0x19cc195895c94cb) (w 0xb6c16f89ad14ca 0x150c2a780830df2 0x7ec21989ac94cb 0x2b3602982250656)) (q (w 0x51411d803f0235 0x9741318d17028e 0x2cac59f8775054a 0x2b343d987b70f82) (w 0xe241ce8169126e 0x25dc153833d13ca 0x28bc003801903e6 0xaec530869b13fe))) (q (q (w 0xd8418081c500a6 0xe6c4e0401985fe 0xc0417f801903f2 0x25742268a5d1e92) (w 0x646968f468033 0x1454321867312ba 0x153c50e84d508f2 0x6638b8a650a86)) (q (w 0xd841c38be5126d 0x6438c41458576 0x10cc0da8f488033 0xb6c56c82ff05fa) (w 0x235c66b84f88eeb 0x15d40fd84071056 0x2c0455b8ce310a2 0x1c9435381d11dd6))))) (q (q (q (q (w 0xe241cd816912ee 0x19244ce85e70576 0x1dd41b082db085a 0x14547a380531382) (w 0x28742268a5d0a86 0x1c6423c80190a9e 0x29444ae401989aa 0x163c71a40198032)) (q (w 0x5a449b8725089b 0xaec1b08389073a 0x64522801f13ca 0x163c06884e888f3) (w 0x25dc23c87a1126e 0x21643bc8ac716e2 0x287434d840b14be 0x1454321867d14c2))) (q (q (w 0x279415d87190e2e 0x257400c8a45003e 0x297223cca670bf2 0x331c4ae84791b1e) (w 0x2b1c7a3447992ba 0x7c4f2847914ce 0x32da00cc019148a 0xfb43a081b704ca)) (q (w 0x11e65d483c1134e 0x1c944e887758712 0x355c38b47a18e16 0x267607284f68f6f) (w 0xbd200cc019121d 0xdb454c47738ee6 0x99c0978b58934f 0x3c824e0c2b9116a)))) (q (q (q (w 0x348453349ff85c6 0xb741c482fe943b 0xaec39787251392 0x27241c489e4945f) (w 0x299633d842094bf 0x1d245dd8a970019 0x2c3c3a3400d8e4a 0x299e1c489c88e8f)) (q (w 0x7c6a88a5f0605 0x101c52280ed186e 0x6415d861b1692 0xb7c0048011121e) (w 0x17cc1fe8991027e 0x2a5e1a1895c94bf 0x1d244878a5f0cf6 0x264400c8a6314c2))) (q (q (w 0x299a52fc2bb07fa 0x1bfc0448b230e4a 0x27941a1895d0cea 0x298c15d890f0682) (w 0x299e1fe89910032 0x26b41048c87123d 0x64531890f065e 0x279255bc3fd1322)) (q (w 0x298c4878ab70682 0x2ade1fe89910032 0x2adc34084310a19 0x31dc4718a45098e) (w 0x298c5308a670a2a 0xe1c1fe89910032 0x297c52e89770576 0x376464983148d03)))))) (q (q (q (q (q (w 0xd044d689e50412 0x1a041a1895d065e 0xb7c487801914c6 0x2cc2340c3fd1322) (w 0x26b44f288e3873a 0x64531832f0682 0x24dc48783fd1322 0x298a340c68114bf)) (q (w 0x264400c8a679b7e 0x2b364ae8ab787fa 0x3b8454b46818d02 0x64531890f0d02) (w 0x1a061fe89910022 0x82c4d68c870629 0x229456a8c83065e 0xe244e487250e5e))) (q (q (w 0xe1c1a089e51646 0x1d244bb86a3121e 0x6453182df0576 0x264455b895d1dc2) (w 0x257452f801107fa 0x298434088d5156e 0xff44c8801914c6 0xff418089908d03)) (q (w 0xb6c19789ac91ab 0x243c69c88d514bf 0xff44c8801914c6 0x297c48748d58d02) (w 0xff44c8801914c6 0x2f746e38c9294bf 0x2ade321864d0422 0x2c4652f8c8717b9)))) (q (q (q (w 0x3b9a5d4cf490601 0x30dc2c788270dd6 0x2c4437f8ba9148a 0x25744d689e5156e) (w 0x297c1a1832f0682 0x1a8c48788d5070e 0x298c530874912ee 0xaec1fe89910032)) (q (w 0x367c38948d58d02 0x1c3252fc6e10dd2 0x1cbc04488a510aa 0x7bc52e865714be) (w 0x1a8c487834312ba 0x298c530874912ee 0xaec1fe89910032 0x6461b88d5038a))) (q (q (w 0x2ade48783fd1322 0x272449b83bf152d 0x279455b8371070e 0x298c4bb890f003e) (w 0xaec1fe89910032 0x15c56584ae877f 0x5144bb447388e6 0x3b8417083bf148a)) (q (w 0xff44c888d5159a 0x27261ce8be4828b 0x264400c85bb14c5 0x145427b45bb87fa) (w 0x2b543098c59080e 0x279451788a510aa 0x132c52e81450b76 0x3d245668ee103de))))) (q (q (q (q (w 0x23540e283bf148a 0x298435187490d02 0x6453189770576 0xc520a2c3fd1322) (w 0xf0c10d43bf8436 0x1f821fec7e917aa 0x1c940b3815f0aea 0x8a22ddc2cd06da)) (q (w 0xfb2114c24f0736 0x2d0a309c2bd0736 0x139e20584e70dde 0x281413781390499) (w 0xc4407683eb0062 0x287410682bd015e 0x2f64145872b161a 0x79c09f8b2305b6))) (q (q (w 0xd044f282290736 0x884487833b1322 0x287215dc2bb028a 0xaec0158887015e) (w 0xb6c1cd828b1646 0xd044c889e503ce 0xaee48781450676 0xaee15d8a5114c5)) (q (w 0x37ac197801914c5 0xaee48782bb135a 0x20943748aa91685 0xafc15b808a8623) (w 0x27941d38b30857f 0xcbc1a08991135a 0x243c5288a630676 0x5160a282bb126e)))) (q (q (q (w 0x257215dcc9307d9 0x2792340c14514ce 0xc7c4d683311b36 0x5144ae80191322) (w 0x30443b940198d02 0x99613282b8828b 0x66c5b788b51b6d 0x149c2e742b98716)) (q (w 0xb6c1cd82fe8a4f 0x4400480ea8d03 0x1dce28a845e81d7 0x175a3f0c33b1b09) (w 0x188a443c4a10b0a 0x320a46ac493092e 0x28fa487c7550a6e 0x24de4d289dd158e))) (q (q (w 0x28fa4aec7551469 0x1bbc46a49779526 0x23564158ab509fe 0x14c32a84491006) (w 0x195624a84930922 0x179c324840b1b4d 0x264624b84930922 0x21724d6c69b1469)) (q (w 0x1a6c3a789e58bce 0x190c33c8a351462 0x281624b84930922 0x28d250ec9911461) (w 0x25dc6634a2f8e9e 0x232625e88c8948b 0x29144aa83371211 0x15462a88018948b)))))))) (q (q (q (q (q (q (q (w 0x1d5433188b91a65 0x3a742224a518a6e 0xcec4844a5d8e26 0x18f2530ca45146e) (w 0x310436a4a638862 0x4c005847094cf 0x2ade2cc8a97802a 0x622a5c54b0031)) (q (w 0x153400c41a5834a 0x151e2a380188a9b 0x622d4c5a90031 0x168c00c41a38346) (w 0x12ce25980188b47 0x622d2c5a50031 0x167c00c45a78b4e 0x12de25b80188b3f))) (q (q (w 0x6225ac4b50031 0x14fc00c45458a8a 0x17662ec80188a7f 0x622c9c5930031) (w 0x67c00c45958b2a 0x6760ce8018833f 0x620d3c1a70031 0x176c00c45e38bc6)) (q (w 0x17762ee80188bb7 0x622efc5df0031 0x17242db40198bc2 0x154e2e485528b6f) (w 0x16d22d9c5c90b65 0x17242dc45b58b92 0x6a62e481a88b73 0x25422e4c3451241)))) (q (q (q (w 0x1c1462345e18eb6 0x14629c80509243 0xaca4a8ca050ce5 0x1d6c3c642b38ea2) (w 0x56e4b6815a8f1b 0x4724b6c7251589 0x2994238411d8d36 0x7bc24485f105c2)) (q (w 0x195c4aa88e117b2 0x1f403d80790cca 0xe7c233846508c6 0x2422502ca611316) (w 0x165454b4ac58a76 0x2b3657f85a51597 0x2c46530898b158a 0x2b2e39d89f71595))) (q (q (w 0x2c8e5308acd1315 0x1ce43468d331469 0x15d42e88849106e 0x2c8c39d84950922) (w 0x29844c5839f1622 0x21245028a349093 0x21244ae8acc9093 0x1c5a424ca611316)) (q (w 0x281651b895d8ce2 0xd0448448499092 0x27741a08a04959b 0x2422424c9091092) (w 0x2c464ee8a05803e 0x2f82591ca611315 0x29445654b318532 0x285c39c868d146a))))) (q (q (q (q (w 0x1bbc4e34a519092 0x102c2498491137e 0x2b2e46288e0937f 0x28d43338eff137e) (w 0x25543468ab71452 0x1cec2ba8cc70e72 0x1f403d807913ee 0x285c233846508c6)) (q (w 0x1c0c49b48499092 0x24de4248a3714a2 0x131c5d089131a15 0xb6c49b8a051452) (w 0x1c043818785134a 0x1e44248a3714a2 0x1194231807d00f6 0x2126530898b08ce))) (q (q (w 0x28dc710833d12a9 0x21241cf89dd147e 0x27741a08a611316 0x29844c58849073e) (w 0x124446448499212 0x2122464c4950926 0x124c46a484992ee 0x320a46ac705092a)) (q (w 0x363c47049378eae 0x193451a49bf92aa 0x29462a38718940b 0x176a55bc2950231) (w 0x2a5a050c5dd0142 0x28454bc59f0b26 0x1cfc0be82950116 0x14fc263850f0e86)))) (q (q (q (w 0x2ea62188ea482fb 0x5f451f4bbb942e 0x2a5e54b84f282fb 0x12444f2c69b13c9) (w 0x212451d84970926 0x7bc0fb805e97c3 0x1074593845d08ae 0x28da02fc54b0802)) (q (w 0x199c3318955198e 0x29844c5805f142e 0x153457e44018c86 0x19343288a3712aa) (w 0x2f8c50b44018802 0x195c32c8645146e 0x1c62200c4011462 0x14a448444578a9a))) (q (q (w 0x21e456a8c4508bb 0x125c24887490daa 0x1a6c200817d145a 0x30de4248a3b146a) (w 0x28c461b8457146d 0x69c04b8018986f 0x9dc58787450902 0x25cc0fa839b04e2)) (q (w 0x342434686a30532 0x28ec24b84910daa 0x23524b9ca351092 0x262c4b9887508ba) (w 0x1d24516840114c2 0x5f461b8457146e 0x11764248a3b146a 0x2a5a02fc66d00bd)))))) (q (q (q (q (q (w 0x13fc22284bb080e 0x223444b882b1016 0x17c50b85250e26 0x1254249849108ba) (w 0x1c042008a611316 0x115c51b8749145a 0x28ec51a817d186e 0x277202fca3f1092)) (q (w 0x115c51b805f159a 0x26946b2895480bf 0x141422480f700a6 0x225c41588d51016) (w 0x242450b8083111a 0x17c28a854b0e26 0x115c51b87010e92 0x5f45168401186e))) (q (q (w 0x12542498491146a 0x352a02fc8491476 0x301436a417d898e 0x202c41b8a33088a) (w 0x223444b8895156a 0x125c24984910e26 0x10064248a3b0e92 0x117656c80e908e1)) (q (w 0x124434d86570da9 0x23564248a3b092e 0x25ce17082df08e1 0x107450b86631469) (w 0x107450b853714ba 0x1d2c2498491080e 0x10764248a3b00be 0x12ec26384ff1459)))) (q (q (q (w 0x162449780e709f2 0x20ac42585d10aea 0x1244389888d112e 0x17c3a584950926) (w 0x17a27fc8491476 0x29d44aa4a33958a 0x190c32986690be2 0x79456984708ca7)) (q (w 0x285c50285f1164e 0x272449744718ca6 0x1a344848e1513ba 0xc0c30f8361159a) (w 0x124423880e903ee 0x212451d805f0e96 0x186a238c6431466 0x11c437c897303ee))) (q (q (w 0x107451984ff0c86 0x22e446a441d9646 0x1d2c51984718cae 0x28c44248a3b00be) (w 0x255220eca35083a 0xf1c4848bdd0686 0x125429b8dc313ba 0x2eec4248a3b05b6)) (q (w 0x26942638033116e 0x1c0c4c58a3f0f0a 0x1b8440986ff0e02 0x1f403d8079083a) (w 0x17c233846508c6 0x107473d8a36883b 0x125c2488e8689ff 0x28d437088491476))))) (q (q (q (q (w 0x1e1230fc4ff142e 0x1e4382865395f6 0x1194231807d00f6 0x19a620e8a3708ce) (w 0x1e430f88e1118a 0x1194231807d00f6 0x187e20e8a3708ce 0x2694696845d1a15)) (q (w 0x29144c584fd0e12 0x19a4329841d146e 0x1ec03c861f06c2 0x119c232846300fa) (w 0x28da22ec41d146e 0xc6a30fc41d15f6 0x201c51a8a3110f2 0x14c32a84490cd6))) (q (q (w 0x1244321895112aa 0x212451d84970926 0x147c22e841d146e 0x13fc50b861f145a) (w 0x28dc38b890900be 0x28ec02f8a2f083a 0x1954484405f9092 0x2324518431b9dfe)) (q (w 0x3bfc38b88c50c86 0x26fa20ec05f1452 0x1e420e89910636 0x1194231807d00f6) (w 0x17c5148eff08ce 0x331c6c78a1c883b 0x151a22ec05f1452 0x28ec38c8497945e)))) (q (q (q (w 0x1c1420e44ff9092 0x19ac27f8a17145a 0x271a20ec7170cee 0x232420586e3135a) (w 0x17c51484930922 0x154227fc8491476 0x1c644248a3b145e 0x13fc24b87848c3f)) (q (w 0x1074518861f142e 0x1c6438b85150c86 0x118c03e807b00f2 0x212451d846708ca) (w 0x28c43828be0883b 0x190c33b8671146a 0x107478f8a2d0e2e 0x1c1c68589a4892f))) (q (q (w 0x1cc433580c106c2 0x2a9455c88e11816 0x34dc56f88450816 0x125424885810a56) (w 0x118c03e807b00f2 0x17c514846708ca 0x29144c588491476 0x1c5c24b8a17083a)) (q (w 0x2b2a24ac6e50dc2 0x151c516870509fe 0x1e424a87191dfe 0x1194231807d00f6) (w 0x190c24b8a1708ce 0x29443c244958e2e 0x1f403d807909fe 0x285c233846508c6))))))) (q (q (q (q (q (q (w 0x13fe38b8643092e 0x1c6418d85470f09 0x118c03e807b00f2 0x125c50b846708ca) (w 0x1e427f8acb092a 0x1194231807d00f6 0x125422e895508ce 0x242203cc497142e)) (q (w 0x211c403844900a6 0x255403c85811a6e 0x28ec249849108ba 0x107402f8a291092) (w 0x1c5c3218497142e 0x100203cceff092a 0x1ee03c8a370cc6 0x28dc03ec3431211))) (q (q (w 0xf9c118431b80f2 0x7bc5ec8bdd0422 0x262c4d282db07cf 0xc6c4aa8a61065e) (w 0x19b4484801f13ba 0x1e451b805f1452 0xb6c33783e68637 0xf9c03e895487cf)) (q (w 0x29844c58079146e 0x1f602f8a291622 0x25540f7807b1469 0x1f44d28703065a) (w 0x28a403c8a370a62 0x285c530898b00be 0x13746da407b8636 0x2b546fc860118b2)))) (q (q (q (w 0x21dc43c8b2b1572 0x1d2446a869b0cae 0x212451d805f1452 0x71451a8079146e) (w 0x242203ec07b1462 0x28dc02f8a290a6a 0xd8465f405f80f2 0x1c0c63e89a50637)) (q (w 0x2ae44c5805f08e2 0x235434d887714c2 0x28c403e8a350e92 0x28dc4248a3b00f6) (w 0x8ba02fc97700f2 0x2c6c6498c6b00ba 0xb6c0ef82091c1a 0x12dc0d3801880f3))) (q (q (w 0x1f60cf808a80f7 0x100639a81c51da9 0xa7635f829d0db9 0x25ba20ecdd9120d) (w 0x23f222ec8f9003e 0xe9c5064463864a 0x7c07180dd10fa 0x23f419288f688cb)) (q (w 0x11c602e890688cf 0x21aa232c46508b9 0x11741d38465141a 0xd4a22ec0dd01c6) (w 0x12dc22c449180de 0x124e043890488b3 0x2b4224ac39f197d 0x2f5404144978422))))) (q (q (q (q (w 0x86a26ecd650422 0x17c55644ff836a 0x1fe02f807e8c3f 0x1e2a329c05f1021) (w 0x17c3b7465580be 0x11a602f84688cd3 0x1da2398c05f101d 0x17c3b0476980be)) (q (w 0x1a7602f869c8ec3 0xeda3b7c05f15e1 0x17c26d43b780be 0xfe02f803e89b7) (w 0xfea2e1c05f0b85 0x17c6b543fb80be 0x33602f80cc8f0b 0x1a623c5c05f1541))) (q (q (w 0x17c054469980be 0x203e02f8af68153 0x277a02fc05f0195 0x1d9403f40cb8b4a) (w 0x13c26285c11023 0x20cc2e785030a0a 0x212621684a71016 0x334245bc75b18b5)) (q (w 0x27f245cc59f0b26 0x39d44bf48c99aea 0x1dfe3bf803c91ab 0xc12470c7f90ca5) (w 0x131c5d44905873e 0x24be16d86fc9213 0x254637e84d103f9 0x115a4aac39d1401)))) (q (q (q (w 0x25ce35183871c4e 0x29f44b98e7b144d 0x48c061814a92e7 0x25de10b891e8297) (w 0x30b41f681a706a5 0xa34045498b8716 0x7ec69189a89323 0x26b61d087bc934b)) (q (w 0x26a24dfc39f1499 0xf3c52749c98652 0x67c0d3808a93bb 0xf3c19289a893fb) (w 0x11e44ac874313c2 0x281652783910da6 0x1ef250bc32f1215 0x11b435947bd874e))) (q (q (w 0x28761a0890a8d67 0x2562514c1190e7d 0x28be4858a2d867a 0x242c516ce211459) (w 0x28c65278a1d1496 0x28c44f0832f1a39 0x2862519c90b149e 0x1d3c2aa8e0f0ce2)) (q (w 0x293c38b8481034e 0x9b41b983ed07ea 0x255417e8933038a 0x28144e2872505c2) (w 0xe6c4858a49148e 0x28c44f08a331496 0x28de1958958946b 0x32fc4d48a4f16e2)))))) (q (q (q (q (q (w 0x242c51a886703e6 0xe6c5198a4b141a 0x242a519ca3113c2 0xf4408c4a358656) (w 0x293c3a18a3b8e7e 0x256251fc7170cd6 0x28fc4d48a351b1e 0x285c5254a359466)) (q (w 0x28744f04a3f946a 0x26a40fa8db1148b 0x28cc51a8a4b147e 0x18042f2892e9467) (w 0x28ae5158958946b 0x26a251fca4d1e1a 0x28fe51f8a5d942e 0x28cc51f87171495))) (q (q (w 0xf244068cac94c3 0xb241374a759186 0xa54551824d1c42 0x293c3a1873f14ea) (w 0x7cc65f83050062 0x12e452583a9140a 0x1bf4557862a952f 0xb845aa8a4f0e7e)) (q (w 0x1abc25c8a9710ce 0x226c1d4873b0ada 0x28cc5268a610d62 0x7cc17088668d5f) (w 0x28cc51f86ae94c3 0x29da519cbc10d5f 0x19344ac8a4703ce 0x264251fc6650cae)))) (q (q (q (w 0x3124527499182ee 0x291c6538348952f 0x9cc0e281f50472 0x1204527423984ee) (w 0x215411c809304e7 0x1cbc44f88a50fb6 0xe6c50289c50e4a 0x28fc5198a4d0e92)) (q (w 0x297211cc3b30d5e 0x8e41b989330f7a 0x28144e283ed07ea 0x8e65198a4d0736) (w 0x25641968a971351 0x8e611c82bd116a 0x26a23dec741149d 0x24c4c84a05865a))) (q (q (w 0x2922138c27704e2 0x2dc211cca450472 0xfb24c8c39b1e2e 0x28ce1e38c49116a) (w 0x28341828a6105fd 0x13fc316892e947f 0x2bc56b83190786 0x36c40f98867016a)) (q (w 0xcac4d482db0e2e 0x28344858a3f0442 0xf0e11c8a4b0736 0x184c15e827107e9) (w 0xe6c1e1895903ce 0x388452542718d5e 0x9c44f08a2f149e 0x12041f642398472))))) (q (q (q (q (w 0x9c60cf81a7116a 0xb8430e803901d9 0xbf451f8f150df2 0x28ba1e1c1f50736) (w 0xf0c4f0861d9b1e 0x1a345e08a4d0256 0x297452543c38472 0x2874525462d8786)) (q (w 0x4aa1e1c9e10786 0x18b416d83c317d6 0x2f04526412b8472 0x4ae11c868d0256) (w 0x293411ccb671539 0x1c4c4478ab91902 0x291c32b812b12ea 0x6a21e1ca490eaa))) (q (q (w 0x31241f6809f813e 0x293c4d48d2b078e 0xd044f083c30e06 0xf0e38f890b027e) (w 0x34ac1e3897716dd 0x1bfc3818a4f1352 0x293409582388c5b 0x223c55c8c810473)) (q (w 0xd044f0862d0e26 0x1c7c1e189331216 0x29243aa8a470cae 0x31aa1e1c12b12ea) (w 0x18b61f683ef033e 0x4943c546af9456 0xf1c50249778246 0x293a502c6af149e)))) (q (q (q (w 0x28145224a2b878e 0x69c0024a058786 0x69c1fa4a2f9926 0x293c1e5848118d6) (w 0x29143578a0512b2 0xf1c52e43c38786 0x1ef2357ca45149e 0x195c68987bd8d76)) (q (w 0x384c5274a058e92 0xfcc0cf81a70116 0x26a416d8a050532 0xe7c5268725142e) (w 0x25d434f86af148a 0xd845248a470256 0x3cda357c9590786 0x29341cf89e10f7a))) (q (q (w 0x225455c88371902 0x1bfc38f8713111e 0x195c095897517ba 0x27823dec2db0eaa) (w 0x291c3de8a1d1456 0x292435789590786 0x32044df89e08f7b 0x26fe4478ab90652)) (q (w 0x1c0c4df871f0e25 0x1abc3aa87bd1352 0x291c32b812b12ea 0x11ca357c3c31492) (w 0x3b6c303843f0e3e 0x19444786e310aa 0x35e46b388a500c6 0x1d2464087c502ae))))))))) (q (q (q (q (q (q (q (q (w 0xe7c4998a4d0e4a 0xd8432b869f073a 0x278221fc2a703a2 0xf0c357843f067e) (w 0x2924523812b12ea 0x27144ee8ce88787 0x2c844f0443f8786 0x21463544739392)) (q (w 0x21616e83ed07de 0x271421f8473149d 0x1fb41f243c38786 0x293c5168a4a887f) (w 0x64c57383e488e7 0xf0c23946af8eb6 0xfc2e144739216 0x23ca01fc08f0876))) (q (q (w 0x21bc3b2873101e6 0xfc36c85c710e2 0x345c11d840d0dde 0x37343038d771a92) (w 0x21e412e826308f6 0x20ac3e08b2b167e 0x1a7c3d887b30f6a 0x269201fc1d106e2)) (q (w 0x355c01f82250656 0x27e411081d100a6 0x190c5248a4711b2 0x38844ac403f9432) (w 0x4ac4ba803f011f 0x1c6448587170a2a 0xf0c5258a511486 0x23a01fc47313c2)))) (q (q (q (w 0x292c524803f054e 0xfe09589750786 0x24cc047c39d18f1 0x2fec14c890b0aaa) (w 0x286401f874f094e 0x1e845238a490d3e 0x11cc4f087170c86 0x25d41b883c31496)) (q (w 0x744707403f8256 0x154433889590e9e 0x25d41b8803f0cfa 0x1c645248a470256) (w 0x11cc4f087170f42 0x271201fc3c31496 0x11cc4f0803f0eea 0x154438e403f949e))) (q (q (w 0xe7c11c412b8cfa 0x11cc4f0803f149a 0x8e62d28736807f 0x177a1e1c3711531) (w 0x187401f44738aea 0x36ec51c45c39496 0x27ea30ec39d1abe 0x924660467d878e)) (q (w 0x19f427f821b1ac2 0x19ac52783c7123e 0xfc30e87171b1e 0x86e52585c313c2) (w 0x28dc5258d8f007d 0x86e485821b1352 0xf9c4f04249865e 0x26a41a1834112b2))))) (q (q (q (q (w 0x86c485803f0492 0x68e0d1808a807f 0xfe5278ab3007d 0x35b2124c21b148a) (w 0x2a0a27fcaa51656 0x163423445c39936 0x324270876d0afa 0x350c37785eb0046)) (q (w 0x102c2ff8e6f0c0e 0x2cca011c5310cba 0x1b340b644018802 0x2bfc541416d893e) (w 0x34427485750b1e 0x195c34d8c948afb 0x27c22c6cb2b154a 0x187648d801f1cca))) (q (q (w 0x15f630e857d1285 0x246c00f89f1154a 0x1b361978a808c3b 0x246c00f857d13e1) (w 0x289c5488a5a8afb 0x2a040958a51198e 0x20b448d89b71842 0x3c756461d8c3a)) (q (w 0x1b34110871714fa 0x18764db891b0c3a 0x1db64db832f1235 0x1c5c6638bd11d59) (w 0x1ce4346876d1502 0x15f44128aa90442 0x27c430e8a83073e 0x1c5a2bec91b003e)))) (q (q (q (w 0x102c366861d9d5a 0x246c4db82210afa 0x246c6c786cc8afb 0x3564513476d94e2) (w 0x26dc2be876c8eeb 0x14d438c8a808afb 0x15f648d857d0a2a 0x15544be86d31b81)) (q (w 0x88430e891b12e6 0x363c53887190a9a 0x1db6732894314fa 0x2b642788e031209) (w 0x1db4541839f15fe 0x246c6f8876d8e32 0x246c366857d149e 0x2e0441f457d936e))) (q (q (w 0x2b645948e030d9b 0x296a3dec39f0f63 0x323c3f58a4f032a 0x311452d47c19236) (w 0x320c1f3804514e2 0x289c3e08a810a76 0x2294713882315aa 0x246c58286a30e9e)) (q (w 0x79c6d847c18afa 0x15f453e87c112fa 0x2243728c028f83 0x3042c785350d36) (w 0x2fac1458a4f14e2 0xb6c48d82210452 0x1e1451342298afa 0x1140928123047e)))))) (q (q (q (q (q (w 0x296c6dc83490bfe 0x311437386e30396 0xecc32b808918b2 0x320c1f38bdd14e2) (w 0x1a8c2be82db11e2 0x2b5442a889f0fb6 0x8a44be8c81114a 0x20fa1f3c7490e4a)) (q (w 0x179c70c80e901c2 0x1145388a8900f2 0x293c52d8d81098e 0x145429a88df0a52) (w 0x8a44be86a307ce 0x15f416d891b0e92 0x307c60342298e4a 0x8a453e43e79926))) (q (q (w 0x8a64a189d51b82 0x145452d8bf51c5d 0x294438b876d0436 0x1f041148a810e32) (w 0x27c448d8dc10e4a 0x1bf2114c9d51286 0x2bc6b986e7955e 0xe7c3628d0b016a)) (q (w 0xb6c3de8ca9092a 0xc12362c9f10afa 0x380c41f81390062 0x8342e98179016e) (w 0x2f645d782e9062a 0x15f416d83bb0712 0x27c43628a830452 0x2de2be89f111c6)))) (q (q (q (w 0x2bec3fb4139902a 0x38402481391502 0x293c6b0822981d2 0x15f405b891b003e) (w 0x250c2e58cc685d3 0x25f435387b105f6 0x289c0f78a7103ce 0x323c55f854d07b2)) (q (w 0x293c1748e030996 0x2a042be891b003e 0x331a2e5c0b70272 0x3814452885504d6) (w 0x2afc2a683d90b96 0x4e45408c8f144e 0x25f453884cb0d4e 0x7140f381ef1c06))) (q (q (w 0x7c52787b105d2 0x2a02135c91b016e 0x293a09cccc70272 0x246c05b801f0452) (w 0x2f2418a42298afa 0x21d41d9842d156a 0x22dc6518a5b1d3e 0xaac34f85430a9a)) (q (w 0x29f45138abf0cb2 0x1ec41b082db191e 0x9ac5418f0d12fa 0x35847018ce70272) (w 0x7c527857d0452 0x246c74b891b016e 0x152c2144139816e 0x440708d2f09f2))))) (q (q (q (q (w 0xd440244229800e 0x29c433080e901c2 0x7c52787b10272 0x246c2be80b707ba) (w 0xafc5e682c6816f 0x2d9458d84cb0512 0x337c24b866f1736 0x19ec5a441398422)) (q (w 0x14dc32e8ee684d7 0x2b6441f42e98e96 0xf6619b891a86a3 0x19c42fb8c2b0df9) (w 0xf644cd87170972 0x2c2c4fb8e590ada 0x10e430e8a830e76 0x15f66858c24892f))) (q (q (w 0x2d4c1f480c11336 0x12f479588590ef2 0x19c428a8a5b14e2 0x1c5c38c8f1f0cee) (w 0x125c4be8e7b149e 0x1ce439d868d0aea 0xfa654184390c3a 0x2a0c1f4839f184d)) (q (w 0x20fa1f4c4390c3a 0x87413b807105d6 0x4c4040883e85d7 0x2ffc1f84081843a) (w 0x3962132c38b04ca 0x246a040c1330102 0x57c1f8c41b1bd2 0x9941a983bb00de)))) (q (q (q (w 0x2042cb821d0716 0xf661ec899a84cb 0x99c4b4815f0836 0xd4c175835b057a) (w 0x8741c582650f1e 0xfc2132c0810b2e 0x122c72c8891043a 0x12440af426784ca)) (q (w 0x39642b682671116 0x2042cb82650916 0x30a44cd40818716 0xae441f81f303d2) (w 0x165c0a8891b0262 0x546040821d02c6 0x91424180a50115 0xdc246802b04ee))) (q (q (w 0x594098812f107e 0x362a039c21d00e6 0x2d640378071117e 0x53c0398e590266) (w 0xe2c04089c102a2 0x754207878a80e3 0x345c39686e90bfe 0x24422d40738042)) (q (w 0x367c76d4081812e 0x19442f381d10d3e 0x7dc60940918dfe 0x36ec500841b107e) (w 0x4be1708eba812f 0x35544ea80711285 0x1c6395836d070a 0x316a098c2111955))))))) (q (q (q (q (q (q (w 0x14dc38941338e9e 0x5461628922829f 0x7cc5c0415f92fe 0xfb20b1cad910c6) (w 0x14517819f18d6 0x58e5068162800b 0x75607080e908d5 0x18620f4c23b0edd)) (q (w 0x7c453242458be2 0x2c605980b083e3 0x10f2059cd151371 0x2562059c0b30712) (w 0x9964a5891d1e86 0x242c47f8f4311e9 0x17d41058a6284cf 0xb1626584028573))) (q (q (w 0x2b22175c2e70df9 0x170c54043538a7e 0xfc61b48be686b7 0x266c4ea8a7112fa) (w 0x163c55d440394fa 0x19a40928416887b 0x5bc37486bf0696 0x239c49089290c52)) (q (w 0x1c143ed882b156a 0x16e44674417885a 0x32ea246c46f08d6 0xdaa248c5e70c92) (w 0x16046fb436b859a 0x1ca426187a6892f 0x102435489c68b2f 0xf5c3aa8c448b87)))) (q (q (q (w 0x2b1c52743d78e16 0xfc616683f08b97 0x3b8a30ccee51335 0x31042f042b7856e) (w 0x17845968e488c93 0x1c9465285fe8d8b 0x19142f387510d36 0x1db616d8d728e53)) (q (w 0xd1e1a386ed0699 0xd363a98d4f187d 0x16f44258d030f15 0x370c45480250192) (w 0x1d4c61f834d174a 0x160c28b84bd0326 0x494090876e804b 0x2ad458f8416869b))) (q (q (w 0x10b43808937111a 0x16f63988c3a882f 0x1bb610287af08d1 0x4a3c7c5f1125d) (w 0x131c6cc47a78d5a 0x324c6358c4e8f5f 0xdc07c47b1878a 0x10ca07cce53113a)) (q (w 0x121c07c83191c16 0x84435a8e930d6e 0x3e429f88c881f3 0x196465185a1153e) (w 0x25e409c8a6d0d3e 0x2f741d98f0d1eae 0x292c645836105b6 0x3e648b89ed003e))))) (q (q (q (q (w 0x38466b87af10f5 0xebc0f38b151ac2 0x844790803301f2 0x2a0416d8bdd0db6) (w 0x27b400f8a4b1916 0x19d462740f9922e 0x1b6c10880f91446 0x3e654082db17ba)) (q (w 0x106453486b71b21 0xb1c7978e931c16 0x177a20cc9650cea 0x288c32c8ca30b42) (w 0x4e4536869f0832 0x20340518979075e 0xd8407c8299057e 0x384c79083b30db6))) (q (q (w 0x35cc5ee8c8b1636 0x292c4cb803305b6 0x27b400f83331502 0x25941088a7919de) (w 0x22f411440f9922e 0xbec2d080b9153e 0x1a7c1638ca31e5e 0x384c21c8a6d0cfe)) (q (w 0xc6407c864f06c2 0xebc4bc83150766 0x7c52580331916 0x265c16d89651e42) (w 0x27b454089170666 0x244c2638aea8273 0xafc09c866119ae 0x259416d82991636)))) (q (q (q (w 0x7c5258333132e 0x358209cc91713da 0x89e10482270d56 0x265c113813914f1) (w 0x27b400f83331496 0x2dea09cc91712ca 0x4e420ccc6b078a 0x10644b2413992ca)) (q (w 0x19ec0f782c68833 0x1bf474989e88d6b 0x4dc2a084c716b6 0x2c6c01980e119ae) (w 0x26ea3d7c2db1e42 0x101c2a586070eb6 0x2f5421b845b08be 0xc040e2822d1e5e))) (q (q (w 0x29b434f86450f5e 0x25e404d80a30d6a 0x22c1d983af0316 0x24fc1b08a79057e) (w 0x384c58d83151e42 0xb6c11380331916 0xccc5408a4b132e 0x288c20c89ed003e)) (q (w 0x245c4b282990272 0x132c373409b81f2 0x17411781ef1e5e 0x26c07c8b1b0116) (w 0xb6c709801f1496 0x27b419989971502 0x1b9a09cc965122e 0x7bc79784cb05b6)))))) (q (q (q (q (q (w 0x292c199899701f2 0x259448b89ed003e 0x82435583010317 0x265c16d801f1496) (w 0x259448b89ed0666 0x8b62fb86fc844f 0x131c37e85f30cfd 0x8c46b08cd70d56)) (q (w 0xb6c11381390316 0x7c1998a4b132e 0x3e448b896513da 0x14cc226409b8136) (w 0x14743538e2e81f3 0x26e677809a8273 0x26820c5c1a707e5 0xfca113c5950b4a))) (q (q (w 0x2dda03ec18b00fa 0x157c399418b91a6 0x1f7c3ed87a5113e 0x158c2b4829e8463) (w 0xc12118c2310696 0x2b645948f2f0d56 0x50c399429f92ca 0x1f1c452834f04c2)) (q (w 0x214442d88550fb6 0xd3e1b887250c02 0x10664bc8e2112f9 0x117e42e86bd0999) (w 0x2f5a2afc5991731 0x32844b545638326 0xb6c6e545698656 0xe7c77984948cff)))) (q (q (q (w 0x160c068844a8d6b 0x106419e89448f5f 0x19ac5b0441991f2 0x25bc2b488f88f7b) (w 0x9aa20ccc2f0832 0x19d415c45698be6 0xc043c989128573 0x131c26582db18ca)) (q (w 0x1fb670689128f83 0x106447c834112dd 0x189c1418204902b 0x14fc6d242058c46) (w 0x7ec65a82108507 0x2056563881490bb 0x1ec2431c2e515d5 0x25f23d8c2110cea))) (q (q (w 0x1fa44ce4815902a 0xa141f6487b898e 0x25ac1978418850b 0x6941fa4419902a) (w 0x106620c88f8902b 0x220a445ca5f0111 0x54c181489189b2 0x1fe3d6807e9193)) (q (w 0x2bca342c6870d09 0x14fc27a46878c9a 0x3a427b47ad898e 0x16245a548d3883e) (w 0x1d0c03d848091b3 0xb843f348df8a8a 0x238e110890505fe 0x143a3f7c7ef0609))))) (q (q (q (q (w 0x10a2479c4c70a7e 0xec39e84870c2a 0x10a604d89b28077 0x185629c8537122d) (w 0x227214dc7e10535 0xeac5f28f150076 0x10e414d898301ce 0x319c48b403b8b5e)) (q (w 0x245a2d7c2ef1c8a 0x1cf61778cf3191a 0x9ca01dcb730075 0x27841d28c731b42) (w 0x172e2e589a884e7 0x256401f898d063e 0xee01d89e104e6 0xfe2d78e4511f5))) (q (q (w 0x323406f81e10ad1 0xab45c842738676 0x13240a986c6855b 0x68a47cc6f70996) (w 0x1654065419d833a 0x68e13388fa8197 0x99e26084bf0f15 0x12fe4da88d51291)) (q (w 0x94e12b82530d81 0x95e2eb855d0ba9 0x23ec78484c7157d 0xf0a2aec90b121a) (w 0x3d43b745d58d4e 0x10b449085050986 0x220c2b2892091ab 0x104a261c82b0986)))) (q (q (q (w 0x154a1fbc3f711c2 0x2a0438c83e91d56 0x2dc4cd872b0676 0x104e563891b000a) (w 0x2e1c39c840b1819 0x187457d87eb149e 0x179c322833b1502 0x246c002822114e2)) (q (w 0x31a44a1841314fa 0x104e56380b71336 0x104c6c7833b0135 0x2dc4cd891b0442) (w 0xcbc47a4413958e 0x250a2b2cde71246 0x115c49948e19c42 0x102c20780cc9243))) (q (q (w 0xe8c20c40cd8bce 0x136422b8a4e9247 0x1bd470787330e9e 0xb340eb83f1114a) (w 0x266c42a8aa91026 0x179c34d87250c32 0x383a30cc371049e 0x296a37ac7251bde)) (q (w 0x33fc35e880f03fe 0x323c21a8a27094e 0x17fc0ffc0cd149e 0x340444188550082) (w 0x22940e681db156a 0xdb44d386f5113e 0x266c40a8813059a 0x179c34d87250742)))))))) (q (q (q (q (q (q (q (w 0x186420c82bd0c8a 0x383c01381fe8c33 0x179c2ff889f156a 0x1e6c452885519ba) (w 0x115c478869b0c8a 0x73444180cd149e 0x23c44cd8813059a 0x9c66e889f156a)) (q (w 0x1e6c45288550bfe 0x383c322869b0bce 0x1c9439586190b92 0x7fe2d5889c804f) (w 0x1ce396872300e5 0x10622d5c6db0629 0x1726346869f18a6 0x2a2a30cc78708d1))) (q (q (w 0x12f420584e10622 0xe2c20c43118a32 0x1bd65b184188717 0x260a3c3c01f11f5) (w 0x2b1c4bf41098212 0x205634d8132901f 0x1b2c31284cd11a9 0x36b2312c705085a)) (q (w 0x3884720482f905e 0x426084880f060e 0x203e382842d1af5 0x23ea348c69107ed) (w 0x2b842e841098212 0x426084899a91ab 0x1062494c5810e59 0x1a34351802f805e)))) (q (q (q (w 0x13741088510926f 0x4241a0899689bb 0x260c46f899a928b 0x14a44c7853b128a) (w 0x4244cb853d1312 0x53e331814e928b 0x1a2a4b5cb6517b9 0x1a8c36b45ed8bda)) (q (w 0x16a4498468b8e92 0x16946b145a9947a 0xe1c41345a98b52 0x12f43a486a31263) (w 0x258c47b8967123a 0x1a2a4b7c96512b6 0x19943a4806b15b6 0x259464f896e8ccb))) (q (q (w 0x25be461891a8d17 0x25ce4db832b12d1 0x25bc1fa82bd1186 0x16ca4b7c39b1676) (w 0x12322d9c46b08de 0xc12246c0e909e2 0x2b64506848d1da6 0x20340cf819b0e86)) (q (w 0x115a246c39b116a 0x7cc235846f0b72 0xe6c56c8a0d060a 0x16e6278871888d7) (w 0x31e4769446b88d6 0x2b64246846b1e2a 0x25bc1cd8a0d09aa 0xc140f985b288d7))))) (q (q (q (q (w 0x28340d2895502b2 0x176438c448d8736 0x25bc235848d0b6e 0x123671088f688d7) (w 0x7c52145b388c6 0x17d420245b7921a 0x176600f8910880b 0x25be4e880b3174d)) (q (w 0x11162248d7f0889 0x265c224c34111f5 0x151403d49758212 0x1b7c13e86d492f3) (w 0x24045d588fe84fb 0x26261c3815692fb 0x263e17e813505fd 0x246c4cec33b1501))) (q (q (w 0x129c34d8770934b 0x20c5e685688ee3 0x15a626384cb058a 0x2a942078c631e35) (w 0x2cf448849bb9572 0x245432b8f3b0cc6 0x1c0448686ff0e16 0x371c016887c937f)) (q (w 0x19d42d58e8317aa 0x10c416d82110572 0x27060e28d60805b 0x7de0fb866d0841) (w 0x23ec0168ac71125 0x1c04486891b1026 0x18d470d44218dfe 0x371a31ac6f70c6e)))) (q (q (q (w 0x18ac0d586379e12 0x18d469189010e7e 0x246c36d881311f6 0x1bfc380890d01f6) (w 0x144c319873e8357 0x1c0448686f70356 0x246c3a1891b0dfe 0x2d142058ec68357)) (q (w 0x2f5431b866f1222 0x1b8419f88f70422 0x204c47d86ff0dc6 0x10844838701121a) (w 0xf1c48083670db6 0xcfe48d83cf11fe 0x6ac19f8b9f1215 0x23ec380890d05b6))) (q (q (w 0x258219fcc971026 0x30434f84e50d76 0x358448886410556 0x3c24288850b0832) (w 0xb6c1088d731b56 0x242c2988893120e 0x24640978b9f125e 0xf1c4808757067e)) (q (w 0x26fc37f86e5192e 0xb6c380890d1236 0x1084483881311f6 0x7d420c41ab8356) (w 0x6ae0d58914867f 0x10862ca85a51bbd 0x371a285c753187d 0x28ec2d2c2110cea)))))) (q (q (q (q (q (w 0x1dca31ac8f70db6 0x223c31387130856 0x19064288b2b156a 0x116c2308545086d) (w 0x179c3208b47080e 0x214221bc1fb0422 0x1cea230cbd1101e 0x371422946418842)) (q (w 0x23ec1d281d711ea 0x24544858aff0e76 0x151c4868551120e 0x1bd421087190a9a) (w 0x5bc2de46f58842 0x10b46e485ed0a06 0x20ac25e8903118a 0xbd403387cb1536))) (q (q (w 0x363c47b81cf0f86 0x1a343568ddf0ab6 0x15444838515122a 0x10641b08547121a) (w 0xe9447a8dc50746 0x1c642a6890b1026 0x23fc1cf88fb059a 0x1bd44888641071e)) (q (w 0x73e210873682df 0x3b2c48d416f82de 0x179c230442182de 0x2d041b08cae88c3) (w 0x1de427085750e76 0x114c42d88590f8e 0x331c47b81d106f2 0x243425e851908c2)))) (q (q (q (w 0x1964205869f14a2 0x2404155891b1222 0x108447d891502de 0x2544660857088c3) (w 0x184430486ad0602 0x1c642a381cf05b6 0x231432083ab0e2e 0x23ec2308d8f08ce)) (q (w 0x13540b789010842 0x241c2a8871882df 0x120c2ed416f82de 0x168412785731bbe) (w 0x5bc4858a9f0a9a 0x183c2af8dde839f 0x2a7c38a81cf1d5e 0x5be0b7890b0a9a))) (q (q (w 0x10640e7c3a90c81 0x108447d416f82de 0x1f8448b416f82de 0x31bc633442182de) (w 0x1086210816f122e 0x23ea230c7b112d5 0x12dc2ab44218842 0x285454a8f3288cf)) (q (w 0x73c21045578cae 0x1984431812c839f 0x1fdc096455b8f82 0x1adc5ab88bd0506) (w 0x168454f87c10ab6 0x1cfa141c421039e 0x8446e3855b8c56 0xeac17d8cc30bee))))) (q (q (q (q (w 0x23f4141891b0db6 0x245c44989010652 0x1084320839f02de 0x8f4032881085f7) (w 0x97413181830476 0x216c3f887c707ca 0x7147848a35014e 0x240c37e82fb0602)) (q (w 0xeac47a83611166 0xaac3ab839511fe 0x1b6c04682db1126 0x24041d9832911fa) (w 0x246c2108641073e 0x1a7c0b789170cae 0x73c20c89151222 0x1741158436814f))) (q (q (w 0x2e44838319096e 0x6ac0e28f090aae 0x18d217dc65705b6 0x244405382fb1e3a) (w 0x246c36d82831216 0x24540e784190eae 0x245c19488fd1126 0x19041cf890102de)) (q (w 0x2c2427244378842 0x10dc48385311e66 0x12ec17d8d610182 0x10644888657014e) (w 0x6ac48a8757039e 0xa0c485891b0db6 0x224c480832911fa 0x19041cf816f122e)))) (q (q (q (w 0x7ec20b40a78842 0x190c4868c9f19ae 0x186c6ae8559120e 0x2d443e803903e2) (w 0x245445986f70976 0xe5447f88f506c2 0x330c0f7890b05b6 0xca447e82830cc2)) (q (w 0x5bc48b88931202 0x108432083ab073e 0xe45148c088073 0x1b6c1e8808d014e) (w 0x245c19488fd05b6 0xe7c480891b02de 0x1d0c1d984210c82 0x19345ef40399236))) (q (q (w 0x1e645ad89e8814f 0x38448386fd171e 0x145438f86150f82 0x23d40c98915014e) (w 0x1c2c01c8d611e16 0xd8c1a282db0356 0x1f8447d8f0d0832 0x325c1d983dd1126)) (q (w 0x3c242fb812e839f 0x23ec0e781ef03be 0x73e1ee88930fc2 0x244438986491229) (w 0x18dc28885370c86 0x8440168bd5120e 0xe43ac81ab039e 0x1f8447d8f0d0832))))))) (q (q (q (w 0x325c36d83dd1126 0x64c053402d9236 0x3c2c66b88f50422 0x10641b182db0356) (w 0x224c3f088fb1e1a 0x2a3464b83b307ba 0x2f7a053c039005a 0x244447a86570326)) (q (w 0x29c68586610756 0x3c3420c83630356 0xf7444987e111f6 0xb45468c970766) (w 0x3c22016c9150072 0xe5452083cf0162 0x23ec01688ff1e4a 0x1c2c39588930fc2))) (w 0xb6636891b07ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3894539594333688692896864510648345),(1,2150098839976533167854894152990724),(2,869298094457823328),(5,14631403653),(6,309521584181328966144806576173),(7,4612194980717128228937),(9,14631403667),(10,14631403683),(11,959366237305086064),(12,118761215754336),(15,5704785945),(16,14020102025498220863580),(17,59157542131308132142980326755477463046),(18,11419342031400631645184827321888597002312313184262),(19,345768260927993047386086669079245929357371),(20,257522057164194992526507319301),(22,1148557005482303512),(23,616565474636986251819735031852),(25,1148535015250239645),(26,125357748953229),(28,16979329048),(29,1139497023025258560),(30,9740205152083120300036),(31,16644489396),(32,13208400238713586335751),(33,316950433490389787812334772265),(34,7933005281335363051622),(35,37782916756040582982565917),(36,729663412841750553),(37,136903761911911),(40,99135754568056224639819793),(42,9740205143287027277828),(43,11953868503918762827780),(44,8560320680630114459781),(47,462800802524104501441175937416931626360838),(48,8560190076241860485289),(53,114852675792884723244965917),(56,1144020416613294133),(57,34714633593499625999969099989949468020245004435462),(60,7416460412976784285859),(61,972888033383817312),(62,869299193499730016),(63,1328587180855132166),(64,8560194582591139094669),(65,14362935495),(66,7121298999747731169449),(68,309521886523486867637536489532),(69,11678236816),(71,1148524019999703197),(72,316949224232528779857931640873),(75,9371977419874610094237),(77,136351723749416),(79,797225655335092321),(80,120960775757920),(84,2292174755704602402217194485432326),(86,130869245464505973024653331),(88,855787295843983507),(89,851279839670779932),(91,17047134377),(94,117661972979867),(95,8412580083309285474341),(98,12544200349672429264915),(101,1139532214645293120),(102,3991987215448883090003042157713701515154210820),(105,824258248953725061),(111,959355791609077784),(114,108312969625746),(117,98966986522773),(120,124824727087445609443172371),(124,20771662145633012702493361739007238169),(127,100066363891861),(128,117658348609682),(129,117659959222421),(130,117659959279767),(132,16711581748),(134,1049456924771401831),(136,8560149530649933652113),(140,16040444007),(142,1059715363866708164164033257508),(149,136902687924320),(150,959366237305085976),(151,124259243827347),(152,869297544702009446),(153,911161652015353446086694477872),(154,959372284820365376),(156,2535603288354631497357650615836697),(162,2535568626940742411780187117355028),(165,703177749821822151431014260755),(167,113643749955258445749559369),(168,869294795787780124),(169,1031440325292630162),(170,1121522214451314790),(171,1032480683002389265717458739241),(173,940910600596104821567476727872),(174,100063678832664),(175,869294787264938012),(177,7859159751647628066844),(180,16711630906),(182,484597983728557160397603940590513384341585),(183,139104931807256),(185,1139516821147672745),(188,14362566807),(190,68916889258322026468835528),(192,703177749821822150881258446868),(195,631413499856307090424509677671),(197,1148535565274505386),(199,96718788228421267281387537),(200,871548477452536442068228349969),(202,12544348967910376710169),(203,106390084321065884673318929),(206,95668317429856),(207,106113677910112),(209,378334258026217496),(210,106113677893728),(211,106113677795424),(212,725166411895406689),(213,100613435088920),(214,1139527816599535680),(215,1032480683002407281767987511332),(216,10847144907794861588519),(217,124825206662251983023669283),(220,136347495440439),(222,100067035119783),(223,70126147164367078200500387),(224,8006850815420473450659),(227,15237474508084322050083),(228,76171514163677233965932569),(234,959379432719794325),(238,6383334649110935617672),(244,17614096549201299390633528289851998214),(245,1139536611417333862),(248,1031448572972048517),(251,8449626709787826757734),(254,14631403698),(255,9335011880730759684244),(257,108203030288100962167349295),(258,59488916131983744046680402108340305954),(259,9297974253752610160668),(261,92919941062758),(263,96218610196582),(264,100616656707686),(266,100616522457190),(267,100617059360870),(268,2535603291982183773509575847911444),(269,116560380231764),(270,102815948365981),(271,819750800901554279),(275,1139547059998621792),(276,564567156693471053442960220256),(278,1026936175708094567),(280,20771662180297449902364746847497969714),(281,1044928031409627173),(282,6752287546632903573640),(284,139104060285024),(290,1062977070777532518),(291,1117018063188656233),(292,14228562004),(297,107598862521694125310746669),(299,106390194929469434559594528),(303,139649251549209),(306,6678478005603636936732),(307,262468981064669255242208034820),(308,15827869416879370706970),(309,8449626716386238996644),(312,9408708775685657993312),(313,69218862391222767285379125),(314,136352328237224),(318,111225898279994892218925103),(322,869299194304979095),(325,869294245496037524),(331,139650862686333),(333,12885426229),(334,911162558709700142109169147949),(335,9150544430646808215592),(338,742796666782169733297973993489),(340,2596457951153642076651117640908836),(342,911162558709718157058575278097),(344,14056981990751726837801),(345,309521886228262379271869661201),(347,6752296556031584272520),(348,968384432145981542),(349,869298094457880720),(351,97318390276254),(354,117112149655684),(355,70124781871093701105991844),(362,139103590326445),(372,2535603294400404365641304639086652),(373,124258908299411),(374,981896881436541108),(377,2535600816101957646817432355643445),(380,69218973125754596474642534),(392,316950433158339382339982499913),(393,139102919237789),(397,100617461989437),(415,125906229436460),(419,11584834534455803985946),(422,2150123604822501389363800002658310),(423,170159130148033020384540397581077353627677),(424,9371905359531323179140),(425,118211795796064),(426,131403519107230),(429,139654890193025),(430,105565196853312),(437,11363460090922572947476),(444,107598567364772951415431209),(453,106115557187628),(475,14610105065593773359110),(478,136904768659655),(479,57430728741762265953615975),(481,14020102025498287628333),(486,316946806270209086154976133165),(490,7084410014100092207265),(491,113646849008260079369855063),(492,17047126057),(493,1144019321196298385),(496,7464550724837109141155108247576621),(499,7932969247040450404496),(500,9372067496265539092505),(504,34155954888288459867660308),(507,32040223973972566092587012),(508,99139296414992465398530115),(509,32039744327097051387052036),(510,64986884071749871685754983),(511,108312768168068),(512,4237626179888099331469253842434369770838786136),(513,628942455591690751429505859604),(514,124804368728166),(521,9334921799391490941031),(522,105557411667993),(524,1409068),(525,1144013822027341973),(526,70124818742059450730348568),(531,76473118411316372855619747),(532,136347495350312),(535,179226167279687),(536,118210990497894),(537,963870937517965458),(538,13423403111),(542,1032480683002317199327327658004),(543,111528129518700475678326816),(545,1121501872545857561),(546,54504919585414888494128214616442478662),(548,98964167204916),(549,279804977834523939713377796104),(550,20771662145633012813227876524625338397),(551,128106460422247),(552,2535603288355037357259617449910313),(553,279804977465557526442846486548),(554,17047388225),(555,16711852128),(556,65289410742128094764662880),(558,7084364962158684577836),(559,52662072111085607542428952848188516341842358718984022458330382342),(560,8449514115399230496870),(561,100059920539672),(562,58035117770003944061804588),(563,74961407666921881293955168),(564,1837526928123854914),(565,9298280530965817630893),(567,120407396073604),(568,761188060813131800),(569,114359947493469),(570,846776247359135892),(571,3894608919883616110626099146743833),(572,1148524020469555381),(573,7221280614359363798183568682098724),(574,128452353245149422426816524),(575,2251609940124371713167009396408324),(576,140200686117008),(578,68916741670850387210559620),(580,1139516820744904867),(582,140204442976280),(583,11275280449),(584,13134545706773861965860),(585,97318323159199),(586,1139516820879220900),(587,21270183513564692870294125636747558932),(588,114912656949392),(589,900808995714924616),(590,32644797613785568709779494),(596,12952928310),(599,12396644407632368042000),(600,2109620692288900978903601092263956),(601,114912724066400),(602,114912723607648),(603,114912455172192),(604,139100369035427),(607,6715173318874374668316),(609,8376927351290867061626189736648754),(614,2150175607069896720337866078683142),(617,136904567333065),(621,174245343525658697456788760473825303666694),(622,1031434278112927846),(626,102762421305909871135760404),(627,7221379655909810011544118534676500),(629,1139532216323973298),(630,8560320693827207323829),(631,1017932827092992149),(639,1032474637598514425730978979908),(645,114852564986304096446677051),(659,812122821726034709945124069384),(671,119311441764448),(674,119311441666144),(675,136903762042976),(677,119311307448416),(678,136903762026592),(680,136903761928288),(681,977398781112287329),(682,309519165702428374188352053273),(685,140203370766438),(686,534850549498007648352139116568),(688,13171551798107648524348),(689,871543943390394555002683662365),(690,106113342054428),(692,567040921078020953258503209062),(693,124826092304153396034289690),(696,64684283672957540946321511),(697,130307430506668),(700,871548476862213607912668135453),(702,9371792765690132635673),(710,8458074326306743374269866041704468),(713,121510733455456),(714,139103053766752),(715,2393566996984906459601096933785622),(717,17114800357),(719,121510330736736),(720,139103053717600),(721,121510330343520),(722,7416415369282788139110),(723,121509793472608),(724,995415372738592796),(725,1148518522240155792),(726,1148524020402397338),(727,16644489269),(728,1139527816330936360),(729,1148554806391480344),(730,8154442781860312612961),(731,117661971955777),(732,136904030462101),(733,31240103475240015037107315189198839861),(737,2109620692289638938751737705054253),(738,1576312102422495262),(739,1648378493627318318),(740,1139513517646127205),(741,116561185243190),(742,316950433453518819314602049624),(743,812122821726039217393512292360),(745,106115422937238),(746,14020102025497817866285),(748,125351037149249),(749,120960776274016),(750,120960775880800),(751,120960239009888),(752,111225344823623436009480237),(753,990910679237263456),(758,15495773987504701005869),(760,15369789542),(762,15235047526),(763,125359560605799),(769,136903627808937),(770,13134568224770857787428),(774,9187541524126652276905),(777,869299193835266217),(779,9187541524128263217353),(780,1211526579919355970),(782,139654687424552),(783,3166831053069703132748883200831401373210902534),(784,16040468583),(786,17979715908613497882265089762195227900258822247122436970643462),(789,131407277744230),(790,869299194304995424),(791,131407277514854),(792,131407277252710),(793,131406874861670),(796,70126036357782601903415398),(797,9187550523628453175398),(798,1044959371652808806),(799,9187550514281664790630),(809,1783483732595408962),(810,1765436344710070278),(816,1031424932129874068),(818,2535600816102178967186979303006237),(820,1841997538375368710),(821,136904835899494),(822,128108474212454),(823,128108473950310),(824,136904835670118),(825,136904835407974),(826,128106594902118),(830,1148524020133912743),(831,5132066192779329722140118339616924),(832,869295345544568980),(833,115154538146259425812856854),(834,15237542090670196015154),(835,4103511361208363794494112530965218041241255942),(837,623996741096610919610688315432),(839,99438502518291394397257750),(840,2535581007852255637619071586443268),(841,255046176864330879080394727460),(844,15053106174029839482925),(846,7971868421699069449160649796501540),(853,9150544426797242687608),(855,792358698333044854105695453213),(857,138554371768539),(858,9335101965917245333685),(864,13134626775416653520932),(865,140203772993638),(866,279805582445030211018172047405),(867,8707894651365021622436),(868,17047609518),(869,108203214796076295335501894),(870,76774648705280599617978514),(873,102816485318825),(883,1026936175708119143),(886,2150158270166174219503245789028386),(888,824258249222332564),(902,13134626781464303018020),(909,1022575348745992497062811754541),(911,116556353511513),(916,309519165776233362133256470587),(920,1769972933713297474),(926,16644374581),(931,140200484626535),(943,207996898847158477818741964804),(944,27404360062709431466254141568975897514718521327620),(945,14499438098204019703812),(946,14647012050793696116740),(947,2292174757820739162940200003551238),(948,1806001730732261442),(949,129659803073003585993244677),(950,824258248953741414),(951,262470491963644309505084358662),(952,309519165702428382435561971741),(954,5152227253126339703806278603350041),(955,38690238323562511285649468),(956,3514709),(957,257522661737771761182796259363),(958,3547417),(959,207996898847158481117142654980),(960,3252489),(962,262473817026188621641226010630),(963,98961751285812),(964,4103511359879034376755541690397597659153285136),(965,262470491963644302907209203716),(966,2292152471272627305893066048929821),(967,1031439775671165030),(968,126035018195834416413818922),(969,117660026478755),(970,279805582444985181619504750612),(972,139103053717528),(973,114852675792889672457035836),(975,3350811),(976,9408960980014106386555),(977,3547421),(978,15532708014095745040434),(979,1139541013222342803),(980,3186983),(982,990910129816895584),(983,279804977834492407915963686920),(986,3449129),(987,1121521664963969127),(988,3547433),(989,3219755),(990,1121526064956866662),(991,3350827),(992,959382731389051049),(994,2596457951153199170125421045161996),(995,3547437),(996,3350833),(998,12483649703),(999,2596457948433226900589728927948841),(1001,3547445),(1002,3383607),(1004,3449143),(1005,3383611),(1006,3416379),(1008,12885893173),(1010,3350847),(1011,815242252061605928),(1012,118210252169363),(1013,136903627710633),(1014,64382310481485262740594837),(1015,7859159751645949427752),(1016,3547457),(1017,3187015),(1019,963870937719316643),(1020,3252549),(1022,3187055),(1023,3252551),(1027,3449161),(1028,3481929),(1029,3514697),(1030,12819243169),(1031,124830999183119046832480329),(1033,974901),(1034,911161652015335430038917554224),(1035,3481959),(1036,3006801),(1037,2109620692289602067779389063725076),(1040,933445479859504793384852684860),(1041,3449173),(1043,2596457946921479298736985873817625),(1045,3383639),(1047,174244180268610794795637031592637224976406),(1048,11544125607),(1049,3514711),(1051,3481969),(1052,756693807639068712),(1053,2596457951153457550663585053777945),(1055,139648849559684),(1060,2629850656531790198845037517346249777390021280455807074310),(1061,3514721),(1062,1026909785281298532),(1063,855787295844180131),(1065,1032480683002407281767987249188),(1066,3449189),(1067,3121509),(1070,886420382720331309042683936869),(1072,3449191),(1075,954852191243370580),(1076,2495003807733439070947687925432388),(1077,864780198695960640),(1078,819744202422255670),(1085,534855084593257325020419735700),(1086,89070240825368),(1089,15237560108916392214578),(1090,1134996176338190460),(1091,871548477895258297637496496160),(1092,12617996332616766644249),(1093,174245343505418382651024761295963741978660),(1096,1022575349041095358548436992021),(1097,12886278265),(1101,119860996178004),(1102,990909029164671124),(1104,14056995511447354933336),(1105,869297544702009501),(1110,9335115476717469499432),(1114,106114751766686),(1115,911158025053409143213663985712),(1116,995412627851837494),(1118,1067470223769706644),(1119,120409074065540),(1121,1148524019999678624),(1122,16711983206),(1123,2596457951153642076648368861839408),(1124,69218788545712873377267858),(1126,139102516641816),(1127,990911779286196428),(1129,7969952822025367494789),(1130,2596457951153051749319410841157692),(1131,846814764460440773112898445382),(1132,871548477895258297637697462297),(1133,117661166936153),(1134,1427417852666956546035325347934166358295781396),(1135,1148536115969925216),(1136,136900540334108),(1137,76471679380613994277666860),(1139,8376927351593282970459234346778646),(1141,6198835672179251011609),(1143,2190750330402161762012256058769428),(1145,118211795402848),(1148,1062975420436734133),(1154,1139516820744863892),(1156,118211795820646),(1159,13872496541113814622281),(1161,959366238378934421),(1167,104465887043750),(1168,1121482075565359132),(1169,139101174472748),(1172,114852675792889672121458773),(1173,11274821687),(1175,124258908299445),(1176,2596457946921479298736984867184665),(1179,5050887028300670824867337069273197),(1181,963856090151051292),(1186,98962019614745),(1194,106115020071059),(1195,119860459012136),(1198,16711753830),(1206,316950432973696283623354155034),(1207,6678387953402701627420),(1208,13134590743870720811049),(1209,139650191917081),(1210,12080128052),(1211,2150123604822501335320604474130436),(1212,968384433756446816),(1213,9297974255401676275756),(1214,815241696802979864),(1219,911162558709718157057434427433),(1220,1032480683002389265716452073501),(1221,869297544232280160),(1223,7859177769894965297216),(1224,9408960980014106779817),(1230,139654620160025),(1232,136354073247864),(1234,17047683125),(1235,14020102025498287628341),(1238,106115154419869),(1245,1032480683002375749972653678669),(1246,7708197101385844333972135791304749),(1248,100617461858341),(1249,2596457949944125916191783693893692),(1254,982944339723124794798035222532),(1255,102263239450682),(1256,12483231802),(1260,99136086609449551411879961),(1263,119860459208768),(1266,21270183525947115909769891730250399814),(1274,12214345753),(1275,16980222140),(1278,106114550341728),(1279,140200283398310),(1280,103366241001619),(1281,1603406818917769252),(1283,92363339210797),(1284,103366240018453),(1286,103366241132707),(1288,136903627710566),(1291,116556353404983),(1304,14227767361),(1305,1148524020469522605),(1306,881476783329044065650706522148),(1309,140200551833703),(1320,16711868512),(1326,116560447348820),(1327,316949828990609012000148881444),(1329,8560307181928007909478),(1331,113945981374128907642273872),(1337,815243902067245096),(1338,42373057343647619604741866519881072780),(1339,1062975417483559014),(1346,12886393012),(1347,136351521972279),(1350,117655865139289),(1351,871548477452536439868466921501),(1352,103366957998189880329822233),(1353,2089063),(1354,3088741),(1357,3449141),(1358,139104060186805),(1359,139104060350560),(1361,864796144299327633),(1362,3416405),(1363,120410953269398),(1364,3481957),(1365,11400574281844173340708),(1368,1026915284316102803),(1369,17114341479),(1370,3383655),(1371,16040583271),(1372,3416445),(1373,1032480683002335215376782557204),(1374,871548477895258300936769216537),(1376,14020102025496744124445),(1377,12580949703387970306068),(1379,17114341559),(1383,124259512524978),(1384,1071982616738316390),(1386,3449209),(1388,117110606307475),(1390,972895731307823254),(1393,2596457951153051749319410840993824),(1394,1031442525658071142),(1395,2089023),(1396,139102516519069),(1398,1139528366422450359),(1399,138554371711148),(1402,871547570758171728897123156000),(1404,1139530017032069301),(1405,16711868629),(1406,136904567357609),(1407,139102986444981),(1408,309521885859327508242703425577),(1409,2535558722512516134796365530431500),(1410,14020088508101597437981),(1411,8560320674582800539781),(1413,139103590383789),(1414,7121258459103539544200),(1415,16040419431),(1417,959366236768223379),(1419,114852565098906732856778781),(1420,114852675792881974466060317),(1421,100617260679327),(1422,139103590424749),(1424,17114341563),(1426,1135009364772757533),(1427,1031441426146426982),(1428,103366241099939),(1429,3416421),(1431,316946805938140662435689111593),(1432,106115488948257),(1433,59153242270379607570387240501977481252),(1434,8560158545546373832840),(1435,100616656674966),(1436,12885893161),(1437,869298094457856160),(1439,1032479775680835256241600561188),(1441,107599010140682713744089156),(1442,114852565098913881561800764),(1444,8560320698775009566884),(1446,14020102025497213894715),(1447,100617461989397),(1448,15348267596607023546456),(1453,139102919499930),(1454,9150616477794412150904),(1455,75263491408242665812418706),(1460,1135012670756855861),(1461,1135012663307706392),(1462,7084373982552615551020),(1464,77078208348276113032978601),(1466,114852675792878126175363117),(1468,136351656091689),(1470,69218973125754596474650726),(1471,1139527816331051062),(1472,959370086870974597),(1473,2292179710790080396511206837559321),(1474,16711753897),(1476,968389382095683686),(1477,864793395318464573),(1478,3121493),(1481,111225344855152483302383633),(1482,107599010140683813456879657),(1483,1062975417483550822),(1486,8560320698775009304709),(1487,124259244089522),(1488,115460667629670),(1489,9335169524312118607992),(1490,316950433490362758519331454996),(1491,103366643851412),(1493,106115422920868),(1494,995382389537726610),(1496,7708197101385844351988185782779940),(1497,1144052856702607413),(1498,1121526064956604518),(1499,136347495358505),(1500,316950432235930115561029345305),(1502,102762421292397422382063641),(1503,911162559152462532824600518697),(1504,139104060088493),(1505,12544240881519320178708),(1506,136904567349449),(1507,107598567378292548068286500),(1509,102762421346442267177754644),(1511,107598567396306945705582628),(1512,13134568225872584286281),(1513,139646634762305),(1514,118209782268051),(1516,1031427680909017257),(1517,2596448046424217520074248543731748),(1518,855784546461098086),(1521,136903493492838),(1524,139650863104025),(1525,1031430429688086701),(1526,871548477452536442067221741593),(1527,14056905430107817787460),(1528,17114341520),(1529,13208332683068834390054),(1530,9372067513856114532461),(1531,14020102025498287939675),(1532,2596457948433374528592112544874544),(1534,15532644956004581916740),(1536,14056833363716612964372),(1537,2535603290470436162648534027829268),(1539,7932969247040450445456),(1540,125908175700070),(1543,38690238323562511285583892),(1544,309517654655852345188011106340),(1546,17046642741),(1547,14020102025498287677499),(1548,534854479687616651637969551493),(1549,14020102025497213886517),(1550,1022571721747150195846537592854),(1553,13872514559910437724247),(1554,139650190876697),(1560,139654688481320),(1561,465521675725584822268471689356),(1562,14020102025497549430813),(1564,109961968525449),(1566,1062975419631042662),(1567,114852675792875926682304571),(1569,864791192133959733),(1570,113643749955255696165109847),(1573,103367511445551387431854150),(1574,11363757331797655191572),(1576,812122821726079750340384202820),(1578,17114292407),(1579,864762055344726080),(1582,13909421561056030588988),(1583,125352715067437),(1584,267426182052135883570458206230),(1586,950359038520238226),(1588,1139516820879122589),(1589,106114751733918),(1591,12953509912),(1592,100066833408053),(1594,117659958976631),(1597,1030004802481065117254309642265),(1598,14020102025499026227260),(1599,140203706032315),(1600,14020102025498623172653),(1601,13872528070709923864664),(1602,105561236963381),(1604,139102986395829),(1607,136903493492905),(1608,12482723893),(1611,1556504),(1612,2596457951152867254853227287904276),(1613,139646634795129),(1614,968378385771675807),(1615,117655865073749),(1617,18777536198219978401174215792364224537),(1621,106115422937254),(1624,69218936178212807294337126),(1625,100063074656281),(1627,131403183644834),(1628,8375637053915356348518),(1630,729663412841668649),(1631,103366375415972),(1633,116559172567189),(1634,70126036357782601903390822),(1635,16711491686),(1636,12544222866021097381913),(1637,140200685985894),(1638,2292179711696774761222180664901661),(1639,139103053717532),(1640,119860459126838),(1641,1121524407165812776),(1642,1121524407165583400),(1643,963870937517965461),(1644,107598382910851810972770345),(1645,12581165904211053658148),(1646,1603340847951945795),(1647,8449568167940607778918),(1648,136904768676053),(1650,9187455935386055524416),(1651,959382731254734996),(1653,9150580424255361155100),(1654,13134590746069945851940),(1656,136352394838070),(1657,136351522816025),(1658,14056968488198980911154),(1659,1135009372893569078),(1660,117655730970648),(1661,1031427680908943508),(1662,12953510000),(1663,2596457951153642117196160751501372),(1664,1860053724232704050),(1666,963875881360351296),(1667,532372554574119449421138993312),(1669,103366375415956),(1670,1139514621720789020),(1671,1139514621720494104),(1672,815240603533221912),(1673,2596457951153642117196160751337520),(1675,13134568226422339739683),(1676,864785694038827049),(1677,98967321780248),(1679,119988322832710093093519364),(1680,1148524020133937302),(1681,1148524020133961894),(1682,1765472083938951214),(1683,138546787590185),(1684,7261909810680061145035885890830374),(1685,1148524020469522592),(1686,117660026429542),(1688,7010609527556194762855),(1690,99517815881782),(1693,74960337607111629836582952),(1694,954873080286224409),(1695,139103523274924),(1696,846776247090577432),(1698,1031434827398979717),(1699,100063678636056),(1700,13134563722822712401961),(1702,8121090089),(1705,124259512262803),(1707,1049464070926041191),(1708,309519165554800378403080085529),(1709,1116992225403764856),(1710,1031432078150107238),(1711,869295345544437908),(1712,100617461989524),(1714,1031433178601300070),(1716,532377692804023237521668571282),(1719,13171551798108588179516),(1720,125906632220845),(1723,107599010100150317097525289),(1724,2596457951153310035264936822022185),(1726,103366240927891),(1729,534854480019712088161209622676),(1731,911162558709727164258098479149),(1732,990912328639078547),(1734,869298093518225553),(1735,16711983273),(1736,139104060399829),(1737,9335083931726721204393),(1739,1139538264443166822),(1740,115461003173990),(1745,125358956970084),(1748,139103523274797),(1749,1139510223473844393),(1750,871548477452536443167740338208),(1751,2596457951152682773895092763861012),(1752,869295345544568996),(1753,1139536063003795501),(1754,14020102025498287956060),(1756,777463219196379063835288641562),(1757,125906699329699),(1758,7969952822025367298181),(1762,116551789551637),(1766,13134617770966043172905),(1767,107598567396306946577735716),(1768,105557411668009),(1769,12885336105),(1770,92363339243560),(1771,12886278197),(1774,963870387895713817),(1775,14631403544),(1776,13134590746619634556964),(1777,13134644792563942072356),(1782,954863188640956441),(1789,98960408911896),(1790,846776247090577541),(1791,8412530538214551486492),(1795,1032480683002407275170045272084),(1796,13614273655877617418332),(1798,104465886945443),(1799,316950433490434824910536146980),(1800,7896030721797245943845),(1802,2596457946921811353640012016230425),(1804,294039359974751091526189386406822727663676),(1808,17114800297),(1809,93091900251237576618647572),(1810,20771662155537440301522509057554415676),(1811,309519165960682791220285775897),(1815,2535603290470288584192343247396889),(1818,20771662145633012960815346511126167597),(1819,102762421346442267177754649),(1821,1026920782679572580),(1822,819747494782476313),(1823,100066832850969),(1824,100067639099417),(1826,136351657132057),(1828,13134590743870720876589),(1830,8560190063046580011140),(1832,819747499278778393),(1834,1022572628662875835702933266454),(1839,114852565058374337016070204),(1840,8449581680390569533588),(1844,125357748199465),(1845,93091900251240875354857492),(1846,102763306790159455309299732),(1847,7221379654700699738004498948890644),(1848,881516071130456509336536031252),(1849,113643749955258445078503512),(1853,16711852233),(1854,1135043460841013357),(1855,7221003337553885376090680167538786),(1858,7516626985),(1862,1032487029973717286405496569941),(1863,107599010140682712871411717),(1868,7896062250843532353714),(1872,869287090616336409),(1873,1139547059462307960),(1876,267426182052122370021991555097),(1877,139654957015228),(1881,7896053240895095750813),(1886,139102919295133),(1889,118761685704851),(1890,9150400301162933714972),(1893,140204444221493),(1894,9150400305012298367096),(1896,963870387090677800),(1901,113643749955258444944179241),(1902,472949921383446610264605212812),(1903,7084364968756828586048),(1909,13134644787066249257001),(1910,68916741670855888258506900),(1911,1031423831544315944),(1913,1139538814198841509),(1914,5131996863603473467861876595720338),(1916,6715430087282637553718),(1917,76170185763941489494728765),(1920,139649251549239),(1921,1121501872545775641),(1922,139103053258776),(1923,9335119974268373672000),(1924,815244452360765464),(1926,1139511323186798761),(1927,846776247090577452),(1929,130307430383661),(1931,846777347407716521),(1932,316946805938140662435688980505),(1934,16643530793),(1935,16711868617),(1937,138555109113921),(1939,968374536876777616),(1940,851279839268012056),(1941,13134568225872583958569),(1944,13208620914545437368393),(1945,113643749955258445145481289),(1946,9150400307211321622648),(1947,911162558709727164258098618413),(1950,8560113505701406736547),(1951,15237762762653488046153),(1952,846786653429897554816791683091),(1953,117110539198621),(1959,819740896840089625),(1964,7896030720147106062485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e2538a67029d 0x261a016c02d1235 0xa9c6c341cf8d3e 0xbee58e84188507) (w 0x246c6638a3b192d 0x10621b1c02d122e 0x25c447d83958752 0x105e43b8b2b0662)) (q (w 0x61a210c3a91bf5 0x23ec28083ab01de 0x2e4c252882b099a 0x214435f86bd0662) (w 0x25c4141869f039e 0x1d6c20b84210832 0xe4459890308aa 0x33e41b188f70ca2))) (q (q (w 0x105e486890b097a 0x106447a8dc507e1 0xe8c1d288ff11f6 0x105c4808aed073e) (w 0xbfc7ac85708747 0x23ec20bc2db05fa 0xe8c63789010662 0x17e46ab85490a9e)) (q (w 0x1c5c48a836311ee 0xb448b87190a2a 0xfb404f83ee8747 0x1bf448080fd061e) (w 0x15b41538ccd0a26 0x1064346860911ea 0x242c2a98f051bbe 0x1cec58589f70e72)))) (q (q (q (w 0xd8c47b8039119a 0x1c5c33b89070e32 0x1cda04fc02d122e 0x244c6b086110f32) (w 0x2bec6fd82db0382 0x1c5c1b188f70e32 0x23ea0e0c02d122e 0xd84198878d1a1e)) (q (w 0x241c57382af0072 0x23dc328804b013e 0x19dc0e0890b06c6 0xb448b87190e2e) (w 0x244463789011236 0x170a025c9150746 0xcc447b409f8942 0x1a345e041c186c6))) (q (q (w 0x1d6c5978ccd0832 0x1fc4357430f855e 0x1a3445b83a39102 0x13ac47f873706ca) (w 0xe4187890b15f2 0xd8c47b82af1236 0x244438c864305b6 0x1c5c33889070cd6)) (q (w 0x245c02581c111f6 0x2cbc23242af805a 0xcc1d5890b05fe 0x244448382af11ea) (w 0xb6c38b866b0ce2 0xe43ad81c111f6 0x245c025836311ee 0x2454480891b005a))))) (q (q (q (q (w 0x27dc2da404b98de 0x1cfc1ed41c195fe 0x5dc2fb862b0352 0x21f41f683f51aa6) (w 0x1ce401c81f304da 0x12e438b804b0626 0x6a6559891a82ef 0x29d2136cf0515fd)) (q (w 0x12e40bb88c30126 0x9b40e08d3f0e86 0x246c23c803917e2 0x2acc3354177873e) (w 0x5de38b891b02ee 0x7dc4838663014d 0x1aec17082df10fa 0x2acc39f8c090be2))) (q (q (w 0x12c47e87030d1a 0xe439c89150eaa 0xe7c4fb8ddf0ada 0x5dc48b891b15fe) (w 0xe7c4fb8dde814f 0x15bc2d6891a84db 0x39fc2038080855f 0x18ac319824d0bfe)) (q (w 0x20637e8ba10bca 0x9340f9806d04dd 0x20417082df10fa 0x2a945958023120e) (w 0x195c1608713111e 0x24542b984810eaa 0x246c3a1873f1996 0x24440d487030e3e)))) (q (q (q (w 0x5dc053868d122e 0xe445989030e72 0x15b402588fd073e 0x167447a85991216) (w 0x8e1368aff055e 0x2f0439d85951e0d 0x124c03e406d8752 0x23ea040c0870796)) (q (w 0x1c45d94087928a 0x228c47a40718e56 0x2dac47e88ff0e7a 0x1cac191853b0e16) (w 0x23f2053c38506da 0x29c48c81a98096 0x772053c3230a76 0x8241f383c500ba))) (q (q (w 0xf9a136c2e51c1a 0x16c02e887d05ce 0x36f41ff84f680b7 0xecc2dd42af85ce) (w 0xf9c0d0806f1a0e 0xe8413680df055e 0x35bc36040df898e 0x3982157c6a703ae)) (q (w 0x1064157891104e6 0x1cf402284c701be 0x1c9419a89010e16 0xc8c47e802d1232) (w 0x107437c8c0681bf 0x16c0e28b3504d6 0x19ec06080eb06d6 0x131c48382ef1cc2)))))) (q (q (q (q (q (w 0x23415a40eb91ea 0x20045fc8f270f92 0x1a6c35f816d15ba 0x189c48a842b085e) (w 0xadc11781fb10ba 0x16c15e80450bce 0x241c480841904da 0x714707891480b7)) (q (w 0x3ac48882af00b6 0x229455a87d310aa 0x162461a889f1156 0x204c39280df11ea) (w 0x1c4419c85210a2a 0x14b448580a70e1e 0x2404385873d008a 0x246429b8907066a))) (q (q (w 0xc8c47e8a8d005a 0x1d1c48d40df8a76 0xdc27d8bad06be 0x107c07d80fd05c6) (w 0x205c724805a81d7 0x1a6c72f88a71552 0x351448880eb122a 0x38342c48c6b10fa)) (q (w 0xeec47a80fd01f6 0x37c47f88a30ba6 0x1cf4022802d1232 0x24044858a8d11fa) (w 0x1454409870b120e 0x148429d85370a5a 0x1c4419c83350646 0x1062016c0a70e1e)))) (q (q (q (w 0x76c001404584de 0x1a941334003839a 0xb3458b88830d2a 0x7340ed88130e4a) (w 0x16e41188a5103e 0x16e02d85fb162d 0x29f2053cb0b0831 0x20d428140df9c42)) (q (w 0x48c06184c5015a 0x16c1b540eb85b2 0x20a441187d3114a 0x16e392858f09d2) (w 0x48e270880f103d 0x245406f834114f1 0x7c48a426793d6 0x26c467e826684d7))) (q (q (w 0x99c197891484cf 0x27f2133c0df14f2 0xb5420c426d842e 0x2cac746840084df) (w 0x174c1c4828484e7 0x2452157c3bb1956 0x7d45a742b58656 0xd1439283af1b5e)) (q (w 0x292413589ea83eb 0x2b1c15a89b084d7 0x29f4135826712c6 0xad61cd841884d7) (w 0x106215bc3a70831 0xe8420c42d5872e 0xb06160841885cb 0x10620f3c1e70831))))) (q (q (q (q (w 0x78c20c41f383e6 0xc3e1c8841883c7 0xec2189c3990831 0x93c1d74363849e) (w 0x9de13b841886cb 0x92a1c8c6b10831 0x93c0fc424b849e 0xaf615e841883f3)) (q (w 0x1ae21cbc3ad0831 0x93c03a4399849e 0x1be037841880eb 0x32da1cdcb0d0831) (w 0x22d420c43a1849e 0xea61278d18874f 0x10621d6cbeb0831 0x230c20c43af8da6))) (q (q (w 0xeee59d84188763 0x10621e2c24f1061 0x93c16343db96e2 0xf9e6d58418858f) (w 0x1062200cdb10831 0xa2c20c441f909e 0x87610e84188517 0x2da2210cae90831)) (q (w 0x77420c4437849e 0x1196786841883bb 0x106225ccd710831 0x3cd420c41eb83d6) (w 0x13ae78b841889c3 0x2fa27dc6f10831 0x93c0ad40bf849e 0x11d623a841882b7)))) (q (q (q (w 0x2ac211ac2350831 0x183420c4501849e 0x14861278aee8a23 0x10622a4ca0d0831) (w 0x93c33f45578c26 0xafe15f84188ab3 0x124a2afc6810831 0x26b420c4493849e)) (q (w 0x58e0b184188b33 0x10622cec98b0831 0x93c20145ad9322 0x16ee51984188807) (w 0x15ca138c2710831 0x11ac20c4573849e 0x1b6036841888d7 0x35a2040c24f0101))) (q (q (w 0x40c07f85090a0e 0x16d42cd85728207 0x93e39d89f70e72 0x7c4f58ac71965) (w 0x29f448a826712c6 0x121c24584f28833 0x13ce0f180e48917 0x2402283cf0311f9)) (q (w 0x117449345098886 0x115c22a459b9582 0xb840f9883e8b7b 0x170e2a482ff060a) (w 0xeec2b8826d19ad 0x246c2e18c2505b6 0x25a452882b50a92 0x9b62de80b713e2))))))) (q (q (q (q (q (q (w 0x81a2e1c40b1035 0xec22e9c9190392 0x9c613682b504e2 0x7c4f18e2f124d) (w 0x17662ec89e68bf7 0x1ba4601869b04d5 0xdfc25e85c30b1e 0x2404486890711ea)) (q (w 0xa3414380448b87 0xa241478044850f 0x331a143c2870e82 0x93402282c90c42) (w 0x15243a1873f1546 0xc414382dd197e 0x92422e82e101da 0xbf4182845704e2))) (q (q (w 0x7c036424d84da 0x115c124827102de 0x249c3bc819482df 0x1a6c5e78a0110b2) (w 0x278c4ed89ef10d6 0x170a143c01f13d6 0xb8450082ff0182 0x5bc143887d1232)) (q (w 0x71419f81f30bb2 0x151c2a88643049a 0x1c5c2a482490a2a 0x5be13884570e32) (w 0xc42126c1f30589 0x231413585d90ea2 0xa1e124801f1232 0x12f42f3840b0245)))) (q (q (q (w 0xc940fa88fc8247 0x363c13588f70ea2 0x241c14381231222 0x151c2a88643121a) (w 0x163c38c87170a2a 0x7c1b0891911ea 0xadc1ca82710492 0x1c2c0b7830f13a2)) (q (w 0x14c4a6412384da 0x2ed46c788090a4e 0x279c41286d1067e 0x1a3434d81951b5e) (w 0x15442fd89e313b6 0x27ac1b085150a8e 0x27441ca89ef0e4a 0x249c068870b061e))) (q (q (w 0x2404124816f056e 0x115c38c82710246 0x5be19389188247 0x21f20fac9f50b65) (w 0x2e7c696426d8092 0x3a4070840504da 0x1c5a138c2db1ac2 0x78c162892f0ab6)) (q (w 0x9c60fa827103e6 0x141a143cf4f11e9 0x9c2144c3dd1256 0x2c13642719526) (w 0x934181428d8026 0xcfc363424d88ea 0x3a40f98c18851f 0x141e19e891a8593))))) (q (q (q (q (w 0x97a2adc0b71e01 0x141c4b4425f816e 0xbf2138c271016e 0xb7c4f88507856a) (w 0x9c44f845b384e2 0xad456c86cc8b87 0xd422d9c5b30b86 0x7cc0f185c3056a)) (q (w 0xf6c47541e38b66 0xb6c69a812d10d6 0x3a40f1827105be 0x155400b435181c2) (w 0x4b424d884d06e6 0x58c1d689d112f6 0x1c2c23c85070a92 0x38407481e30246))) (q (q (w 0x9c44c7854f01ce 0x5e39d83510e32 0x58e44e824d09f1 0x78e68582710a11) (w 0x58c56c84f30609 0xcac2d84017802e 0x78c235802316fe 0x16e400b8f0f1a16)) (q (w 0x2b3c1474017802e 0x389c4f3868d0be6 0x27bc1b081230aaa 0x249c48089eb072a) (w 0x38443582f7056e 0x9c400b82b501d2 0x58c73d89da82c7 0x58e00b82b504e2)))) (q (q (q (w 0xad40b18d610a11 0x2f8a0b1c271002e 0x21540b181c51bc6 0x134c4f3879b114a) (w 0xc3c4e8872506c2 0xe544f7874f0e16 0x9c400b82b513d6 0x2ae461a41638246)) (q (w 0x58c4ed8bed108a 0x249c3a7818d0b12 0x27444f789eb1202 0xc3c1ca82b5056e) (w 0x48c3858271002e 0x249c3a78000802f 0xd841ca82b713de 0x58e68585088003))) (q (q (w 0x27ac48089e10002 0x3320f1c0170246 0x12342ad40cd8822 0x9360f1801f064a) (w 0x7c47e84fb11ed 0x2432138c24d03c6 0x33b468b8a11004a 0x9ac32d869b1bc6)) (q (w 0x229426d8855120e 0x1d4c285872511ea 0xd8415b8f29038a 0x12c6858d611232) (w 0x48c459890311fa 0x934138801f002e 0x9600b824903c6 0x1152126c0170491)))))) (q (q (q (q (q (w 0x5c126801f091a 0x7c231424d83c6 0x9340f180170492 0x176452341e39ac2) (w 0x93419f81e2849b 0x34d2012c025002e 0x11d41458839197a 0xc140f982ff05c2)) (q (w 0x11da012c025056a 0x7c47e41e3803e 0x3b2138c99f1352 0x27440f983cf0162) (w 0x2db400081e3197e 0x1c2c48089e113de 0x2c601280170246 0x5c124801f11e9))) (q (q (w 0xa3e2b8828883c7 0x19c41478e2108a9 0x158c66189071e3e 0x1c5c28a843d108a) (w 0x16040f1837f0e32 0x7c012845d0182 0x48c3ad80170492 0x246402581f483c7)) (q (w 0x5c124801f08aa 0x92400f891503c6 0x14c3d741e3802e 0x253438b867113b6) (w 0x1cfc14a8119198e 0x279c49389f10e86 0x4012845d014e 0x27ac48080170492)))) (q (q (q (w 0x1422000c1e30246 0x27bc3a789f10162 0x48c0f189eb0002 0x29e19584a88003) (w 0x48c00080530896 0x9406080170492 0x247478c89628163 0x5c12480b114e6)) (q (w 0x18bc55340b18246 0xcac4d141e38e7e 0x2c45138953158e 0x2da058c0011e3e) (w 0x25ca0fac0010b5a 0xa3e38b86710ae2 0xa3c38b8ab30ce1 0x9409187190aa6))) (q (q (w 0x415a8549002e 0x1cec2e9428f83ea 0x70217bc5750b02 0x2b1c07f815903c6) (w 0x9400b81230762 0x5660008717056a 0x25a451380530895 0x1cec6ab841902b2)) (q (w 0xbdc0fa80c10ba6 0x92415a85490e2e 0x17e40918025002e 0x9aa0acc0011e3e) (w 0x2c40ac83258e9e 0x152438b82f703ea 0x5c1248001056a 0x174a058c123004a))))) (q (q (q (q (w 0x2c41474159864a 0xa3e19589ae8163 0x43217bc67712be 0x3fc6ab83ad0df6) (w 0xec42dd82f70aa6 0xad438b81f50162 0x5c0008719004a 0x70453743258246)) (q (w 0x287c6ff813f1ab2 0xc9433581e314d6 0x274407f82f70aa6 0x1c2c1d884790b76) (w 0x5c12480250246 0x1c5c38c82b50a92 0x70605881f50002 0x29f42e9877513a1))) (q (q (w 0x250c13784b90cee 0x2c40e0841b14e2 0x94091870b0e2e 0xad42a480170492) (w 0xeb448840b18002 0x154a0e0c0b10002 0x40c33b88c5021a 0xb6c38c87171222)) (q (w 0x48c0e086fb05c2 0x415a8017004a 0x3c7c486410d8162 0xdcc0078ba5120e) (w 0x5dc48c81590e4a 0x2eac4e889150e2e 0x304091870b03e6 0x23d408680170492)))) (q (q (q (w 0xad42a480b11a22 0x24520e0c0250002 0x19c448c8159092e 0x145c060871702ee) (w 0x4341248f1f121a 0x71400b8123004a 0x70443e82e10a0e 0x2c400082b50a92)) (q (w 0x24540078918804b 0x48c012890702ee 0x405880170492 0xad44dc4001821a) (w 0x3242714017861e 0x244c4e040258982 0xb6c3e08d99146a 0x32606589ee8163))) (q (q (w 0x258a00ac0150519 0x29c48a410d84ce 0x1d3c3a989eb021a 0x4417383be814f) (w 0x241c00f8a188247 0x246400f8a4c82b3 0x11e353804682ef 0xdb41b880010211)) (q (w 0x20ac5488cc68383 0x26d40688bc3103e 0x78e48c8a5912ce 0x3e209cc3870271) (w 0x1bcc75440f9870e 0x102c0eb86a70962 0x388a0fac0d50bce 0x20943e98aa90c0a)))))))) (q (q (q (q (q (q (q (w 0x9be0eb86a71052 0x1bcc3778aab1c45 0x3540eb826f177a 0x1a62137c6a70816) (w 0x16542d4428d8cd2 0x1a9c1c38b3e85cf 0x215c6e742f783a2 0x1672187c69b0f36)) (q (w 0xdf40ab4325857a 0x247419b88f482af 0x2054490433f91c2 0x1ed4595887906f2) (w 0x42400082a70f66 0x247449e865b067e 0x348c4a1435191c2 0x7ec493832b02be))) (q (q (w 0x14c1a88225067a 0x1c5c338892d11ea 0x74449e865b054e 0x247419f81090002) (w 0x10e43db435191c2 0xdb647083510bf2 0x249c49280b308f1 0x23d4053833d1902)) (q (w 0x215445287190aa2 0xdb449681d11bc6 0x42400083511286 0x24f4470891d067e) (w 0x3bc3418c8086a3 0x10b462a818702d2 0xa1c49a893b097a 0x14542a38933125a)))) (q (q (q (w 0x1c5c38c84570cee 0x238448e893d1286 0x24e419f81090002 0x24a4499436d86a2) (w 0x249c49a87a115f6 0x250c029833d0a4e 0x201c43b8ab9094e 0x19dc496813310f2)) (q (w 0x19441a889390e2e 0x415386a306da 0x238448e833f0212 0x3044b7436d927a) (w 0xdb61b688f4872b 0xf1c080867d0245 0x115c14381871a46 0x249c4a18a510102))) (q (q (w 0x24f41b687510e9e 0x42400088e1123a 0xd4449c88c5067e 0x2a744fb8f128247) (w 0xcf44938d0d030f 0x238448e800111ea 0x48e46281231282 0x2a4c091833f0211)) (q (w 0xa4410f41239286 0x48c2b2893e850f 0xb9e39582e68523 0x342c49780b502a5) (w 0x36d205ac5f1092a 0x2ae45958d770d4e 0x2f3c5048e6e82a7 0xcfe32b8b2b154a))))) (q (q (q (q (w 0x23d21a8c4870731 0x249c091893f0682 0x3a4024812c8247 0x19a4420404981c2) (w 0xeb63a685d486db 0x17fc0ec81cb0ebd 0x1fdc02443b18c02 0x48e1488122877f)) (q (w 0x1a9c32388a10785 0x14fc76142918dfe 0x10661b98b4c87b7 0x1ca225c6570219) (w 0x852039c69b0b1e 0x25c759841b1aae 0x38bc091839d1abe 0x246c52d81c10e4a))) (q (q (w 0x294428a855102d2 0x29c38c8717055e 0x453e86a3016e 0xaa45088a2688bb) (w 0x5a40e087251c1e 0x29c40da8cab0866 0xbf404b841b038a 0xb6c1ce8d5f12aa)) (q (w 0x29c20dac45d14fa 0x289c5e28a111dd6 0x65452d8a511c4e 0x29f435180b712d2) (w 0x4ca20dc001070e 0x124c1f544638cce 0x289a1f5cc331dba 0xe742be446b8ce2)))) (q (q (q (w 0x2dc4b484758246 0x15d44778a2688ef 0x304395873b07d2 0x3c24b846a891b) (w 0x1c5c2468a83014e 0x293c29780c114fa 0x74434f847701ce 0x48c1ce809714e2)) (q (w 0x405b896914fa 0x3bac33840979502 0x15544528a2710aa 0x11ae53e8387160a) (w 0x1cec24684f10435 0x1c642358a83073e 0x25a40e8869f0e2e 0x2a0453e8001016e))) (q (q (w 0x40c289421b812e 0x154c304856d025e 0x27dc27887390b6a 0x1c641cf873b0d6a) (w 0x1c5c33b88c5086a 0x1a8c1c38e268207 0x19dc51381031506 0x4fc53e80010e2e)) (q (w 0x25c540821b14e2 0x134c20d8a4e8207 0x2294513882310aa 0x1a8c1c38b051c4e) (w 0xc12097ca7d0002 0x2a0c1cf87171de6 0x1564612412f825e 0x29c438b846b1506)))))) (q (q (q (q (q (w 0x25c09f8103025e 0x2a0400080b712d2 0x25c12f89f0812f 0x3040688474812f) (w 0x15445278a2708a6 0x294438c845714b6 0x29f40e8825f13e2 0x2a0400080b712d2)) (q (w 0x2ee40914103812e 0x5a4541845d036a 0x293c25e82af0d6a 0x115c52d851512e6) (w 0x27c452887190e2e 0x40c53885bd016e 0x25e48d8a81012e 0x1ca081c1a50245))) (q (q (w 0xd0c48d4025804a 0x1ce04b80b712d2 0x147c628409787b2 0x163c06c8144816f) (w 0x129c3e7412f870a 0xa9c3518462828b 0x293c1378a2682d3 0xc9422b812b14e2)) (q (w 0x266c48d835b1b1e 0x2a0c04b896900e6 0x26a0daca83052e 0x27c410dcbd30b7a) (w 0x25a44db81b502e6 0x86c4db41b5812e 0x100c663421b812e 0x6d44ea82cd1b1e)))) (q (q (q (w 0x48c06780051246 0x246c039899b18d2 0x25c4b4821b13e2 0x266c48d899d136e) (w 0x16c091400580e6 0x7d406a85330b32 0x331c322840b1236 0xa5c5388a4f144e)) (q (w 0x363c22b812b021a 0x2a0c0388c9b0136 0x23c40da89d5000a 0x26dc039899b1426) (w 0x2372002c09712d2 0x289c663869b01aa 0x115c0958a71149e 0x266c03880051b1e))) (q (q (w 0x25c086896900e6 0x48a002c91b1506 0x144d2405b8b46 0x2752002c0731336) (w 0x1e520dac9f102e6 0x48c52d8a4f019e 0x294422b8cc70c3a 0x2fa4086809b18d2)) (q (w 0x1cc4cd891b0676 0x1404b8969136e 0x363c4ce400594e2 0x144b480731336) (w 0x15a2002c0971236 0x8442f88cdf173a 0x26920facd650cde 0x25a4039899b1b1e))))) (q (q (q (q (w 0x26944cd421b812e 0x30544cd425f80e6 0x108422a429780e6 0x266c63489f10d8a) (w 0x25a4663810d000a 0x25c03982970136 0x289c10d8a71136e 0x3aac4918be8864b)) (q (w 0xfc40da435b80e6 0x434002899b0d8a 0xa5c04d8969198e 0x29c44db809700e6) (w 0x104a0daca270436 0xd6c22a89f11246 0xc9409180cf036a 0x26c4b48cc71336))) (q (q (w 0x26dc04b8073052e 0x323c12f41b59236 0x25a44f8801f149e 0x86e04b891b036a) (w 0x86c4ce872b07d1 0x1cc4cd81b51236 0x86e4518122836b 0x3204582829793aa)) (q (w 0x26dc4b4810d0e9e 0x6d45418005012e 0x29c430b802e864b 0x1e6c2ba868d149e) (w 0x1c9460d89a7187e 0x266c03888a313aa 0x25a4086874f00e6 0x2a0c0028097136e)))) (q (q (q (w 0xbe192825f036a 0xc9612f80971861 0x29c47138027052d 0x266c038867917ea) (w 0x246c086874f00e6 0x1404b89b712d2 0x289c12f81b51506 0x23640914027864a)) (q (w 0x2ae44238297805e 0x2a0c3a78805100e 0x289c2538539036a 0x25c48d810d064a) (w 0x1a84348435b800a 0x239a1c2ce270aaa 0x275444f8c4d0466 0xe1409188a3005e))) (q (q (w 0x134089804f021e 0x10b44e1852718a2 0x193c0138ce114b6 0x1cc4cd80711026) (w 0x97c0da8a830e9e 0xc9451384a70a72 0x26dc4b4891b021a 0x13541ad8005012e)) (q (w 0xef4364863e804f 0x9c108867300c2 0x97c4db809712d2 0x9f41b64027864a) (w 0x193c27e89370b8a 0x13742a981230312 0x236457a81970ba2 0x29c4422887715fa))))))) (q (q (q (q (q (q (w 0x3540078abb181e 0x1c44788a4f0b02 0x2a0c3a780731336 0x129c29c825f036a) (w 0x246c0868325144e 0x1404b89b712d2 0x212c4528296805f 0xbc01387d11536)) (q (w 0xc945138539094e 0x25c48d810d0e9e 0x160da8a83000a 0x140398be91235) (w 0x9e10e8122800b 0x397a017c2e50245 0x246a027c6a10b0a 0x1cc4cd80050642))) (q (q (w 0x11e0eb8046800b 0x18604582130b55 0x175c389844109d1 0x3264422888f0dca) (w 0x257a038c583087a 0x2f1c3f340738896 0x19340864097838a 0x36006810c832f)) (q (w 0x25340dac01f11ed 0x23da10ec39f0427 0x25341ce81231c2a 0x1a8c29584a7036a) (w 0x259c0538001021a 0x8ce1b08965043a 0x23dc0ca8f1f12b5 0x2294411839d0246)))) (q (q (q (w 0x43435185810e6a 0x8744b380a70002 0x8cc4a9836112ca 0x65447b42338426) (w 0x1c9439988a51046 0x48c4e8895b0b1e 0x25341ce838914a2 0x259c3518233036a)) (q (w 0x2594000810d043a 0x48414641b586c2 0xd2c399823b024a 0x1c943ef88a50692) (w 0x1a8c3318d12843b 0x1f414c810d0e92 0x348c3a282930d76 0x1c0c006407d878e))) (q (q (w 0x14392807d1292 0x2e34038400d92a6 0x343a5818d187e 0x34429a872512a6) (w 0x1e0401e811a801b 0xb6c690883d01de 0x25242e2806300ca 0x1e8c1978181029a)) (q (w 0x303c57188ab0f2e 0x1d2c0c68c3f1576 0x34429a87250b1e 0x237c0068439000a) (w 0x364ad8005001a 0x23dc00684fd0d15 0xe244b381231296 0x25341cf82b5073a))))) (q (q (q (q (w 0x123c0da870b06c2 0x123c4a6400d836a 0x18e091839d007b 0x190c27681970f1d) (w 0xcbc4a4895b1846 0x162420c88a515aa 0x18c1c4894b11ee 0x259c3a5800d12b2)) (q (w 0x1cc247894d073e 0x229456a895b1846 0xe244a585890832 0xe7c4b3874b00c6) (w 0x432038c48f129a 0x1c42a0895317da 0x63420c88a91096 0x252c47b85890e96))) (q (q (w 0x25341cf89670712 0x344ac8063091e 0x320433188a080e3 0x1c0408680738e92) (w 0x14fc2a5895b12a6 0x344ac851500e2 0x259c1c4894b056a 0x1c6247894d073e)) (q (w 0x23da0cbc42d11cd 0x23da0dac9530a7a 0x97e4a48233865e 0x1d24641852911ed) (w 0x31145be895e851b 0x23dc69685291226 0x1d24263895b051a 0xbe44af429385b6)))) (q (q (q (w 0x14a46968c451072 0x256a14bc8f709fa 0xa5e3a482971212 0x14040897900c1) (w 0xff441c406192b6 0x23dc4ad853b00c2 0x234c14b8c83051a 0x256412f82db0526)) (q (w 0x229456a8071001a 0xad41c4894b1902 0xe7c4b3810d0e92 0x23da030c48f129a) (w 0x1a8c03e80719c4e 0x1f4381894880fb 0x198c0da8713000a 0x229456a806112a6))) (q (q (w 0x1c9408687491902 0xad41c489671296 0x18c247894d073e 0x1c422b406186c2) (w 0x344ac8361021a 0x259c351839d0246 0x2594000810d073e 0x39ec4a9406380c2)) (q (w 0x344ac806300e3 0x2562031c06112ca 0x1844b2800d15f6 0x27fc1e2818a80fb) (w 0x2564144803306ca 0x25340028001001a 0x1cac030896500c6 0xd841d1403380fa)))))) (q (q (q (q (q (w 0x22b44af407d800a 0x1f436f85e10d1a 0x153c3ad8953094e 0x1c6409184570c86) (w 0xcc4b383ab0e2e 0x434031894d140e 0x256403089650002 0x1ce44b3400d801a)) (q (w 0xce086868d0d46 0x1c6446384a70a99 0x1864a9810d12be 0x36ec7778b811071) (w 0x182031c00d15b2 0x41b88725014e 0x1c642a680631cf6 0x1840c3896680c3))) (q (q (w 0x186000800d00c6 0xb6c65f8b5f0091 0x25341448ad91a16 0x31ea030c00d00c2) (w 0x2061b880a7167e 0x259c0ff8f130e71 0x13e44a985750102 0x1c6407286430a9e)) (q (w 0x1bec16f84570e2e 0x43418282ff038a 0x257c56c88f70066 0xa641fa817f00c6) (w 0x184503894d001a 0x186000870b13a2 0xbf40dd84ef0e31 0x184074883905be)))) (q (q (q (w 0x1c2030c00d15b2 0xe1c22b810d1c4e 0x3447b80010066 0x1354030834504ca) (w 0x259c77a8c8880c7 0x3a441c81b700c6 0x2b645d38f4305fa 0x18603082dd001a)) (q (w 0x1a140b5856703d1 0xb4c444896d0692 0x3b441d984ab0946 0xfbc36b86df1292) (w 0x23c0d282991a56 0x254c25e8e2f0246 0x29442a8895b11ee 0x145408688bb129e))) (q (q (w 0xdc438b86430e32 0x227c41587db0e4a 0x25641e188a7106e 0x1423c89d100c2) (w 0x3400080330e16 0xaa47078cd480c7 0x7141708eef12be 0x434006830505fe)) (q (w 0x4ca038c06112b2 0x23dc4a98bed1662 0x3045d2895b1e3e 0x212c031858100e2) (w 0xf0c45388a9106e 0x1c5c3218033021a 0x41b8806112b2 0x1423c89d10e4a))))) (q (q (q (q (w 0x300a031c70b001a 0x28c1f580c108e6 0x6941f78481012a 0x38bc0918a01011e) (w 0x29444ad88f7097a 0xdc439280630e9e 0x25640008033021a 0x274438c851500c2)) (q (w 0x1c2c006800508f2 0x18e2ca89568067 0x18c1278ebd12ad 0xcc4b389f715fe) (w 0x184000800d000a 0xce03089590426 0x259a030c0e70245 0x1d040024063863e))) (q (q (w 0x2063a1800480e3 0x27aa047c16913d5 0x27ba051c2a30752 0x265a047c9db011e) (w 0x26c54240e78212 0x141778ecb0fc2 0x8ec1a641338662 0x18020b5c3491b72)) (q (w 0x4120bfc5e90d2e 0x3fe0ba80ff0f5a 0x26aa0bac20b0385 0x33c4c641878a52) (w 0x1a94399418b81a2 0x2a1c4f641a58b16 0x5de0bb89ee836b 0x176c25988cf1135)))) (q (q (q (w 0x6ee3618004836f 0xe6c15e87cd0089 0x238c0158031008b 0x24ba018c1f3073e) (w 0x3a40fc41c38992 0x101c0608e6c83d3 0x27420f9c61b0602 0x199c4ed41ff86e2)) (q (w 0x7945a4421393d6 0x196c48a424f8be6 0x1a5c38d425f9222 0x59e0b381228513) (w 0x972146c3cf0009 0xb5c68b81b30446 0x6ce0e885eb047a 0x29ac7348145143d))) (q (q (w 0xcb4536854f014e 0x31fc002414594de 0xa4e59080048447 0x33c06a803b0245) (w 0xa5e67a872e8077 0x204c39282cd1a01 0x8bc14386728533 0x1cfc0024237846e)) (q (w 0x19644298876850f 0xdf43a8869f0bc2 0xbe61c9812285cb 0x1216ac2d50245) (w 0xcd44ba432598aa 0xd3629084f8868b 0x536068818d0299 0xc5a1adcac70009))))))))) (q (q (q (q (q (q (q (q (w 0xa1616d891f050a 0xdb61ee833316d5 0x1ce41c88ebd0029 0xdd41b083770246) (w 0x3f4287436d86da 0xdd635d807081fb 0x260a0cec19d0245 0x75445e43778676)) (q (w 0x110c19789ec83ab 0x28c44f04385933e 0xe164fa83848723 0x2f72123c267048d) (w 0x9fc0d8439385b6 0x34e07480d28363 0x2bfa13fc00109c1 0xe24042439b8b2a))) (q (q (w 0x7de2f881f6810b 0x8a21d1c51918c1 0x6c3bf42298996 0xef637d88c88753) (w 0x53a1b3c3670e51 0x196c141414f8eaa 0x73e32d81ce8507 0x2d21e7c6591029)) (q (w 0x1c9c14440b5873e 0x5362c1814c8513 0xbca1eccce71b05 0x147471742f38a5a) (w 0xfae2c589ba87d3 0x1992075c0f301d5 0x1c140cb43fd854e 0x100e1c3844c832f)))) (q (q (q (w 0xa20dc7050985 0x1a9c1a7400383ae 0x8c63918230869f 0x1a1a0b6c6cf02d9) (w 0x2ae413944218eaa 0x8761b8821c84e7 0x1f20b5c36f02d5 0xf1c002407d8556)) (q (w 0xf061e08004878f 0x121e9c3d30009 0xf2400243d187a2 0x161e580048793) (w 0x48a06ec0dd0245 0xe94091439d873a 0xeae1d58122874b 0x48a1c6c38d0245))) (q (q (w 0x38c09141a18342 0x1be037812281c7 0x48a0cdc19b0245 0xe5c09143cb8b4e) (w 0xade15b8122872f 0x48a0b0c1610245 0x4fc09b412382ca 0x4ee09f813a826f)) (q (w 0x3b203ac13f00e9 0x4fc1b140ed827e 0x4fe09f836482cb 0xa1a1b1c5231091) (w 0x10f636a83658d76 0x3cc418a4441906e 0x112e34f83a28887 0x195c1eb8273111d))))) (q (q (q (q (w 0x41c223444d8b02 0x14cc21687950896 0x2164405840b0c9e 0x21da083c69f17a2) (w 0x2adc04044479c0e 0x374435444b850e 0x112c462445581c6 0x21ac057876c88bb)) (q (w 0x24ba0fcc03703f2 0x21643bc84e50976 0x28444ed853306f2 0x2ca42fa8d2d129a) (w 0x32fc22e89e703f2 0x27ac0b180c10a12 0x58e22589010002 0x28444ed800f14a1))) (q (q (w 0x27bc22589eb1a5a 0x240768d0d070a 0x279c48084d50022 0x2e0c67240ed82c6) (w 0x2fc33889db08a6 0x240466387190e2e 0x44f3869f0896 0x3b422a80c113d6)) (q (w 0x14040fd843281db 0x294416d8d61044a 0x14c42d83850f72 0x3b4480800f06f2) (w 0x27bc32d80a3017e 0x331c4a681631a1a 0x27ac4f380010896 0x28c4ae89da8147)))) (q (q (q (w 0x112c4ae40a38896 0x114c52889e281db 0x34407689db1706 0x1a7c66380bf0146) (w 0x240400089eb13ce 0x292051c45d0896 0x112c66340ed896e 0x117619b898282c7)) (q (w 0x24040b1894d0146 0x1bf405e83588147 0x28c0d68390817b 0xd8c13c86d882c7) (w 0x43c39386bd0f22 0x14462585fd0f0a 0x20cc43a80b70a4e 0x217c4328ab51016))) (q (q (w 0x3ac3b187ab040a 0x58c1cb83131372 0x232c0eb81db039a 0x204c2f3864513ae) (w 0x10b429c84a70642 0x27ac22b860313c6 0x25345c289db1202 0x6b605183911ba6)) (q (w 0x17241cb836b1371 0x39246f0811302c6 0x1f2c40188510a4e 0x278c5c289db094e) (w 0x24044f584570c06 0x28c1c88dd3129a 0xd943114163835a 0x278c2168163156a)))))) (q (q (q (q (q (w 0x19145c289db0c06 0x253440985e713d6 0x58e05183911ba6 0x8b20d6c3851201) (w 0x58c07387c105b6 0x19e44f381ad0f26 0xe44301870b0ce6 0x34920b1c7170146)) (q (w 0x14220e6c2430f76 0x39ec1c841db860e 0x58c6eb422d8146 0x182c6b042799306) (w 0xb6c46b8cd70dfa 0x7ec1b286288627 0x200c4158ab50626 0x23142168d050a4e))) (q (q (w 0x145438b890100a6 0x278c4f584a70e32 0xc4e051839115f6 0x14042198631050d) (w 0x355c69689131ac2 0xb6c22b8afb0626 0x84c13c80010e2e 0x76c4cf822d13b6)) (q (w 0x28c1c88163129a 0x131c245817c82c7 0x6244218dac82fb 0x1894266876f1056) (w 0xf3c5a18bf70812 0x76e32785e70d36 0x13343b7857711a9 0x29c39281c1009e)))) (q (q (q (w 0x1114266868e845b 0x1a841ba86d484f3 0x8b44dc828d04f2 0x21fc42c86cb03b6) (w 0x14544eb88651152 0x58c4f780a71202 0x10b43278d05094e 0x278c4f5854f13b6)) (q (w 0x28c1c8854d0a86 0x232c33487fb035a 0x6242e0882e83b7 0x1a6c28889e68313) (w 0x9f4203894d0d1a 0x21d405b89d9053a 0x9f43468510845b 0x221c1fb4279853a))) (q (q (w 0x2ad44258c4b0d96 0x9e443a887f1056 0x101c00d810b129a 0x145405b852713b2) (w 0x58c4f780a71202 0x193c682854d094e 0x153c4ed842d13d6 0x28c1c8854313c6)) (q (w 0x9ec36e401b93ce 0x201c55a88790c52 0x6a05bc6bf1006 0x29c35f80b713ca) (w 0x1534253816313de 0x10b44f5864f1a0a 0x150c4f1854f13b6 0x1c200dc0a30722))))) (q (q (q (q (w 0x13c5c5810b851a 0x902027c8051572 0xd1c1a582d71902 0x42c4dc8b8b0e4a) (w 0x1efc3f281290772 0x275c02784690f3e 0x3cc07a81ad060e 0x201455c87db0036)) (q (w 0x2ad4365882b1896 0x34144f1842d1006 0x211c46c864f0a86 0x27bc0538515100e) (w 0x276c253890102c6 0x28c1c8854d0a9e 0x2a4376424193d6 0x18a436e85ef0d42))) (q (q (w 0x90435d86230daa 0x2ad443c8c4b0d96 0x232c40188071056 0x27bc053851513ae) (w 0x34142a684a702c6 0x276c21689eb0c9e 0x3d40d683070a9e 0xe44480854313c6)) (q (w 0x221a00dc01b0146 0x43c08a81db1096 0x240428a80510a4e 0x129c0b189ef014e) (w 0x10b44f5864f0a9a 0x150c4f1854f13b6 0x3952054c0a30722 0x200c00d804f0d76)))) (q (q (q (w 0x276c28a816313de 0x150c4f189eb0a9e 0x6b405183910a9a 0x2a40878188809f) (w 0x240428a804f0a4e 0x129c0b189ef014e 0x10b468289eb0a9a 0x150c4f1854f13b6)) (q (w 0x622027c0a30722 0x1a6c22f40a981ea 0xd8c22285050bde 0x19a40ed87fb1066) (w 0x129c4eb88cb00a2 0x341421680a90c9e 0x24040b189ef014e 0x153c4ed854313c6))) (q (q (w 0x145405183910a9a 0xd2a028c04f13d6 0x26e45c581290772 0x1da4085879d0fc6) (w 0x236437986eb098a 0x140c62586cb0d76 0x20ac55a8e55108e 0x14440188070fb6)) (q (w 0xc1c32784a713ae 0x341421680a9035a 0x24040b189ef014e 0x153c4ed854313c6) (w 0x145405183910a9a 0x173a027c04f13d6 0x278c28a810f0036 0x276c25389010a86))))))) (q (q (q (q (q (q (w 0x28c1c8854d0a9e 0x3074116401b93d6 0x6c02786bf016e 0x1454682864f085a) (w 0x29c480854313c6 0x276c253816313de 0x28c1c8854d0a9e 0x13e663801b93d6)) (q (w 0x19ac276834d0f79 0x331c4a640518002 0xe442a782130153 0x331205bc01b0146) (w 0x17c400884cb05d6 0xe442a1854f0106 0x4600d866b0146 0x58c212805108b9))) (q (q (w 0x6c05183911202 0x17c40df863c80a3 0x153c041801b0cd6 0x20e05183910a86) (w 0x1094028813502a9 0x14600d80a30722 0x20c028801110d5 0x25ba008c04f129a)) (q (w 0x2ae44c48c8100c2 0x39c000808f10ee 0x153c4f5870b1ba2 0x28c1c8854d014e) (w 0x27bc00889e7016e 0x4600d80a902c6 0x1c6200dc6bb0215 0x2c3c1ab40118022)))) (q (q (q (w 0x48a027c28d0216 0xd8419f405180de 0xbc43748983168a 0x2ae42c686070bfe) (w 0x14c434d865d1656 0x20e205801113da 0x224c76f821117a9 0x31f40608361060a)) (q (w 0x21543bc88a509ca 0x2d0c4c1899f10b2 0x1b94409870313c6 0x1c4c6228c830dc6) (w 0x14c42058083111e 0x444f687490cba 0x21aa041c9e70d36 0x1db406980fb1b32))) (q (q (w 0x267c2638b39129a 0x204c38189e31306 0x27b43898c451906 0x71418d408f8022) (w 0x1c0c3868c7d133e 0x2ae4595801113da 0xa343f680be8147 0x7144dc80170602)) (q (w 0xd840448bb10e4a 0x27b43a482db131e 0x6b44f3869b0022 0x2ae4595869b0146) (w 0x27b43a4808f111e 0x3cda00bc9e70022 0x39cc4c940a38cae 0x1a3473840a981ce))))) (q (q (q (q (w 0x2f2c1c08ac2816f 0x11f205fc1d701b2 0x1aa42c380670812 0x25945bc80e680cf) (w 0x251c196897e81b3 0x7fc53f40f598e2 0x43e196823281f7 0x4560878e5111f9)) (q (w 0x2d42091c28d027d 0x544ef412984e6 0x4d679189ee802b 0x279a0aacc5d0e25) (w 0x245a0b1c9110682 0xe1448088fd0652 0x6fe1a28c428313 0x76e00283c90115))) (q (q (w 0x7fe081839d07e9 0x22e44d0832f1bbd 0x14c448342138b26 0x7c518422d9a7a) (w 0x9066e8894c8467 0x3cf2003c0070909 0x2ca4024427383be 0x9ee1b08efb04f3)) (q (w 0x31944ad852512a5 0x14540038eed098e 0xa7619789b4800f 0x91216bc32f1231) (w 0xccc4ba42458732 0xbac16d89f485d7 0xedc4e6861e85d7 0x128403342f1876a)))) (q (q (q (w 0xc4e1e3807080cf 0x58a0b3c57502cd 0xf1418a416387ba 0xbe414683570637) (w 0xd661e88314869b 0x77e0f681df1099 0xc5a0f6c9f51221 0x17dc6634363851a)) (q (w 0x257c3fb87c10dfa 0xf74488824d067a 0x13f416d816314da 0xf7457d824c86d7) (w 0x58c1b58a5314da 0x15cc6d1416383da 0xe7c000873913ee 0x24120f6c16313ce))) (q (q (w 0x32fc11b424d81d2 0x12f43f58a52846f 0x14bc7138827143e 0x273a1b5ca6b014e) (w 0x18b441387250782 0x294c25e851d07d2 0x3741c3836b14a2 0xb8456c82ff148e)) (q (w 0x40f68a6f18be 0xe5e0b189e71222 0xc14015823707d9 0x2ca41cb81df109a) (w 0x2442015c16313ce 0x29bc5288a53032a 0xdac48841df83da 0x1ccc452882303be)))))) (q (q (q (q (q (w 0x462f8a470b1e 0x272c392839d06c2 0x29bc0b189e70712 0x323c50f41df83da) (w 0x8de62f8a6b1c4e 0xac31682c303b5 0x58c4f3845703be 0x291c1c3836a8057)) (q (w 0x21346fe80e901c6 0x317c59483971222 0xac00081ed14de 0x77c11b891086d7) (w 0xac1b58361073a 0x29bc0b189e70002 0x3c7c529402b83da 0x244473d8a47032a))) (q (q (w 0x208c41b8169143e 0x257c58288a5114e 0x29bc53580010056 0x7041ca41df83da) (w 0x129c43b87cf1c0e 0x29c000870b02d2 0x105c14742378b02 0x287c3388f1f1222)) (q (w 0x1c5c28a8643046e 0x257c62f8a470e32 0x29bc53580010056 0x279c0ef839d03da) (w 0x15d40a2423782c6 0x3941b8889d09ee 0x25bc4d786fb05be 0x18468582ff060a)))) (q (q (q (w 0x77c1ce823715b2 0x58c4f380010e16 0xac4af81ed14de 0x272c39283e881cb) (w 0x294c1b08389073a 0x244422b8a4714a2 0x7b4537800118be 0x5160b189e701ca)) (q (w 0xac4af828f1221 0xdc280884c83bf 0x77c6858cbf1a5a 0x1c5c2a88d57028a) (w 0xac0728a510e32 0x69c6c6402b8002 0x6841d382ba806f 0xa12072c3bb0336))) (q (q (w 0xd6c4d74145878e 0x58c1ad89e683bf 0xcbc5364163935e 0x46a015c1630056) (w 0xac488404d809a 0x264c19181de8057 0x331c71d41638056 0xd6c0b18a6d0896)) (q (w 0xa4c4e841638056 0x7b60ed808083bf 0xcc438b844b19a5 0x279c015899314da) (w 0x279c015834502c6 0x16c2ee402b82c6 0xbc07241638a9a 0xb54171804e81cb))))) (q (q (q (q (w 0xf041c68356846f 0xf041c683ee850b 0x7ec0cb428f8206 0xa341b1831501de) (w 0x1ec0f6419785c6 0x2cac55c89bc80f7 0x444f641ed911e 0xb561d5873a8577)) (q (w 0x9b2138c1ab04e1 0xe448c426d81c6 0xdae0008f1c8647 0xe5615d833112ea) (w 0x186403443979126 0xaa4581801d0e42 0x162c20584530956 0x102c18881cf0eee))) (q (q (w 0x55c48385b710ee 0x242c28a85510a8e 0x115c38c87510cb6 0xdf478e89151206) (w 0xa8c19e802b03a2 0xcf419182bb072e 0x39a00ec8930576 0x123c4b280331bae)) (q (w 0x4a200ec01d129a 0x146c38087490d36 0x102c4348e3482af 0xc6c1af41cf8d4e) (w 0x224c15d42a9851a 0x55e2c781568623 0x73a18dc33112e9 0x171a1afc4bd0a32)))) (q (q (q (w 0x25c414084af1032 0x97423d8d4906f2 0x22943e38855054a 0x21dc79b8b751156) (w 0x163c17b87510f9e 0x196c1bd82a303a2 0xdac47d42a58d3e 0x7c1918331054a)) (q (w 0xac1c8801f122a 0x3c7200ec311003a 0x76188801d08ae 0x25340198dd50211) (w 0xf44b242a5803a 0x26e200ec01d054a 0xf622a859b004e 0x276a152c35d0575))) (q (q (w 0x208c42a8277016e 0x8d4452806f00ba 0xf41e88f27057e 0xc5418c8cd71636) (w 0x62416f820918ae 0xadc18280c108aa 0x7401582a503ce 0xf61c882bb0022)) (q (w 0x1cb205bc7491889 0x4a437086e51802 0x1a6c2c780d10a6a 0x240418ac7490cae) (w 0xe4401e82a50576 0xd6201ec9eb0056 0x384435420d841a 0xcc60698d610fee)))))))) (q (q (q (q (q (q (w 0x1014139844f0469 0x3f4497886b057e 0xcc407083530a7e 0x6240698d610f82) (w 0x7401e82a503ce 0x1b41ae403d8022 0xf615d803d13de 0x1b61d1830b0939)) (q (w 0xe1c20186eb039d 0x195c0ab40fd8b1e 0x73e32b824682af 0x10440e587230f15) (w 0x13fc59980210e5a 0x2cac55286a7018a 0x8629a83eb1572 0xa3408583a106ad))) (q (q (w 0x2ae4640815b0166 0x278c3c980b7111e 0x27bc15d87490056 0xf4416340b385b6) (w 0xa4433a82110726 0x3b0c1a68edf1372 0x260c16d80b30a8a 0x1d2404189db0676)) (q (w 0x6b401e801d0056 0x27bc48082bb0a6a 0x3161e98c9c8167 0x2ce1c880b313d5) (w 0xb9c085c2d506b9 0xc62059c2bb0166 0x5e4428876d1e7e 0xd432e81610c0e)))) (q (q (q (w 0x278c2a5819d13b6 0x13d41068407038a 0xb6c27c8d610f5a 0xcec4c180610f82) (w 0x7401589ef0d4e 0x6b4480803d0576 0xaec08580b300b6 0xd8a01ac0b300b6)) (q (w 0x27aa059c2a902f2 0x14d40238983062a 0x3842023c9010576 0xb6c08384530422) (w 0x12dc08885de820f 0x46404586750422 0x276c040828707a6 0xb6c10680cb020e))) (q (q (w 0x2404068837713c6 0xe4402389ef04ce 0x7401e81ad006a 0x322065c2bb0056) (w 0xf401a8391008e 0x203411740c98056 0x2f542ef8edf0132 0x46478982110906)) (q (w 0xcec4c180c90e6e 0x20414a83d30116 0x11c4f780cb050e 0xaec00e802b0722) (w 0xd40d68901007a 0x263c059813e808f 0xf414d898305b6 0x2ce0238035035a))))) (q (q (q (q (w 0x21ac09f828d1c19 0xa9406982db131e 0xf400e80b307b6 0xd60238035035a) (w 0x1fdc0ea822910d5 0x24041bb80d30f82 0x5f2059c2bb0b42 0x15cc059853f036e)) (q (w 0x135401a85a1153e 0x6b401e801d008e 0x163c3728154806b 0xf61c385351262) (w 0x11e32b869b02a9 0x7c48b80011509 0x2cc00f815c8167 0x65c4e840b38722))) (q (q (w 0x14645e8836710a2 0x56466386590816 0x26c48a869b0256 0x32600f83230442) (w 0x2ae460b832511fd 0x7c05b869b111e 0x324133874d0a36 0x7c19185b70166)) (q (w 0x294448b40b38722 0x62205bc391003e 0x41e05b80cb8e16 0x101c313842b08b1) (w 0x8bc2f385ff03f6 0x1742d28ab510aa 0x1454116889f114a 0xdfc2c780470e6a)))) (q (q (q (w 0x6ac34d86570e9a 0x142085c01f0646 0x377c01383cb027a 0x38c06e86b310fa) (w 0x6740378f0f04ee 0xafc045810b056e 0x79c16d80c5041a 0x2cc05b8107068a)) (q (w 0xe4400f802b003a 0x9e00e8267006a 0x197420581ed1e65 0x60c3c440518e9a) (w 0xecc31383e5031e 0x1aec0b680710856 0x20dc2ff83e1081e 0x229c55a87f110aa))) (q (q (w 0x2fe444f88ab114a 0xaac3a8864500d6 0xac2f3837d0d4e 0x2fbc63e406b8b1e) (w 0x197420580510dc6 0x1463a6837d0d4e 0x12741d1830b11f9 0x5642a385b70192)) (q (w 0x245c6638b850e32 0x1be00f83230d4e 0x23fc14682f91d31 0x327c04481570e4a) (w 0x32c13382db0e02 0x1bc1be88fb0b6e 0x7c191801d0266 0xd40158391004e)))))) (w 0x167 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711589932),(1,2150185501824244297456357696749574),(2,12953575583),(3,4624916812542285873918532410613800),(5,14631403653),(6,103915996905512),(7,4612194980717128228937),(8,16711680064),(9,14631403667),(10,14631403712),(11,4624916810124434054526046372036672),(12,118761215754336),(13,12550856815),(14,125357211844704),(15,5704785945),(16,4649879619237140308726899816777589757074153478),(17,139101174407192),(18,2329659644000927854175748190550043947271807687033681584134),(19,9298185950425772720172),(20,257522057164194992526507319301),(21,1867876),(22,66526963769397),(23,106115556016156),(24,76471679371606795022802988),(25,136901345738792),(26,125357211254848),(27,869298093518102624),(28,16979329048),(29,9334381299257760227349),(30,2596457950851226167817520254525465),(31,16644489396),(32,13208400238713586335751),(33,316950433490389787812334772265),(34,3914970575181272789438627425878060),(35,2596457950851595143240190339514428),(36,959366237305086017),(37,16980041752),(38,84629862177234599719125012),(39,846779546565230695),(40,37783396429933295929139245),(42,9740205143287027277828),(43,11953868503918762827780),(44,8560320680630114459781),(45,121510329843740),(47,462800802524104501441175937416931626360838),(48,117110136283164),(49,1134999473396047925),(51,128452095013248739093880861),(53,1544926134780464943502294138124415454206020696299079573533),(54,32644797613785568709779511),(55,524937658200553448674779734061),(56,1949886),(57,309521584181328967794074017837),(58,918811848412078109),(60,7416460412976784285859),(61,118760746262624),(62,111530380237669492146413597),(63,1328587180855132166),(64,190),(65,68915855830770248959205440),(66,869299194237984937),(67,12080324660),(68,309521886523486867637536489532),(69,11678236816),(71,7626713431462925868350282817798208),(72,316949224232528779857931640873),(75,7220986003067792995921650862800936),(77,136351723749416),(79,2109620692289971016173861495947309),(80,120960775757920),(81,911162559004888583534868439085),(83,8658067553),(84,930999824955728392752940646452),(86,130869245464505973024653331),(88,7221065236671764972814013718904933),(89,9298185951526627311712),(90,9335083931726855446630),(94,68312204969557683284172978),(95,250093207523047754730945486877),(98,118209782366367),(101,12886392953),(102,487303126885849986572636982142785829486598),(105,959367338091946117),(108,1116992775226982520),(110,99515802738716),(111,16711491696),(113,99515802624028),(114,106115153362972),(115,12080578612),(117,292180448849430019954954149907),(118,60755016410204726159802464),(120,124824727087445609443172371),(122,100067639099513),(124,2535603289261842370909833189892121),(125,9298276008119836844077),(126,309516445619293715474004942877),(127,8117526759219196518496),(128,117658348609682),(129,106113677393948),(130,117659959279767),(132,16711581748),(134,917544),(135,11275280439),(138,12215189625),(142,1059715363866708164164033257508),(145,76169411045737387432189981),(148,246385703834292823814712185494871344873557),(149,136902687924320),(150,959366237305085976),(151,309517654655852341339250524189),(152,869297544702009446),(153,12885434421),(154,138555109671036),(155,837756402512576541),(156,309521885785477477703784570905),(157,981886983952621597),(159,9298023808194400591901),(162,106115490046133),(165,703177749821822151431014260755),(166,85837312243827926678839308),(167,13872496543863264780361),(168,869294795787780124),(169,1032480683002389265719606222889),(170,2596457950851595120723841470103612),(171,448172077617791644801973264413),(172,116561654906945),(174,100063678832664),(175,869294787264938012),(177,1121513415941816348),(178,9298010295745848385565),(179,6936696429028427145244),(180,111225787599524400567001129),(181,3501383071578177821898116451357111458084290566),(183,138546787131447),(185,1139516821147672745),(186,68310876614821645363994726),(187,138552693751932),(191,13134563722822712401956),(192,703177749821822150881258446868),(195,7896026185206296133657),(196,16644571318),(197,954862078995406869),(200,871548477452536442068228349969),(202,12544348967910376710169),(205,106113677910044),(206,95668316930076),(207,106113677910112),(208,106113677795356),(209,378334258026217496),(210,114852565098902884566278204),(211,106113677795424),(212,16978984984),(213,100613435088920),(215,1032480683002407281767987511332),(216,1324114368425951271),(217,68628616563011850228200275941207121955),(218,1116998272784728119),(220,136347495440439),(221,16040452198),(222,100067035119783),(223,864791196093849653),(224,136897586765883),(225,1017933926604660917),(227,15237474508084322050083),(228,76171514163677233965932569),(230,33551602663448636939395106),(231,1117018060034482277),(237,12953575568),(238,6235747184072773926956),(239,12952993850),(241,41875732717109506776588149125152047133),(243,99517145063468),(244,564565039892505934498391826477),(245,1139536611148349484),(248,1031448572972048517),(249,462822571269585475714954312591403477827669),(250,1031441424938508390),(251,1031434827734229094),(252,37886892555654767858421851057719607341),(254,14631403698),(255,869294245696765980),(257,108203030288100962167349295),(258,59488916131983744046680402108340305954),(259,9297974253752610160668),(261,92919941062758),(262,100617260753065),(263,96218610196582),(264,100616656707686),(265,9150580473189266538592),(266,100616522457190),(267,100617059360870),(268,2535603291982183773509575847911444),(269,869297544702009372),(270,571695147480755868290649956702293539815430),(271,819750800901554279),(273,15973490875),(275,1139547059998621792),(276,68916889244805178124820576),(280,2535593386950343254033372371443762),(281,14227611673),(283,842273742544797724),(284,139104060285024),(288,105564391079989),(290,76170886956408315099004973),(292,14228562004),(293,102266259726381),(294,9335011874132683161733),(295,8560320691627378516131),(297,107598862521694125310746669),(299,106390194929469434559594528),(303,125351372333080),(306,6678478005603636936732),(307,1384560),(308,15827869416879370706970),(309,1736816),(310,6678451019745906401308),(311,37782658488106155097038873),(312,7822284244909744898072),(314,136352328237224),(316,7859159751647359574081),(317,9298118379387388174397),(318,111225898279994892218925103),(319,815242252062228524),(321,111225898279995991528939561),(322,869297544366473244),(323,238),(324,124825649640847370432765997),(325,869294245227429932),(326,12819325111),(327,106115422224412),(328,316950433453496299666459287597),(329,1581243),(331,2596457951153826575624199557578802),(332,1860055370077528117),(334,1135007169977983001),(335,9150544430646808215592),(338,12886376512),(342,911162558709718157058575278097),(343,106115422937269),(344,14056981990751726837801),(345,309521886228262379271869661201),(346,106115557138476),(347,103915995889692),(348,968384432145981542),(349,12885884992),(350,106114751733804),(352,106114751537196),(354,117112149655684),(355,70124781871092051637207085),(356,65289853477492267045396524),(362,139102986346524),(363,138546787590199),(370,309519165702428374188687728676),(371,139103052759068),(372,2535603294400404365641304639086652),(373,12013019161),(374,981896881436541108),(376,212522434451436936734087828373704863760043704976457732),(377,309521583996821001808768573493),(379,1032479775533247787902085439517),(380,103916399665180),(381,139103590424620),(391,2596457951153642076658263593918500),(392,12886278208),(393,15973490871),(394,448172077617791644801838587929),(397,12080128041),(401,8322285592),(415,8458230324885875828363312023380041),(418,12080586817),(419,11584834534455803985946),(422,6899906541816929165340),(423,20771297054831599083014455196343631901),(424,138554371514413),(425,118211795796064),(426,131403519107230),(429,1581239),(431,2535558722513401700129436372271149),(434,111),(435,37783101291044111588532283),(438,4362575925),(442,1556591),(444,107598567364772951415431209),(450,12886392857),(453,106115557187628),(454,106115557187612),(456,14228652116),(457,855784546662424678),(458,105561169690665),(461,1139531115201470560),(462,106115557138460),(466,139101174472732),(467,106114751643692),(468,25390246441303525526994953),(469,139100905971740),(470,114852565094399283596582957),(471,102816485285932),(472,484580037182980160625620989160150578380806),(478,8449559148646590742674),(479,64685390486616310069502017),(480,12953575611),(481,14020102025498287628333),(483,12953575607),(484,12953575599),(486,316946806270209086154976133165),(490,7084410014100092207265),(491,113646849008260079369855063),(492,65289853472984818926297236),(499,1139510223473811500),(500,309521886043731894736724926489),(504,34155954888288459867660308),(508,99139296414992465398530115),(509,32039744327097051387052036),(510,309521583996848018455240450077),(511,108312768168068),(512,869295345544495148),(521,9334921799391490941031),(522,105557411667993),(524,14020102025497213886493),(525,1022569605905550898165438816306),(526,70124818742059450730348568),(527,855787295844098092),(528,500915750973237376465208421054021623857158),(531,76473118411316372855619747),(532,136347495350312),(535,179226167279687),(536,118210990497894),(538,13423403111),(539,1135012663307706413),(542,13577380161132188991568),(543,111528129518700475678326816),(544,15680308985535077875792),(545,886422498857074000056566865993),(547,913638439231010768779729346580),(548,98964167204916),(549,103),(550,2364125376748080345825089691798189906336604245),(552,2535603288355037357259617449910313),(553,279804977465557526442846486548),(554,7084364964907463475228),(555,16711852128),(560,8449514115399230496870),(562,1139511323186765868),(563,74961407666921881293955168),(567,120407396073604),(568,761188060813131800),(575,2251609940124371713167009396408324),(580,1139516820744904867),(583,11275280449),(584,13134545706773861965860),(585,97318054649901),(588,114912656949392),(596,12952928310),(599,12396644407632368042000),(602,114912723607648),(603,114912455172192),(607,6715173318874374668316),(614,2150175607069896720337866078683142),(622,1031434278112927846),(627,7221379655909810011544118534676500),(629,846777347407683628),(640,1026913085091373101),(659,812122821726034709945124069384),(671,119311441764448),(674,119311441666144),(676,103366241050668),(677,119311307448416),(680,136903761928288),(682,309519165702428374188352053273),(683,869299193835233324),(686,534850549498007648352139116568),(687,869295345544364076),(688,13171551798107648524348),(693,124826092304153396034289690),(700,871548476862213607912668135453),(713,121510733455456),(714,139103053766752),(715,2393566996984906459601096933785622),(719,121510330736736),(722,7416415369282788139110),(727,16644489269),(739,1648378493627318318),(741,116561185243190),(742,316950433453518819314602049624),(750,120960775880800),(751,120960239009888),(752,111225344823623436009480237),(753,990910679237263456),(758,15495773987504701005869),(760,15369789542),(769,136903627808937),(783,3166831053069703132748883200831401373210902534),(792,131407277252710),(796,70126036357782601903415398),(797,9187550523628453175398),(809,1783483732595408962),(810,1765436344710070278),(816,1031424932129874068),(820,1841997538375368710),(822,128108474212454),(823,128108473950310),(824,136904835670118),(826,128106594902118),(841,255046176864330879080394727460),(846,7971868421699069449160649796501540),(853,9150544426797242687608),(869,108203214796076295335501894),(883,1026936175708119143),(911,116556353511513),(920,1769972933713297474),(926,16644374581),(944,27404360062709431466254141568975897514718521327620),(945,14499438098204019703812),(946,14647012050793696116740),(947,2292174757820739162940200003551238),(949,129659803073003585993244677),(950,824258248953741414),(951,262470491963644309505084358662),(952,309519165702428382435561971741),(956,3514709),(957,257522661737771761182796259363),(958,3547417),(960,3252489),(962,262473817026188621641226010630),(963,98961751285812),(965,262470491963644302907209203716),(967,1031439775671165030),(969,117660026478755),(977,3547421),(978,15532708014095745040434),(979,1139541013222342803),(980,3186983),(988,3547433),(989,3219755),(992,959382731389051049),(994,2596457951153199170125421045161996),(995,3547437),(999,2596457948433226900589728927948841),(1001,3547445),(1002,3383607),(1004,3449143),(1005,3383611),(1006,3416379),(1008,12885893173),(1010,3350847),(1011,815242252061605928),(1012,118210252169363),(1015,7859159751645949427752),(1016,3547457),(1017,3187015),(1019,963870937719316643),(1020,3252549),(1022,3187055),(1023,3252551),(1029,3514697),(1033,974901),(1040,933445479859504793384852684860),(1041,3449173),(1043,2596457946921479298736985873817625),(1045,3383639),(1051,3481969),(1053,2596457951153457550663585053777945),(1061,3514721),(1066,3449189),(1072,3449191),(1075,954852191243370580),(1078,819744202422255670),(1085,534855084593257325020419735700),(1086,89070240825368),(1089,15237560108916392214578),(1090,1134996176338190460),(1091,871548477895258297637496496160),(1093,174245343505418382651024761295963741978660),(1096,1022575349041095358548436992021),(1097,12886278265),(1104,14056995511447354933336),(1119,120409074065540),(1122,16711983206),(1123,2596457951153642076648368861839408),(1133,117661166936153),(1145,118211795402848),(1148,1062975420436734133),(1156,118211795820646),(1159,13872496541113814622281),(1167,104465887043750),(1169,139101174472748),(1172,114852675792889672121458773),(1176,2596457946921479298736984867184665),(1195,119860459012136),(1206,316950432973696283623354155034),(1207,6678387953402701627420),(1211,2150123604822501335320604474130436),(1214,815241696802979864),(1220,1032480683002389265716452073501),(1232,136354073247864),(1235,14020102025498287628341),(1248,100617461858341),(1256,12483231802),(1274,12214345753),(1278,106114550341728),(1281,1603406818917769252),(1284,103366240018453),(1291,116556353404983),(1306,881476783329044065650706522148),(1320,16711868512),(1326,116560447348820),(1327,316949828990609012000148881444),(1329,8560307181928007909478),(1339,1062975417483559014),(1346,12886393012),(1350,117655865139289),(1351,871548477452536439868466921501),(1354,3088741),(1361,864796144299327633),(1362,3416405),(1364,3481957),(1370,3383655),(1372,3416445),(1374,871548477895258300936769216537),(1384,1071982616738316390),(1386,3449209),(1388,117110606307475),(1394,1031442525658071142),(1402,871547570758171728897123156000),(1405,16711868629),(1407,139102986444981),(1408,309521885859327508242703425577),(1410,14020088508101597437981),(1411,8560320674582800539781),(1417,959366236768223379),(1420,114852675792881974466060317),(1421,100617260679327),(1426,1135009364772757533),(1427,1031441426146426982),(1428,103366241099939),(1429,3416421),(1433,59153242270379607570387240501977481252),(1435,100616656674966),(1453,139102919499930),(1454,9150616477794412150904),(1466,114852675792878126175363117),(1468,136351656091689),(1474,16711753897),(1476,968389382095683686),(1481,111225344855152483302383633),(1482,107599010140683813456879657),(1483,1062975417483550822),(1486,8560320698775009304709),(1489,9335169524312118607992),(1490,316950433490362758519331454996),(1491,103366643851412),(1493,106115422920868),(1499,136347495358505),(1503,911162559152462532824600518697),(1514,118209782268051),(1516,1031427680909017257),(1517,2596448046424217520074248543731748),(1518,855784546461098086),(1521,136903493492838),(1529,13208332683068834390054),(1532,2596457948433374528592112544874544),(1534,15532644956004581916740),(1540,125908175700070),(1544,309517654655852345188011106340),(1547,14020102025498287677499),(1553,13872514559910437724247),(1564,109961968525449),(1566,1062975419631042662),(1570,113643749955255696165109847),(1573,103367511445551387431854150),(1589,106114751733918),(1594,117659958976631),(1600,14020102025498623172653),(1601,13872528070709923864664),(1602,105561236963381),(1604,139102986395829),(1607,136903493492905),(1608,12482723893),(1617,18777536198219978401174215792364224537),(1624,69218936178212807294337126),(1625,100063074656281),(1628,8375637053915356348518),(1631,103366375415972),(1635,16711491686),(1636,12544222866021097381913),(1638,2292179711696774761222180664901661),(1639,139103053717532),(1640,119860459126838),(1642,1121524407165583400),(1643,963870937517965461),(1644,107598382910851810972770345),(1645,12581165904211053658148),(1646,1603340847951945795),(1651,959382731254734996),(1653,9150580424255361155100),(1654,13134590746069945851940),(1656,136352394838070),(1657,136351522816025),(1659,1135009372893569078),(1661,1031427680908943508),(1663,2596457951153642117196160751501372),(1669,103366375415956),(1673,2596457951153642117196160751337520),(1675,13134568226422339739683),(1677,98967321780248),(1679,119988322832710093093519364),(1683,138546787590185),(1684,7261909810680061145035885890830374),(1688,7010609527556194762855),(1690,99517815881782),(1693,74960337607111629836582952),(1696,846776247090577432),(1699,100063678636056),(1700,13134563722822712401961),(1702,8121090089),(1705,124259512262803),(1707,1049464070926041191),(1709,1116992225403764856),(1710,1031432078150107238),(1712,100617461989524),(1724,2596457951153310035264936822022185),(1726,103366240927891),(1732,990912328639078547),(1736,139104060399829),(1737,9335083931726721204393),(1739,1139538264443166822),(1748,139103523274797),(1750,871548477452536443167740338208),(1753,1139536063003795501),(1757,125906699329699),(1766,13134617770966043172905),(1767,107598567396306946577735716),(1774,963870387895713817),(1777,13134644792563942072356),(1782,954863188640956441),(1796,13614273655877617418332),(1798,104465886945443),(1799,316950433490434824910536146980),(1802,2596457946921811353640012016230425),(1804,294039359974751091526189386406822727663676),(1810,20771662155537440301522509057554415676),(1811,309519165960682791220285775897),(1819,102762421346442267177754649),(1822,819747494782476313),(1823,100066832850969),(1824,100067639099417),(1826,136351657132057),(1828,13134590743870720876589),(1830,8560190063046580011140),(1845,93091900251240875354857492),(1846,102763306790159455309299732),(1854,1135043460841013357),(1858,7516626985),(1863,107599010140682712871411717),(1872,869287090616336409),(1873,1139547059462307960),(1889,118761685704851),(1890,9150400301162933714972),(1894,9150400305012298367096),(1901,113643749955258444944179241),(1903,7084364968756828586048),(1909,13134644787066249257001),(1916,6715430087282637553718),(1924,815244452360765464),(1932,316946805938140662435688980505),(1934,16643530793),(1939,968374536876777616),(1940,851279839268012056),(1941,13134568225872583958569),(1952,846786653429897554816791683091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c3d28d1f1039 0x103c20884d7095e 0xd9c5fc88a51c1e 0x15d41d687250522) (w 0x6741a685e311fe 0xdf435388b31206 0x6ac19180510e9a 0x179c32382db003e)) (q (w 0x174133806b0556 0x22c04684b70b4a 0x3b0c10680c51e12 0x151406581ab05b6) (w 0x1bc02881590166 0x9c099832311f6 0xe4400f801d0056 0x8043c54027806a))) (q (q (w 0x7c01c802680a3 0x622013c0350722 0x1ae013830708ae 0x88403584570851) (w 0x62037c027003a 0x77402e8c39013a 0x1fdc58d853f1e4e 0x8340248209166e)) (q (w 0x23ec0f382db1ac2 0xcd403740b3866a 0x1c45040b7806a 0x1840d18d61075a) (w 0x6ac3a684d50442 0xac483865d11f6 0x2244e08a5e800f 0x1d343c988db0092)))) (q (q (q (w 0xbf409183928193 0xd4c29f855d086a 0x32e16d84d509fa 0x1c06580c904cd) (w 0x1a9c0d589070cba 0x9c03780b306fa 0x23ec48c80350056 0x1ac47e801d016e)) (q (w 0x16c03084f4800f 0x32613c8d0a80b7 0x179402486471c31 0xa3437e83931c1a) (w 0x152c02d80c9027e 0x23ec16d87c1000e 0x2cc353837d016e 0x24643a6806b11fa))) (q (q (w 0x9c01a801d0056 0xd4037834100de 0x761df8d60800f 0x1bc00383410071) (w 0xc7c4b24007806a 0x39c18f88f6804f 0x16e0008916806b 0x16c01a80e511f9)) (q (w 0x151403d406b800e 0xc1c720806a80df 0x2ce195896480f7 0x1c00283a703fd) (w 0x38f203dc07b0102 0x1ac03d80e701ca 0x5144d9406b800e 0xbc03d806b0002))))) (q (q (q (q (w 0xc8401a406b800e 0x3040b3403581ce 0x2434483845306be 0x196c0e883710656) (w 0x1ec195832280f7 0x27440ed8551012a 0x7fc14783ef0e32 0x40c0198a5104d6)) (q (w 0x259203dc249073a 0xd403d8095976e 0x1ee03580070056 0x1d84441807700bd) (w 0x36c26c84df0af6 0x229473581a50e66 0xa643e987c70ef2 0x214442d885910aa))) (q (q (w 0x75c409840b06f2 0xb3415386a70706 0xa3c4e889070e4a 0x2c0202fc0070056) (w 0xb3439288511122 0x27442f38b9507e2 0x154438e828f0ce2 0xe0c48588f700be)) (q (w 0x1c01589150646 0x17e073881300d6 0x17c03bc33701cd 0x1c741f88cd4816f) (w 0x254c147855113a2 0x256408680d504de 0xac02f80b712ce 0x1cf4073806b000e)))) (q (q (q (w 0x5140af405f81ce 0x17c035c2ef073a 0x58c02fc00700f6 0x39a03dc0070206) (w 0x1ec39e40b7804e 0x2edc4d9407b81ce 0x51422b80cb92ca 0x1c02f807b073a)) (q (w 0x196c34d812e80bf 0x36e48a807b83a6 0x39c254807b0b95 0x1ec1ad894880f7) (w 0xd6003802b006a 0x18c03dc35b1369 0x39c02f8007006a 0x6543748cda806b))) (q (q (w 0x3f44838a1b0272 0x18c0e4832280c7 0x1a7c32d85150aa2 0x9ac0e887190e2e) (w 0x4124803314a2 0xd602f802b006a 0x295c273806f1445 0x2294411885514f2)) (q (w 0x3442c783e90e66 0x39f439283731496 0x1c015829313a2 0x17c01a8a7f122e) (w 0x23cc07f85dc806b 0x1be22b803480c7 0x33c4037805b016d 0x2cc05bc06f000e)))))) (q (q (q (q (q (w 0x164c4d040e580de 0x18e29f80630b3e 0x33cc07fc2b50289 0x2dc07280071366) (w 0x1bc48b40b780de 0x41e0378cf301cb 0x402085c53f10f5 0xfcc280810b0926)) (q (w 0x85c35589fd1ac2 0xf1c18b891f042a 0x34a2080c2db000e 0xb6405686e507f6) (w 0x50c02987ff0eca 0x8943298065028e 0x1f1c15385ed04c6 0x1943b240538f72))) (q (q (w 0x8fc1a7826105b2 0x1d7445888af0e62 0x2ad40e387c700a6 0x216c42a857f0b22) (w 0x192c5808d7910a2 0x1c9408085e71dd6 0xc5c4e881fb01de 0x41c16d82af123e)) (q (w 0x39405989b3078e 0x2dc0e886a7070e 0x259450588e914fe 0xac02f803500de) (w 0x23da01ac00707ba 0x17e01a8053865a 0x344a037c23f02d5 0x346a056c72506ea)))) (q (q (q (w 0xd400388fd01fe 0x2b447f40b380be 0x23ec0a282af06c2 0x1a9c19c8749054e) (w 0x23f448a83c70cbe 0xd4003802b11ee 0x17c03d80b300be 0xd0c01a405f800e)) (q (w 0xcbc4a4407b80be 0x1ec003835b015b 0x3e201ac05f006a 0x7fc1248a1b0c8a) (w 0x37c22b812b198e 0x268a02fca571bba 0xe74073832104de 0x9246f6407b8272))) (q (q (w 0x1ee22b812b00f6 0x167c10f800900e9 0x178c052822f0cea 0x23f40368cc68013) (w 0x115c486890b120e 0x294409580df0d36 0x1ec1f4802e80db 0x1a6c22b8ddd1bda)) (q (w 0x17a052ca5101be 0x1b4052800100f6 0x31ac01b87250382 0xf0400281db13a2) (w 0x17e1ad808114a2 0x1c01a802b122e 0x1ee0ff8e4480db 0x13a40ec81170ed5))))) (q (q (q (q (w 0x19540a0840f0ec6 0x8fc11d861f02d6 0xd241a58181047a 0x22a43ed80f10f46) (w 0x1ccc411889f1156 0x1c94068858f043a 0x292a052c6a705a6 0x391415a80a500c6)) (q (w 0x282c01b836100f6 0x17c04d842911d2 0x18e04689d10442 0x8741a4859100dd) (w 0x1c943eb87d90fba 0x296766822e80df 0x8ec0d8812100fd 0x29203fc3490696))) (q (q (w 0x177c25a809d0452 0x2742cf8212813b 0x292c037830d03f6 0x1ec72282b50272) (w 0x3dc384803706c2 0xb4c036806314ae 0x31ac04681a70e4a 0xf0400281db13a2)) (q (w 0x10a44748a0b0766 0xac003805f0136 0x17e04080350442 0xfbc1f6819f06a9) (w 0x1b610586aa80c7 0x31ac0ff870b007d 0x1ee0ab890c80df 0x1ce46d8073120d)))) (q (q (q (w 0x12dc02e80090839 0x1cc78484390a96 0x92408288ff1626 0x31d40d38c6b00f6) (w 0x1ce1978cf68013 0x1cc044832f030d 0x5941b08c750012 0x1bc02f4009806e)) (q (w 0x1c01a8005078e 0xdc15a803e80df 0x110445340738e16 0x642ba849f0e6a) (w 0x1cc01a40198142 0x1c0ed83c700be 0x1ee648898080e7 0x8a42ee84670bbd))) (q (q (w 0x4ec09b846d0ade 0x5940d3870b0012 0x241a004c02b006e 0x14fc124803d01fa) (w 0x2400c85150a8a 0x1d2432b803702ca 0xf1c1e0805f006a 0x76c0d383c9000a)) (q (w 0xe1c01586a7000e 0xd4133806f00e6 0x7fc07340098102 0x31ac48c81e30642) (w 0x8841e38005136a 0x4ac5128457149a 0x246200cca7f14a2 0xfbc1ce80e70642))))))) (q (q (q (q (q (q (w 0x8844da81e30206 0x4ac5128457149a 0xd6c00c8a7f14a2 0x26d419783228033) (w 0x1c01a80090032 0x26003835b0056 0xaa00cc22715fd 0x259201ac70b039e)) (q (w 0x36a4004405f80ee 0x76c0d383f50582 0x18c038406f800e 0x1be003806f00c7) (w 0xf1c0048e3f0071 0x1bc1cf80e7000e 0xf1c07a80070012 0x24003806f073e))) (q (q (w 0x76c031406f8102 0xe40044037806e 0xfc46638e448073 0x1ec491826701ce) (w 0xe7c1d2818b071e 0x1c2c7224063806e 0xac01b839f00c6 0x24037835b0072)) (q (w 0x115c7224063800e 0x1bc1ad8037073e 0x1c00480630072 0x1aec141826a800f) (w 0x49c2df82688013 0x21cc3b2869d0cd2 0xa0c2e3887110de 0x22a432d8e8f1726)))) (q (q (q (w 0x6cc79588a7106e 0x8fc4528855113e 0x22ac3e3825d0476 0xa8c3a9858116ea) (w 0xde0e8837d0d4e 0x345c0bf82810399 0x22cc12f8283006e 0x9747958a03122a)) (q (w 0x229c3e38855106e 0xdf45ba88ab114a 0x1c2c087530d4e 0xe540e882a30722) (w 0x5dc0158311091e 0xc6c188403791ee 0x68c4528b048073 0x10c795872510aa))) (q (q (w 0x1a9c172890717c6 0x16c48b891503a2 0x123c177875309aa 0xdc003802b0072) (w 0x133201bc9190622 0x36b444386d50d12 0x23da01cc4a70a3e 0xcf41884037806e)) (q (w 0xd044b24043806e 0x18e19989470066 0xde01b8043129a 0x9b2021c31b1201) (w 0x123c02d406f81ba 0x36a2039c9010086 0xdc02180730756 0x10e66782d4806f))))) (q (q (q (q (w 0x1aec1d9843f0505 0x64c15182870102 0x24043ad803706f6 0x245400380730056) (w 0x1ce2958692806f 0x224c01b833d0575 0x253403188f7006f 0x129c21e4037806e)) (q (w 0xcbc275899e80c7 0xc544c182bb056e 0xac32b82f31306 0xdc1c882670576) (w 0x5c1524077800e 0x1dc15d853b0cae 0x27bc01580071202 0x2f7203bc03704ce))) (q (q (w 0x23614682e3046e 0x10a404ecb8502b1 0x16c0738221063a 0xa050c391001e) (w 0x179c70782970156 0xe4344890d0c76 0x20dc425896d0692 0xa841ef83e30fb6)) (q (w 0x227c45388a90d76 0x305c1598cff118e 0x1a6c3a982cd0e4a 0x22cc481836d1026) (w 0x180c4864003894e 0x2343b8851f0073 0x2a14483800313a2 0x28418e8429191e)))) (q (q (q (w 0xac01b8221000e 0xe03b805b01ce 0x196448b8b85120d 0xe01b802b0006) (w 0x18e44a883700c5 0x2360308d6102b9 0x4a2050c1ab11f9 0x2961c8871f0b02)) (q (w 0x22c0ee82e908e1 0x3142c487250412 0x740468f290092 0x29413d80c91ac2) (w 0x79c0d582db041a 0x1c2c32b83450312 0xdc015869b0006 0xe03b80070ea6))) (q (q (w 0x389445286e917f9 0x162458c401d8e6a 0xc133408b8ea6 0x10a2001c919006e) (w 0x8840738001064e 0xc01b83410666 0x3cc217400380ee 0x11941c24077840a)) (q (w 0xdc48084151306 0x39c18e80a58006 0xc9c052832900b6 0xc7407340ab814a) (w 0x42419981a88167 0x2de11084290002 0x11940c440c5868a 0x2ac05b870b018a)))))) (q (q (q (q (q (w 0xe0528003006e 0x29607381330575 0x245c04ec00f0139 0xdc1c8801f1232) (w 0x2ae15d802b000e 0x2de6a082eb05fd 0x27d441b85e1120d 0x1a7c3ad8c17114e)) (q (w 0xbe44e8816f060e 0x6240308c8f016e 0x1c01b83070156 0x29415d80030056) (w 0xe4404e81768157 0xecc7078392813b 0x6646b083e5038a 0x20dc2f089071346))) (q (q (w 0x1c9445588a70fe2 0xaac34f875b182e 0x29642218392818b 0x21d42a183b3156a) (w 0x19642f083d91946 0x24644da8a2505d6 0x2dc17c89d1018a 0x2740308c8f04f6)) (q (w 0xaac05280ab0852 0x884003802b0d3e 0x99c15d8003006e 0xb4445409d806e) (w 0x1d5434f843703ae 0xbe45d340a58cae 0x29640980a48157 0x298c5ea84551971)))) (q (q (q (w 0x278c10886750572 0xcbc1eb8c83133e 0x16044ed8021111e 0x195c3aa83910106) (w 0x14ec4eb88cb0056 0x14ec0528983002e 0xc01b89ef1202 0x2740158657000e)) (q (w 0x5541948270802f 0xe441a0871f0b02 0x2f54546402186fa 0x6ac70780890422) (w 0x23f40e28f090e4a 0x2ac1a0808d11fe 0xdf401080610652 0xcd422487550d3e))) (q (q (w 0x1c00b81350cae 0x2743858003006e 0x5e01b82670056 0xf32041c0b30575) (w 0x20c2148cc706ca 0x1c3ad802b01ce 0xdc110810d0556 0x22615d80838006)) (q (w 0xeac6a08b2900dd 0x7c021839080df 0xdc15d808900de 0x1be1a28043802e) (w 0x7c044c04b0311 0x622046c70b0722 0x1bc1d5808d0192 0x10c3858017006e))))) (q (q (q (q (w 0x2360218c8500df 0x18040e28cbf0311 0x179c641888f1656 0x1a7c480853b0e16) (w 0x7e204ec6570eaa 0x267c6858cbf1652 0x1c015809d065e 0x24040218003006e)) (q (w 0x2344c183ab13d6 0x267a00bc01700de 0xd140414043865e 0x20e133803680df) (w 0x2e14046c1b90851 0x333204ec0370442 0x29626a81590cb2 0x241c03ec07d0bc1))) (q (q (w 0x2ae3fb8b2913ea 0x241c17586e70601 0x12405b8ce700fa 0x23466386030156) (w 0xaac04e80a50722 0x88401582670d3e 0x5c0018007006e 0x1bfc5ed404980de)) (q (w 0xd04044407d8c8e 0x6c09f40898e16 0x23f441b80c90146 0x22c1948021114e) (w 0x195c1a080891232 0xc01b80830d3e 0x1d64015806f002e 0x4a200dc0070092)))) (q (q (q (w 0x16240aa40218a5a 0x12635383870e96 0x1a7c0eb802d00f9 0x334664402d8eaa) (w 0x1ea4197807680df 0x30c3fa811b0fe6 0x1bc1d880570752 0x20dc2ff8a8f055a)) (q (w 0x1df45528b2b1096 0x22540e581d9156a 0x223444c888f112e 0x14ec0c68c8300fa) (w 0x179c32b87550d3e 0x88448080778dfe 0xaec21c89d71196 0x28d454a8c448113))) (q (q (w 0x3b7c5ea80b913c6 0x84410682c7038a 0x260c0c482db0eda 0x1d5434f80110676) (w 0x14ec04486750cae 0xac04182bb1202 0x5c0018037000e 0x9640a640118036)) (q (w 0x2aa424885ff04b6 0x102c41488250f46 0x132044c5e71c6e 0x165c3c5404d81de) (w 0x30c08f81488117 0x63412b87850ede 0x1af412982551202 0xab436a86df04fa)))))))) (q (q (q (q (q (q (q (w 0x212c41b80670bfe 0x22540e587a31656 0x1f444c888f112e 0x275c46585e7121e) (w 0xac34f85370cba 0x276c25382bb0eaa 0x19740588042811b 0x240478c83910d3e)) (q (w 0xaec3f089830eaa 0xaec32e808e8087 0x223c5958042811f 0x240478c8391011e) (w 0x14dc0418755011a 0x6c15d801113b6 0xac01b8003002e 0x466d98003800e))) (q (q (w 0x1d2c2c485611dd5 0x1ca00bc6a7070e 0x75c2c180bf0de6 0xde19c810c8037) (w 0x10e353874b00f9 0x242019c03312c9 0x104c01f40738eaa 0x23604d803e8107)) (q (w 0xe946d4408f970a 0xc844d140918006 0x37b4485409b920e 0x1b2c04f8050813b) (w 0x2434216841b17e6 0xbd419080d7018e 0x1f4c1c081d70596 0x214455a804110b6)))) (q (q (q (w 0x191440985e71c92 0xb3c168878a80a3 0xbd4365809f1896 0x26ac01d8029085a) (w 0x274301805111fa 0xe040eb809b0036 0x10442d87d31056 0x204c2f38851156a)) (q (w 0x216440583f90c8a 0xfc403d401b9c92 0x12c0b9803b819e 0x23438c85150036) (w 0xac0478091021a 0x39c00183dd000e 0x10605389a68037 0x149c526860314b1))) (q (q (w 0x289408980d5094e 0x274402083f11232 0x215440588a50526 0x43434f8e4910b2) (w 0x6c073808f011a 0x6e0158003000e 0x36a41d2838f0075 0x6c086800311ee)) (q (w 0x34c201dc0e70056 0x274472083c1071a 0xec4b38b050082 0x1a7c7248855114a) (w 0x1c00d88f7021a 0x6e01580e70006 0x39c18f83370351 0x77a028c01b0077))))) (q (q (q (q (w 0x229419b89190082 0x3a1434f8e4910aa 0xac073801b00a2 0x43200dc003000e) (w 0x20c4a34041805a 0x14638583a50082 0x1d5403b80630151 0x21c47d810d0d3e)) (q (w 0x14402088c1130a 0x1bfc0158647000e 0x2652020c0030036 0x10419c808700e6) (w 0x10600d802b000e 0xfa016c02d006d 0x7444c089470436 0x1d2c02180490522))) (q (q (w 0x10401680871332 0x6c38586470dfe 0x6e00180070056 0x355a016c0031b66) (w 0x29e438b87190a9e 0xfd40d081da806f 0x1461ce804187da 0x2744031c3c10109)) (q (w 0x76c0cd83ee80f7 0xe7402882c318d6 0x2ad40e580cc80a3 0x7444f8e0f1106) (w 0xdc4640872505a6 0x1c1c322869f0bce 0x20e0288032803b 0x92435e84cd0071)))) (q (q (q (w 0xab436a827d0ba2 0x212c253800f00ce 0x229c4548907106e 0x2c142c48b850a2a) (w 0x22cc48c8719014e 0x191434f89171206 0x25b40908654801f 0x52c15682f10ec6)) (q (w 0x20dc0e581d90406 0x229c7078ab50f46 0x1c94169889f1156 0x10a43a78b050b12) (w 0x179c50588e914fe 0xe60c686450d3e 0x72446880a70039 0x7632285830112))) (q (q (w 0x2162f688610d95 0x3ac014809f0115 0x3dc216877b010a 0x179c4768a2514b2) (w 0x21616987070c8a 0x129426288550761 0xa5c45288d11436 0x2c142aa87251c2a)) (q (w 0x9243018085014e 0x191434f85e7003a 0x761698707170a 0x216507855513e5) (w 0x221411580e11ac1 0xf1c0698e0d123e 0x21e4da81c9149a 0x52c2ff806f0761)))))) (q (q (q (q (q (w 0x2ad43d1882310aa 0x229446884a50396 0x3854707889f1156 0x2c142c485550e4a) (w 0x21400e8087014e 0x1c5c38c8b850a2a 0xd841c489d10072 0x634322869f0bce)) (q (w 0x1be0418033001e 0x7404385551345 0x1c645c28515010a 0x3c1b780390e2e) (w 0x1bc0a280330106 0x3e086803300f6 0x21544e888a50785 0x1a7c0538eeb0526))) (q (q (w 0x9aa00ec9151232 0xcac00e4037806e 0x3c1ce814502a2 0x1c001801b005a) (w 0xac4582401d8056 0x7242a782488073 0x29fc38b87191aae 0xdc00e80391232)) (q (w 0x6c016800f0442 0x3e01580070006 0x289403c832f097d 0x1841038a4d067e) (w 0x1f444781c5060a 0x24644b3853b1906 0xe743aa869f05de 0x862c08020803b)))) (q (q (q (w 0x18456c8f090609 0xe7447b80211216 0xc37f832f006f 0x191c003810d0eaa) (w 0x86c4e240398056 0xc14010815f00c2 0x992037c39d05de 0x71401c806f0042)) (q (w 0xdc29d80430522 0x1a7c37f8647003a 0x6c016810d0eaa 0x1c007802b0006) (w 0x1dbc0b88346803b 0x274c35e825112ee 0x1b5436f827d164a 0x2eac6d68257055a))) (q (q (w 0x1f6c425883700ce 0x225c44a81c50396 0x1f42538029111a 0x14ec0c680771906) (w 0x179c4768919141e 0xa63aa869f0c8e 0x8c41a482510841 0x189c30f8309030a)) (q (w 0x10ac39282d30406 0x1e4286897d11fa 0x30409681c50396 0x20dc70c8de3055a) (w 0x1f6c55a87a310aa 0x240c4598907098e 0x22ac45288a711ee 0x14dc38f8a8d113e))))) (q (q (q (q (w 0xe1c2c485150a76 0x740148049160a 0x1c086869f0eaa 0x6c2f3800307ba) (w 0x1bfc0158647005a 0x14ec039401d801e 0x68a014c91914f6 0x14b445289151902)) (q (w 0x3bac02188550a76 0x74417780290e96 0xdc00b8028806f 0x6c016800f003a) (w 0x1cea007c0070056 0x3a8447b401799d6 0x3c001808d198e 0x1cac00b401b81ce))) (q (q (w 0x7619b8918802f 0xc7c35d831311f9 0x29c3928d13066e 0x1a7c153865b003a) (w 0x6c04883691d0a 0xc015800701ce 0x2de200ec00303be 0xc00d80e706b6)) (q (w 0xb601d801a8053 0x242c2538be3120d 0x29c2c480db17f2 0xa9c32d83371232) (w 0xa40168e850d3e 0x39c00d801d0702 0x6e00780070056 0x76385835b007d)))) (q (q (q (w 0xa014c34311f5 0x6e00d801d803a 0x20c00140118022 0x331c53f402d8036) (w 0x242452b40378e9e 0xe652589170a46 0x10c45c4804d08b5 0x12ec24f8a57080e)) (q (w 0x209c57a819509d2 0x6342c480d10a5e 0xc3201dce271446 0xa22021c2d300fe) (w 0x1c43b386bb0bd2 0x170402183b3076a 0x295c38480f70af2 0xe244e889090e4a))) (q (q (w 0xa7c0c885d7157a 0x19d401d8a4b0072 0x1f6c3be88231096 0x22944548a230faa) (w 0x634713889f1156 0x245c1c38589160a 0x282c474842914fe 0xcc01b869f198e)) (q (w 0x1c015810d005a 0x4400d800f0006 0xde1e38392805b 0xe600180510035) (w 0xdc01dc29d1231 0x8438188fc8087 0x2424486403d807a 0x126611832f142e))))))) (q (q (q (q (q (q (w 0x1244d589091351 0x53c48340499846 0x268a026c703065e 0x12402688fd1c4e) (w 0x2c144528ad5007a 0xdc0038043070e 0xe4001800f0036 0x43434f802d006a)) (q (w 0x4343aa802b0022 0x25a01cc02d000e 0xf1c42a83050fd2 0x8644a488a50182) (w 0x1b94381895b1252 0x8422685cd0dc2 0x1d2c00684d50b02 0x8540f4403d8a76))) (q (q (w 0xf1c48f8d0b197e 0xf44ac810f1292 0x1a9c086803511ee 0xb401c800d12ce) (w 0xc003802b0022 0x29ea006c01b001e 0xb600d80031b66 0xe61ce81451965)) (q (w 0x10ec1fd86e31e81 0x345c66c840d0f0a 0x15e442a86071a92 0x20b442284a1114a) (w 0x63417b8e150e6a 0x295401c83870b12 0x2bec28a86431442 0x1c6438b80a717c6)))) (q (q (q (w 0xb43538a7904d6 0xc00388e5122a 0x340e8801b001e 0x3534006402d8056) (w 0x1734228402d805a 0x14dc52f83870b12 0x1d2c32f86a703a2 0x247c31880708073)) (q (w 0x1c5c19589b5078e 0xc0088a7f1232 0xf6006801b001e 0x1a42e387fd0f05) (w 0x215412e8e8f0476 0x22ac45285e90f8e 0x1c94640830f0f8a 0x129411189d106e2))) (q (q (w 0x2efc15682830012 0x9242c0815310ee 0x74400d800f0006 0x34153865b0d3e) (w 0x1c01e874f0056 0xd946894009805a 0x1844b783710e4a 0x6c00183dd0012)) (q (w 0x34153865b0d3e 0xf4003874f0056 0xc241dc4009805a 0x15ac02a85bf044a) (w 0x90c0928cc90696 0x1eec39887e500ae 0x21bc43987f90f02 0x1ba437785c710e2))))) (q (q (q (q (w 0x181c68b828100ca 0x98c66e8dcf19da 0x1f1c42a828304ba 0x12b425287790fb6) (w 0x22943d98877094e 0x2fe408e889f1156 0x162458289891822 0xf43a78009070e)) (q (w 0x3c00183dd000e 0xac32d869f03a2 0x26006802d054e 0x349a01ec32d1369) (w 0x46004800d0022 0xc196806b0035 0x11fa021c009001a 0x181c14080650042))) (q (q (w 0x9741318dcd19da 0x229425287c710aa 0xe45fc83fd1156 0x7441c38589160a) (w 0x1d54153865b0d3e 0xb400480110086 0xac007801b001a 0x331c01f4009800e)) (q (w 0x3471f88f6801b 0x36225835b01ce 0x88418f8e3d11f9 0x39c006800306b6) (w 0x356a006c01d0006 0x79c1f38bab0062 0x34d2007c0010066 0x25241f383af0062)))) (q (q (q (w 0x3fc0078023065e 0x26ca007c0090006 0x6e02d80118656 0xc00480ff0002) (w 0x3fc6a3401d801e 0x2400e800f0006 0x3e007801d0686 0x11200ec3c71c19)) (q (w 0xf040ed80930132 0xaf415a855707ea 0xc4b3802d83ce 0xc6004800d001e) (w 0x453f80ff0079 0x3400780310006 0xaf447b400f8012 0x24001802f0082))) (q (q (w 0x1d2c2968024805f 0x4c2012c5890cbe 0xc61c582e3009e 0x8448580610abd) (w 0xbbc196815f0356 0x1a6c02d865f0e96 0xc015802f122a 0x1c0078009001a)) (q (w 0xa2c594812c805f 0xad400388f70e3e 0xc006800900b6 0xf638180a08073) (w 0xf4023837312f9 0x43401c88f703ce 0x1d2c015800307ba 0x1624004800d00b6)))))) (q (q (q (q (q (w 0xe60078007005e 0x21542718a091665 0x1b9439688a51046 0x863a580210dc2) (w 0xb2456c854910f9 0x145429b871f120e 0xc0a020c05b056a 0x6bc48581c5025a)) (q (w 0x107c48a869b004a 0x106447f83c105ba 0x223c5528b2b1572 0x22cc01e80411db6) (w 0x162401c865f1206 0x1c02d874b005e 0x3415a802b001e 0xca012c0030012))) (q (q (w 0xc004800d005a 0x862c08020805f 0x219c00e832f02bd 0x256414580dd01c6) (w 0x1843f7401d85de 0x43434d8021003a 0x2415a802b006a 0x34012802f0a76)) (q (w 0x760038003001e 0x1bfc4e28373008d 0xcbc4d480370062 0x162429d874b12b2) (w 0x34d2010c10d062a 0xbf4018c0e9065e 0x8456c87e7060a 0x1c015802f003a)))) (q (q (q (w 0x2400682b5001e 0xcac003c0250006 0x9fc200400f804a 0xf1c16d8317015e) (w 0x400789b30abe 0xd0c0018009001a 0x34ea000c025000e 0xe745948ec51afa)) (q (w 0x934436400392ca 0xe7c4d48ad91df2 0xd0c6a340078912 0x3624c85de8013) (w 0xbf418280310259 0x3e56c87e70a92 0x3a003c0071291 0x108c122400f856a))) (q (q (w 0x17c433781ef0c36 0x391400780ad0002 0xc040368e4c801f 0x2e740f78d5b164e) (w 0x3c07389650cde 0x24007c0010be2 0x3e1c2800f0022 0xb84180401191f6)) (q (w 0x3934105812d10fa 0x17c43378b9d03de 0x40f78b270002 0x3c47e891700a6) (w 0x118426e400f8022 0xd6c00740118002 0x741a28982803b 0x7bc000402181ce))))) (q (q (q (q (w 0xae3568000804b 0x2017c1e50001 0x186c000403183c2 0xd65ce80008067) (w 0x201bcbd90001 0x33ec00040399b26 0x1062138000807b 0x2021cb070001)) (q (w 0x36ec00040459746 0x12602c8000808f 0x2027c6610001 0x2b9400040519aba) (w 0x156658800080a7 0x202bc66d0001 0x365c0004059987a 0x1865cb800080b7))) (q (q (w 0x2032c5f10001 0x2b44000406794ee 0x1ae337800080d3 0x2036c1f10001) (w 0x23e4000406f918a 0x1ce604800080e3 0x203bc3bd0001 0x1e9c000407996ba)) (q (w 0x1f60fb800080f7 0x203fc4dd0001 0x7ac000408385f6 0x21e05a8000810b) (w 0x2044c1f50001 0x7cc000408b849e 0x23e1228000811b 0xb14000c78f0001)))) (q (q (q (w 0x22e02b808b00fa 0x22e045807f1125 0x22c4f68f1d0851 0x3c010801d060e) (w 0xccc4f6400f80de 0x16bc007401d922e 0x22e05d81368043 0x251a010c72b0041)) (q (w 0x8401d40298052 0x4e6c880128077 0xcbc1c28009000d 0x622003c4d5007e) (w 0x16bc00388fb0046 0x2d6c0bd808a800f 0x1c01d40098102 0x29fc1cf8ea2800f))) (q (q (w 0x8c19389ec8047 0x1c48b89b301ce 0x11403040238042 0x1ac01a84c9058a) (w 0x4c03c403b80ca 0x4e035805b00ce 0x2200bc3a5002d 0x4c0398045117e)) (q (w 0x17c03580350076 0x8c177801d002e 0x1940038a7f122e 0x2003c02109aa) (w 0xbac4c1400180e2 0x5426481c300e6 0x4e04482408013 0x1f8400380110e79))))))))) (q (q (q (q (q (w 0xd6c00e4011801e 0x3e0078011000e 0x46044808719e5 0x1c04480010051) (w 0x540158008802b 0x3c02580650022 0xac0fe4009800e 0x70c02280008023)) (q (w 0x3c032800901ce 0xd6c0094001800e 0x3c02580010666 0x1a2000c06f000e) (w 0x18e402c4007841e 0x2603280570862 0x142007c02500cd 0x94170804307fe))) (q (q (w 0x1ac01c8489007a 0x6ec0034013873e 0xb8402183fe800f 0x5601b803d008e) (w 0xffc03e804d04d5 0x208c04682df05c2 0x1cd452e88a51042 0x1a3416b874b0b12)) (q (w 0x3c20380010e3e 0xcc00a839d06c2 0x5e0358065004a 0x33dc47e874b1075) (w 0xe7400b89a9136a 0x1a3438f8407002a 0x18c012800f0066 0xfc000806500d6)))) (q (q (q (w 0x5e1a88032802b 0x255a00ac0150229 0x45200eccd1065a 0x5601f80150026) (w 0x861a281bf1305 0x39b200ac0150311 0x14bc06888a51046 0x1c941b989170e66)) (q (w 0xcc4e8868d080e 0x18c012800f0006 0x194110806b007e 0x545258a7f0b02) (w 0x5406c80038002 0x5a43518e088047 0x5400d89648053 0x2f40de80528037))) (q (q (w 0x403283c1050a 0x240178016806b 0x2602b806500aa 0x1c945d280c105fd) (w 0xe7401a89d101f6 0x29e43a7807d1ab6 0x29fc00d800914ae 0x5452580030046)) (q (w 0x24c448b40178002 0x295c25e8517002e 0x29e43a786a30012 0x8c00d80011496) (w 0x2600a8a7f0006 0x5a435180c1088d 0x133c53c80770e9e 0xb741e086fd017a))))) (q (q (q (q (w 0x292c295858100ca 0x1f3c4e883610002 0xa433384a70e4a 0x245118a790e9e) (w 0xc4b280230036 0x545258a7f0b02 0x7c48b40038002 0x292c001800993da)) (q (w 0x27b2001c0150002 0x400989170466 0x25401f8003002a 0x260a001c0151366) (w 0x23c01640158f0e 0x1940128033090e 0x62400bc00f00d6 0x1cea00dc115007e))) (q (q (w 0x10200fc2e7074a 0x17407640238062 0x1ca014c06d00ea 0x12423784d11b12) (w 0xa401182ed0b2a 0x20400281db18d6 0x1c02d89fd0526 0x20c000806500d6)) (q (w 0xac11c4005803e 0x6c00280f4803f 0x72010c0210006 0x4e009839b003e) (w 0xb7464485950021 0x19416f81748023 0x354c03d401d804a 0x2a8c1ea800c803f)))) (q (q (q (w 0x1f400585950102 0x92c00e801f07fe 0x14401580070022 0x1940428025001e) (w 0xc00d80210026 0x6c010801304ea 0x5c06540078006 0x292c0048007007e)) (q (w 0x9a005c0070002 0x1c07389b3000a 0x26cc0da80030016 0x640044005800e) (w 0x1c525800b000a 0xd6c001c0010006 0xe443f08014800b 0x335a003c001000a))) (q (q (w 0x84403f804f00a6 0xd6c449400b85b6 0xe00180070016 0xc52580050011) (w 0x225806f0002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h63 h76 h111 h117 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4090,Z932,Z932⟩,(R u101 (R u65 Z1698 65) 101),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z320 71),Z3832,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z4166 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1933 101),(R Z2695 u120 120)⟩,⟨⟨(R Z541 u76 76),(R Z3945 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,(R (R Z1338 u92 92) u122 122),Z2193,(R u57 Z3002 57)⟩,⟨⟨Z759,Z4018,Z759,Z759⟩,Z1517,Z2341,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z4110 u120 120),Z970,Z970⟩,Z1754,Z2594⟩,⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1191,Z2022,Z2767⟩,⟨⟨Z602,Z3962,Z602,Z602⟩,(R u28 Z1397 28),Z2229,(R u57 Z3110 57)⟩,⟨⟨Z798,Z4037,Z798,Z798⟩,Z1540,Z2367,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u5 5),(R Z4131 u63 63),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1830,(R Z2646 u123 123)⟩,⟨⟨Z440,Z3903,Z440,Z440⟩,Z1222,(R u57 Z2074 57),(R Z2832 u63 63)⟩,⟨⟨Z654,Z3978,Z654,Z654⟩,(R u28 Z1413 28),Z2251,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z853 65),Z4054,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1583,Z2389,Z3528⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3787,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1101,(R Z4149 u120 120),Z1101,Z1101⟩,Z1870,Z2663⟩,⟨⟨Z476,Z3927,Z476,Z476⟩,(R u121 Z1271 121),(R Z2138 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z700,Z3994,Z700,Z700⟩,Z1500,(R u37 Z2284 37),Z3318⟩,⟨⟨Z894,Z4070,Z894,Z894⟩,(R u28 Z1613 28),(R (R Z2486 u111 111) u128 128),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,(R Z4096 u120 120),Z945,Z945⟩,Z1724,Z2568⟩,⟨⟨(R u71 Z331 71),Z3840,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1165 71),(R u101 Z1938 101),(R u37 Z2716 37)⟩,⟨⟨(R u28 Z549 28),(R Z3949 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1346 28),Z2205,(R u57 Z3015 57)⟩,⟨⟨Z765,Z4022,Z765,Z765⟩,Z1527,Z2345,Z3382⟩⟩,⟨⟨⟨Z61,Z3715,Z61,Z61⟩,⟨Z999,Z4114,Z999,Z999⟩,Z1761,Z2619⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,Z2029,Z2772⟩,⟨⟨(R Z621 u5 5),Z3966,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1401 28),Z2233,(R u57 Z3124 57)⟩,⟨⟨(R Z806 u76 76),Z4041,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1544,Z2371,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3761,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z4136 u120 120),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z1843,Z2650⟩,⟨⟨Z447,Z3908,Z447,Z447⟩,(R Z1233 u120 120),(R u121 Z2096 121),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z673,Z3982,Z673,Z673⟩,Z1469,Z2257,Z3275⟩,⟨⟨Z868,Z4058,Z868,Z868⟩,Z1588,Z2435,Z3551⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3803,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1107,Z4153,Z1107,Z1107⟩,(R u37 (R Z1888 u5 5) 37),Z2667⟩,⟨⟨Z486,Z3933,Z486,Z486⟩,(R u121 Z1279 121),(R Z2143 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z719 7),(R Z3998 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1505,(R u37 Z2294 37),Z3324⟩,⟨⟨Z902,Z4074,Z902,Z902⟩,Z1640,(R u57 Z2493 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4100,Z952,Z952⟩,Z1732,Z2580⟩,⟨⟨(R u71 Z361 71),Z3860,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),Z2755⟩,⟨⟨(R u28 Z558 28),(R Z3954 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1384,(R Z2220 u123 123),(R u28 Z3072 28)⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,Z1531,Z2349,Z3401⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1018 u92 92),Z4120,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1799,Z2627⟩,⟨⟨(R u65 Z418 65),Z3889,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1201,Z2034,Z2799⟩,⟨⟨Z631,Z3970,Z631,Z631⟩,(R u28 Z1405 28),Z2237,(R Z3181 u58 58)⟩,⟨⟨(R u1 Z823 1),(R Z4046 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1551,Z2375,Z3508⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,⟨Z1077,Z4140,Z1077,Z1077⟩,Z1855,Z2654⟩,⟨⟨Z453,Z3915,Z453,Z453⟩,(R u57 Z1245 57),(R u121 Z2109 121),Z2873⟩,⟨⟨Z680,Z3986,Z680,Z680⟩,Z1475,Z2266,Z3279⟩,⟨⟨Z877,Z4062,Z877,Z877⟩,Z1597,Z2456,Z3569⟩⟩,⟨⟨⟨Z290,Z3821,Z290,Z290⟩,⟨Z1124,(R Z4157 u63 63),Z1124,Z1124⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2681⟩,⟨⟨Z496,(R Z3937 u63 63),Z496,Z496⟩,(R u28 Z1302 28),Z2156,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z725 7),Z4004,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1509,(R u101 Z2320 101),Z3331⟩,⟨⟨Z906,(R Z4078 u63 63),Z906,Z906⟩,(R Z1656 u128 128),(R u121 Z2516 121),Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z964,Z4105,Z964,Z964⟩,Z1749,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3864,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u101 (R u71 Z1988 71) 101),Z2762⟩,⟨⟨(R u28 Z565 28),(R Z3958 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,(R (R Z1391 u92 92) u123 123),Z2225,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,Z1535,Z2361,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z4127,Z1023,Z1023⟩,Z1818,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z428 65),Z3898,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1210,(R Z2060 u120 120),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z647 u69 69),Z3974,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u28 Z1409 28),Z2241,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z845 65),Z4050,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1578 u63 63),Z2379,Z3515⟩⟩,⟨⟨⟨Z179,Z3782,Z179,Z179⟩,⟨Z1094,Z4145,Z1094,Z1094⟩,Z1866,Z2659⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,(R u57 Z1254 57),Z2124,Z2882⟩,⟨⟨Z691,Z3990,Z691,Z691⟩,(R Z1496 u125 125),(R Z2274 u76 76),Z3283⟩,⟨⟨Z883,Z4066,Z883,Z883⟩,Z1604,Z2474,Z3575⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3828,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z4162 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u37 Z1910 37),Z2688⟩,⟨⟨Z531,(R Z3941 u76 76),Z531,Z531⟩,Z1322,(R Z2168 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z742 71),Z4014,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1513,Z2333,Z3337⟩,⟨⟨Z913,Z4085,Z913,Z913⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z4091,Z935,Z935⟩,(R u101 (R u65 Z1703 65) 101),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4167 u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1934 101),(R Z2696 u120 120)⟩,⟨⟨(R Z543 u76 76),(R Z3946 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,(R Z1339 u122 122),Z2194,(R u57 Z3003 57)⟩,⟨⟨Z761,Z4019,Z761,Z761⟩,Z1518,Z2342,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,Z4111,Z977,Z977⟩,Z1755,Z2615⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,Z2023,Z2768⟩,⟨⟨Z605,Z3963,Z605,Z605⟩,(R u28 Z1398 28),Z2230,(R u57 Z3111 57)⟩,⟨⟨Z799,Z4038,Z799,Z799⟩,Z1541,Z2368,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u5 5),Z4132,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1831,Z2647⟩,⟨⟨Z441,Z3904,Z441,Z441⟩,Z1225,(R u57 Z2076 57),Z2850⟩,⟨⟨Z661,(R Z3979 u63 63),Z661,Z661⟩,(R u28 Z1414 28),Z2252,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z859,Z4055,Z859,Z859⟩,Z1584,Z2395,Z3530⟩⟩,⟨⟨⟨Z261,Z3789,Z261,Z261⟩,⟨Z1102,Z4150,Z1102,Z1102⟩,(R u37 Z1873 37),Z2664⟩,⟨⟨Z483,Z3928,Z483,Z483⟩,(R u121 Z1274 121),(R Z2140 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z701,(R Z3995 u120 120),Z701,Z701⟩,Z1502,(R u37 Z2285 37),Z3319⟩,⟨⟨Z895,Z4071,Z895,Z895⟩,(R u28 Z1623 28),(R Z2487 u128 128),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z4097,Z947,Z947⟩,Z1726,Z2571⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3854,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u101 Z1939 101),Z2722⟩,⟨⟨Z551,(R Z3951 u76 76),Z551,Z551⟩,(R u28 Z1349 28),Z2211,Z3052⟩,⟨⟨Z770,Z4023,Z770,Z770⟩,Z1528,Z2346,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z4115,Z1000,Z1000⟩,Z1765,Z2621⟩,⟨⟨(R u1 Z405 1),Z3879,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1197,Z2030,Z2773⟩,⟨⟨(R Z625 u5 5),Z3967,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1402 28),Z2234,Z3158⟩,⟨⟨(R Z809 u76 76),Z4042,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1545,Z2372,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z4137,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z1844,Z2651⟩,⟨⟨Z450,Z3909,Z450,Z450⟩,(R u57 Z1239 57),(R u121 Z2100 121),Z2861⟩,⟨⟨Z675,Z3983,Z675,Z675⟩,Z1470,Z2260,Z3276⟩,⟨⟨Z871,Z4059,Z871,Z871⟩,Z1589,Z2437,Z3563⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3805,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1109,(R Z4154 u120 120),Z1109,Z1109⟩,(R u101 Z1890 101),Z2675⟩,⟨⟨(R Z487 u76 76),Z3934,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u121 Z1280 121),Z2144,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z720 7),Z4000,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1506,Z2299,Z3325⟩,⟨⟨Z903,(R Z4075 u120 120),Z903,Z903⟩,(R Z1653 u92 92),(R u57 Z2497 57),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R Z4101 u63 63),Z954,Z954⟩,Z1734,Z2583⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),Z2757⟩,⟨⟨(R u28 Z560 28),(R Z3955 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,(R Z1388 u92 92),(R (R Z2222 u111 111) u123 123),(R Z3073 u58 58)⟩,⟨⟨Z774,Z4028,Z774,Z774⟩,Z1532,Z2356,Z3410⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1020 u92 92),Z4122,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1813,Z2632⟩,⟨⟨(R u65 Z421 65),(R Z3895 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1202,Z2048,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z635,Z3971,Z635,Z635⟩,(R u28 Z1406 28),Z2238,(R Z3183 u58 58)⟩,⟨⟨Z833,Z4047,Z833,Z833⟩,Z1553,Z2376,Z3509⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,⟨Z1087,Z4141,Z1087,Z1087⟩,Z1858,Z2655⟩,⟨⟨Z455,Z3916,Z455,Z455⟩,(R u57 Z1248 57),Z2112,Z2875⟩,⟨⟨Z681,Z3987,Z681,Z681⟩,Z1487,(R Z2271 u76 76),Z3280⟩,⟨⟨Z879,Z4063,Z879,Z879⟩,Z1598,Z2458,Z3570⟩⟩,⟨⟨⟨Z293,Z3825,Z293,Z293⟩,⟨Z1126,(R Z4158 u120 120),Z1126,Z1126⟩,(R u37 Z1906 37),Z2682⟩,⟨⟨Z497,(R Z3938 u63 63),Z497,Z497⟩,Z1305,(R Z2164 u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z733 71),Z4006,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1510,(R (R Z2325 u111 111) u125 125),Z3333⟩,⟨⟨Z907,Z4079,Z907,Z907⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2523 121),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,Z4106,Z966,Z966⟩,Z1751,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3866,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,(R u101 (R u71 Z1997 71) 101),Z2764⟩,⟨⟨Z568,(R (R Z3959 u63 63) u76 76),Z568,Z568⟩,(R (R Z1392 u92 92) u123 123),Z2226,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z787,(R Z4033 u63 63),Z787,Z787⟩,Z1537,Z2362,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z4128,Z1025,Z1025⟩,Z1819,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z430 65),Z3899,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1213,Z2064,Z2806⟩,⟨⟨(R Z649 u69 69),Z3975,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u28 Z1410 28),Z2242,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z847 65),Z4051,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1580,Z2381,Z3519⟩⟩,⟨⟨⟨Z183,Z3783,Z183,Z183⟩,⟨Z1095,(R Z4146 u63 63),Z1095,Z1095⟩,Z1867,Z2660⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,(R u121 Z1265 121),Z2126,Z2883⟩,⟨⟨Z692,Z3991,Z692,Z692⟩,(R Z1497 u125 125),Z2276,Z3284⟩,⟨⟨Z884,Z4067,Z884,Z884⟩,Z1605,(R (R Z2482 u111 111) u128 128),Z3589⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z4163 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 Z1912 37),Z2689⟩,⟨⟨Z535,(R Z3942 u76 76),Z535,Z535⟩,Z1331,(R Z2169 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z745 71),Z4015,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1514,Z2335,Z3338⟩,⟨⟨Z917,Z4086,Z917,Z917⟩,(R u37 (R u1 Z1677 1) 37),Z2548,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z4092,Z938,Z938⟩,(R u101 (R u65 Z1704 65) 101),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),(R u101 Z1936 101),(R u37 Z2712 37)⟩,⟨⟨(R Z544 u76 76),(R Z3947 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,(R (R Z1340 u92 92) u122 122),Z2195,(R u57 Z3013 57)⟩,⟨⟨Z762,Z4020,Z762,Z762⟩,Z1519,Z2343,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z4112,Z993,Z993⟩,Z1758,Z2616⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,Z1194,Z2025,Z2770⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,(R u28 Z1399 28),Z2231,(R u57 Z3112 57)⟩,⟨⟨Z800,Z4039,Z800,Z800⟩,Z1542,Z2369,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z4133,Z1051,Z1051⟩,Z1839,Z2648⟩,⟨⟨Z444,Z3906,Z444,Z444⟩,(R Z1231 u120 120),(R u57 Z2080 57),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z667,Z3980,Z667,Z667⟩,Z1447,Z2254,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z864,Z4056,Z864,Z864⟩,Z1585,(R Z2406 u63 63),Z3531⟩⟩,⟨⟨⟨Z264,Z3791,Z264,Z264⟩,⟨Z1103,Z4151,Z1103,Z1103⟩,(R u37 Z1879 37),Z2665⟩,⟨⟨Z484,(R Z3931 u120 120),Z484,Z484⟩,(R u121 Z1276 121),(R Z2141 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z702,Z3996,Z702,Z702⟩,Z1503,(R u37 Z2290 37),Z3321⟩,⟨⟨Z899,Z4072,Z899,Z899⟩,Z1630,Z2488,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z4098,Z948,Z948⟩,Z1728,Z2577⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,(R u71 Z1169 71),(R u101 Z1940 101),Z2753⟩,⟨⟨(R u28 Z552 28),(R Z3952 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1367,(R (R Z2217 u111 111) u123 123),(R u28 Z3061 28)⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1529,Z2347,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z4116,Z1009,Z1009⟩,Z1773,Z2624⟩,⟨⟨Z410,Z3881,Z410,Z410⟩,Z1198,Z2031,Z2796⟩,⟨⟨Z626,Z3968,Z626,Z626⟩,(R u28 Z1403 28),Z2235,(R Z3179 u58 58)⟩,⟨⟨Z811,Z4043,Z811,Z811⟩,Z1546,Z2373,Z3501⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R (R Z1075 u69 69) u117 117),Z4138,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z1852,Z2652⟩,⟨⟨Z451,Z3910,Z451,Z451⟩,(R u57 Z1242 57),(R u121 Z2102 121),Z2862⟩,⟨⟨Z678,Z3984,Z678,Z678⟩,Z1471,Z2261,Z3277⟩,⟨⟨Z873,Z4060,Z873,Z873⟩,Z1591,Z2446,Z3566⟩⟩,⟨⟨⟨Z285,Z3818,Z285,Z285⟩,⟨Z1115,Z4155,Z1115,Z1115⟩,(R u101 Z1891 101),Z2676⟩,⟨⟨(R Z488 u76 76),Z3935,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1282,Z2145,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z722 7),Z4001,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1507,(R u101 Z2307 101),Z3327⟩,⟨⟨Z904,Z4076,Z904,Z904⟩,(R (R Z1654 u92 92) u128 128),(R u57 Z2499 57),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z4102 u63 63),Z958,Z958⟩,Z1735,Z2586⟩,⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),Z2758⟩,⟨⟨(R u28 Z563 28),(R (R Z3956 u76 76) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1389 u92 92) u123 123),Z2223,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z775,(R Z4030 u120 120),Z775,Z775⟩,Z1533,Z2358,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1021 u92 92),(R Z4124 u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1814,Z2633⟩,⟨⟨(R u65 Z422 65),(R Z3896 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1203,Z2052,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z644,Z3972,Z644,Z644⟩,(R u28 Z1407 28),Z2239,(R Z3184 u58 58)⟩,⟨⟨(R u65 Z840 65),Z4048,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1564,Z2377,Z3510⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,⟨Z1088,(R Z4143 u120 120),Z1088,Z1088⟩,Z1859,Z2657⟩,⟨⟨Z456,Z3919,Z456,Z456⟩,(R u57 Z1251 57),Z2117,Z2880⟩,⟨⟨Z682,Z3988,Z682,Z682⟩,Z1490,(R Z2272 u76 76),Z3281⟩,⟨⟨Z880,(R Z4064 u63 63),Z880,Z880⟩,Z1600,Z2460,Z3572⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3826,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1127,Z4160,Z1127,Z1127⟩,(R u37 Z1907 37),Z2683⟩,⟨⟨Z500,(R Z3939 u76 76),Z500,Z500⟩,(R Z1313 u58 58),(R Z2166 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z736 71),Z4008,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1511,Z2329,Z3335⟩,⟨⟨Z908,Z4080,Z908,Z908⟩,(R (R Z1658 u92 92) u128 128),(R u121 Z2529 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,Z4107,Z968,Z968⟩,Z1752,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3868,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1186,(R u101 (R u71 Z2000 71) 101),Z2765⟩,⟨⟨Z599,Z3960,Z599,Z599⟩,(R u28 Z1395 28),Z2227,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z788,Z4034,Z788,Z788⟩,Z1538,Z2365,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,Z4129,Z1028,Z1028⟩,Z1825,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z431 65),Z3900,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1219,(R u57 Z2067 57),Z2807⟩,⟨⟨(R Z651 u69 69),(R Z3976 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1411 28),Z2243,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z849 65),Z4052,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1581,Z2383,Z3524⟩⟩,⟨⟨⟨Z186,Z3784,Z186,Z186⟩,⟨Z1098,Z4147,Z1098,Z1098⟩,Z1868,Z2661⟩,⟨⟨Z472,Z3923,Z472,Z472⟩,(R u121 Z1268 121),Z2128,Z2884⟩,⟨⟨Z694,Z3992,Z694,Z694⟩,(R Z1498 u125 125),(R u37 Z2278 37),(R Z3289 u63 63)⟩,⟨⟨Z891,Z4068,Z891,Z891⟩,Z1606,(R (R Z2484 u111 111) u128 128),Z3591⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4164 u63 63) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1931,Z2693⟩,⟨⟨Z538,(R Z3943 u76 76),Z538,Z538⟩,(R (R Z1336 u92 92) u122 122),Z2170,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z748 71),(R Z4016 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1515,Z2336,Z3339⟩,⟨⟨Z921,Z4087,Z921,Z921⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z4093,Z940,Z940⟩,Z1712,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z330 71),Z3839,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R u101 Z1937 101),(R u37 Z2714 37)⟩,⟨⟨Z548,(R Z3948 u76 76),Z548,Z548⟩,Z1341,Z2200,(R u57 Z3014 57)⟩,⟨⟨Z764,Z4021,Z764,Z764⟩,Z1520,Z2344,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R Z4113 u63 63),Z997,Z997⟩,Z1760,Z2618⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,Z1195,Z2028,Z2771⟩,⟨⟨Z618,Z3965,Z618,Z618⟩,(R u28 Z1400 28),Z2232,(R u57 Z3123 57)⟩,⟨⟨Z804,Z4040,Z804,Z804⟩,Z1543,Z2370,Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z4134,Z1054,Z1054⟩,Z1842,Z2649⟩,⟨⟨Z446,Z3907,Z446,Z446⟩,(R Z1232 u120 120),(R u121 Z2093 121),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z670,Z3981,Z670,Z670⟩,Z1468,Z2255,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z865,Z4057,Z865,Z865⟩,Z1586,(R Z2408 u63 63),Z3534⟩⟩,⟨⟨⟨Z267,Z3801,Z267,Z267⟩,⟨Z1105,(R Z4152 u63 63),Z1105,Z1105⟩,(R u37 Z1880 37),Z2666⟩,⟨⟨Z485,(R Z3932 u120 120),Z485,Z485⟩,(R u121 Z1277 121),(R Z2142 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z704,Z3997,Z704,Z704⟩,Z1504,(R u37 Z2291 37),Z3322⟩,⟨⟨Z901,Z4073,Z901,Z901⟩,Z1634,(R u57 Z2490 57),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z4099,Z950,Z950⟩,Z1729,Z2579⟩,⟨⟨(R u7 Z338 7),Z3859,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),Z1957,Z2754⟩,⟨⟨(R u28 Z554 28),(R Z3953 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1379,(R (R Z2219 u111 111) u123 123),(R u28 Z3071 28)⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1530,Z2348,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1017 u92 92),Z4118,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1787,Z2626⟩,⟨⟨(R u65 Z415 65),Z3888,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1200,Z2033,Z2797⟩,⟨⟨Z628,Z3969,Z628,Z628⟩,(R u28 Z1404 28),Z2236,(R Z3180 u58 58)⟩,⟨⟨(R u1 Z821 1),Z4044,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1550,Z2374,Z3506⟩⟩,⟨⟨⟨Z156,Z3764,Z156,Z156⟩,⟨Z1076,(R Z4139 u63 63),Z1076,Z1076⟩,Z1854,Z2653⟩,⟨⟨Z452,Z3914,Z452,Z452⟩,(R u57 Z1244 57),(R u121 Z2106 121),Z2865⟩,⟨⟨Z679,Z3985,Z679,Z679⟩,Z1472,Z2263,Z3278⟩,⟨⟨Z875,(R Z4061 u120 120),Z875,Z875⟩,Z1592,Z2450,Z3568⟩⟩,⟨⟨⟨Z287,Z3820,Z287,Z287⟩,⟨Z1123,Z4156,Z1123,Z1123⟩,(R u101 Z1898 101),Z2677⟩,⟨⟨Z493,Z3936,Z493,Z493⟩,Z1288,Z2147,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z723 7),Z4002,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1508,(R u101 Z2311 101),Z3328⟩,⟨⟨Z905,Z4077,Z905,Z905⟩,(R (R Z1655 u92 92) u128 128),(R u57 Z2503 57),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3675,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z961,Z4103,Z961,Z961⟩,Z1737,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1177,(R u37 (R u7 Z1974 7) 37),Z2760⟩,⟨⟨Z564,(R Z3957 u76 76),Z564,Z564⟩,(R (R Z1390 u92 92) u123 123),Z2224,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z776,Z4031,Z776,Z776⟩,Z1534,Z2359,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1022 u92 92),Z4126,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1817,Z2636⟩,⟨⟨(R u65 Z424 65),Z3897,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1209,Z2055,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R Z646 u69 69),Z3973,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u28 Z1408 28),Z2240,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z843 65),(R Z4049 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1565,Z2378,Z3514⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,⟨Z1091,Z4144,Z1091,Z1091⟩,Z1865,Z2658⟩,⟨⟨Z457,Z3920,Z457,Z457⟩,(R u57 Z1253 57),Z2119,Z2881⟩,⟨⟨Z686,Z3989,Z686,Z686⟩,(R Z1495 u125 125),(R Z2273 u76 76),Z3282⟩,⟨⟨Z882,Z4065,Z882,Z882⟩,Z1603,Z2461,Z3574⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3827,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1128,(R Z4161 u63 63),Z1128,Z1128⟩,(R u37 Z1909 37),Z2687⟩,⟨⟨Z503,(R Z3940 u76 76),Z503,Z503⟩,Z1320,(R Z2167 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z739 71),Z4010,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1512,Z2332,Z3336⟩,⟨⟨Z910,Z4083,Z910,Z910⟩,(R u37 (R u1 Z1666 1) 37),(R Z2537 u117 117),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z4108,Z969,Z969⟩,Z1753,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1189,Z2011,Z2766⟩,⟨⟨Z600,Z3961,Z600,Z600⟩,(R u28 Z1396 28),Z2228,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z794,Z4035,Z794,Z794⟩,Z1539,Z2366,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z4130 u63 63),Z1032,Z1032⟩,Z1829,(R Z2645 u123 123)⟩,⟨⟨Z436,Z3902,Z436,Z436⟩,Z1220,(R u57 Z2070 57),Z2813⟩,⟨⟨Z652,Z3977,Z652,Z652⟩,(R u28 Z1412 28),Z2250,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z851 65),Z4053,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1582,Z2386,Z3525⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3786,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1100,Z4148,Z1100,Z1100⟩,Z1869,Z2662⟩,⟨⟨Z473,Z3926,Z473,Z473⟩,(R u121 Z1270 121),Z2130,Z2885⟩,⟨⟨Z699,Z3993,Z699,Z699⟩,(R Z1499 u125 125),(R u37 Z2281 37),Z3317⟩,⟨⟨Z892,Z4069,Z892,Z892⟩,(R u28 Z1611 28),(R (R Z2485 u111 111) u128 128),Z3593⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3831,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z1141 7),Z4165,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 Z1932 101),(R Z2694 u120 120)⟩,⟨⟨(R Z540 u76 76),(R Z3944 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R Z1337 u92 92) u122 122),Z2191,(R u57 Z3001 57)⟩,⟨⟨Z758,Z4017,Z758,Z758⟩,Z1516,Z2339,Z3352⟩,⟨⟨Z924,Z4089,Z924,Z924⟩,(R u101 (R u65 Z1692 65) 101),(R Z2562 u58 58),Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
