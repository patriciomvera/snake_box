import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s1959321 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659287601196) (lf 155653) (lf 155653)) (lf 532527) (lf 6376087579) (lf 114852565098911132447113276)) (node (node (lf 663569) (lf 139654889193596) (lf 663569) (lf 663569)) (lf 69823350956091) (lf 140202699612375) (lf 3277083)) (node (lf 18143888187405) (lf 99135754527527676485861384) (lf 7047258185) (lf 3162463)) (node (lf 12013854883) (lf 14295916691) (lf 974899) (lf 14227767303))) (node (node (node (lf 872488965) (lf 15301640256) (lf 872488965) (lf 872488965)) (lf 12550824099) (lf 68725718605909) (lf 141304358756543)) (node (lf 14161240211) (lf 139650796044446) (lf 9445746396616225063072) (lf 3309867)) (node (lf 8117414157133615890572) (lf 1794253) (lf 16040943843) (lf 3506533)) (node (lf 1368103) (lf 119311307530437) (lf 1859763) (lf 548888))) (node (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (lf 94902964506261946789871642) (lf 121510733455517) (lf 3285391)) (node (lf 954848892909928580) (lf 55530505183301) (lf 107598678076773038304280644) (lf 3350935)) (node (lf 14966579351) (lf 14027432133) (lf 139104127639725) (lf 3539315)) (node (lf 58827831861283) (lf 103367511432038939215151126) (lf 16577781975) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311901) (lf 1826911) (lf 3293455)) (node (lf 10330573015638421438472) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 87046201075363972919820304) (lf 1958095) (lf 1076488969238724782) (lf 3473791)) (node (lf 8707709974640019669132) (lf 53332287332425) (lf 8255266875) (lf 13422362664)))) (node (node (node (node (lf 9518817198302440767492) (lf 138550008840236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 532525) (lf 16846135515) (lf 1153060609606910172)) (node (lf 14027071633) (lf 4228341807) (lf 1843297) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 128107668906183) (lf 15638257893) (lf 3318163)) (node (lf 1351717) (lf 8043744303020015894674) (lf 811091) (lf 15033491552))) (node (node (node (lf 9463472261) (lf 13422362691) (lf 9463472261) (lf 9463472261)) (lf 1466517) (lf 53332555767837) (lf 9445881521099197104318)) (node (lf 46730922074131) (lf 4362592289) (lf 6778806307) (lf 3424567)) (node (lf 6375596059) (lf 1925339) (lf 1941613) (lf 3424615)) (node (lf 6912548903) (lf 117112149942421) (lf 8389566549) (lf 14227767320))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 9224227824150620029098) (lf 123709890928797) (lf 3482023)) (node (lf 5838675991) (lf 55531042086981) (lf 107598678076771388835266596) (lf 3506497)) (node (lf 18144022470681) (lf 15906480325) (lf 139104127393965) (lf 3219847)) (node (lf 102815948431523) (lf 8191327264458147414166) (lf 2105577) (lf 116558702215196))) (node (node (node (lf 647185) (lf 126458199326806) (lf 647185) (lf 647185)) (lf 12685107357) (lf 53332690001951) (lf 3277077)) (node (lf 50031738724379) (lf 127008023060679) (lf 131407277777095) (lf 3375445)) (node (lf 123156108132508) (lf 53331750363153) (lf 909417) (lf 1105944)) (node (lf 909359) (lf 123709622509781) (lf 16980598971) (lf 14362001448)))) (node (node (node (node (lf 1597573) (lf 548928) (lf 1597573) (lf 1597573)) (lf 532497) (lf 14967070875) (lf 1153060608667254972)) (node (lf 1812111379) (lf 69823216705567) (lf 12986944727638820388896) (lf 3227943)) (node (lf 86322065875085) (lf 8560262138234951729288) (lf 128108541542600) (lf 3473761)) (node (lf 55528088969221) (lf 51132995510293) (lf 2056439) (lf 16912449543))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 103366039732372) (lf 68725718556749) (lf 141304359002337)) (node (lf 10182728842672787832836) (lf 680003) (lf 15504023779) (lf 3359035)) (node (lf 86441664369572614550798358) (lf 6241787981) (lf 8389501029) (lf 3391851)) (node (lf 127005338427555) (lf 121510330671253) (lf 1040503) (lf 15435874328))) (node (node (node (lf 40134926082057) (lf 15033172047) (lf 40134926082057) (lf 40134926082057)) (lf 1548349) (lf 139103053717709) (lf 3178761)) (node (lf 86871553228934) (lf 117111478853765) (lf 1062977070778040516) (lf 3227975)) (node (lf 18143888220177) (lf 15906480269) (lf 7449960551) (lf 3441021)) (node (lf 1417261) (lf 9076798001593970114710) (lf 2056315) (lf 126454307012636))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 139100906021021) (lf 69825364418591) (lf 3375385)) (node (lf 102814874558611) (lf 1646665) (lf 9076843046387410583718) (lf 3490133)) (node (lf 2617548835) (lf 1008921229322191048) (lf 974965) (lf 1105960)) (node (lf 11745452199) (lf 14564384969) (lf 16846250171) (lf 16912449576)))) (node (node (node (node (lf 1597587) (lf 1695808) (lf 1597587) (lf 1597587)) (lf 417811) (lf 1810525) (lf 14093884496544902529086)) (node (lf 10403094675) (lf 140200551866543) (lf 8302034753247350751392) (lf 3408169)) (node (lf 6936696433977169445004) (lf 745551) (lf 16040960235) (lf 3375461)) (node (lf 11611185285) (lf 102762974726248130400632852) (lf 2056419) (lf 10469212184))) (node (node (node (lf 188423) (lf 15301640259) (lf 188423) (lf 188423)) (lf 1396180759832051734) (lf 123709890978005) (lf 3195139)) (node (lf 10537312389) (lf 1728707) (lf 15504007331) (lf 3244349)) (node (lf 10671579287) (lf 7315497029) (lf 68726792429645) (lf 3506545)) (node (lf 1400875) (lf 990909030104334484) (lf 2023655) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 17046683727) (lf 1155085) (lf 1155085)) (lf 33539064438813) (lf 9298167940976811344076) (lf 3162383)) (node (lf 18143619751945) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 3424585)) (node (lf 35736342700049) (lf 909391) (lf 8523735087) (lf 3359103)) (node (lf 130303739076749) (lf 48934106603545) (lf 8389615675) (lf 12482723880))) (node (node (node (lf 5435957261) (lf 138553766936676) (lf 5435957261) (lf 5435957261)) (lf 139100905906333) (lf 123710025195735) (lf 3490073)) (node (lf 981871590655615122) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3424599)) (node (lf 11208532131) (lf 6107603027) (lf 958515) (lf 1597575)) (node (lf 16040452263) (lf 15101272265) (lf 14020088513050675347548) (lf 11543273516))))) (node (node (node (node (node (lf 286725) (lf 123156845821996) (lf 286725) (lf 286725)) (lf 4362444841) (lf 8255135771) (lf 14020088509751603462204)) (node (lf 10805715085) (lf 4362592303) (lf 8265145767599913156766) (lf 3326235)) (node (lf 33537319477269) (lf 128106595147973) (lf 7047258153) (lf 3211615)) (node (lf 15235080355) (lf 14698602707) (lf 1007715) (lf 14362001415))) (node (node (node (lf 2483101701) (lf 15435874368) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 68725718605853) (lf 9445881521099734106334)) (node (lf 7748434236364146507923) (lf 139650795946142) (lf 1859683) (lf 3326251)) (node (lf 6375612447) (lf 1925325) (lf 16040943787) (lf 3539301)) (node (lf 2751782947) (lf 119311307530389) (lf 1728691) (lf 1597464))) (node (node (node (lf 1368199) (lf 17047249022) (lf 1368199) (lf 1368199)) (lf 94905178124558541550665770) (lf 139103053766813) (lf 3326211)) (node (lf 1237015) (lf 55531042054213) (lf 107598678076773038304280612) (lf 3375425)) (node (lf 14966841503) (lf 14832771277) (lf 139104127590605) (lf 3252619)) (node (lf 10994736874783114616866) (lf 103367511405016791359471638) (lf 2105591) (lf 109961632350236))) (node (node (node (lf 95118293049477) (lf 139652204838996) (lf 95118293049477) (lf 95118293049477)) (lf 11658900734477227884572) (lf 53332690034775) (lf 3326223)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 123705863954589) (lf 1712209) (lf 1144045712696787118) (lf 3506559)) (node (lf 1062952877763625100) (lf 53332287332377) (lf 17114833147) (lf 647208)))) (node (node (node (node (lf 1106053) (lf 12482773050) (lf 1106053) (lf 1106053)) (lf 4362412049) (lf 14832853147) (lf 1153060609606910140)) (node (lf 936836693155217544) (lf 4228341791) (lf 12986944728738600517712) (lf 3522847)) (node (lf 85837127663781805736280076) (lf 8560262142083443769540) (lf 128108608659657) (lf 3375457)) (node (lf 24741763391523) (lf 1744981) (lf 811059) (lf 15301640199))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (lf 1548453) (lf 68725987057741) (lf 9445881518900173848766)) (node (lf 15944596496389) (lf 1441187619047702560) (lf 7181492323) (lf 3473719)) (node (lf 4228112407) (lf 1053962173398220994) (lf 7315742821) (lf 3457383)) (node (lf 3154436131) (lf 121510599237829) (lf 7852564565) (lf 14362001432))) (node (node (node (lf 40133852209157) (lf 125357748158536) (lf 40133852209157) (lf 40133852209157)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3514795)) (node (lf 5838659603) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3522881)) (node (lf 35736342749209) (lf 13758931085) (lf 1135037413930598604) (lf 3375485)) (node (lf 129204227498147) (lf 9076798002144061571222) (lf 2105561) (lf 117658213859356))) (node (node (node (lf 647199) (lf 138552827412566) (lf 647199) (lf 647199)) (lf 16980091067) (lf 69825498701855) (lf 3211543)) (node (lf 10404368998033204142098) (lf 7896134315035445444742) (lf 131407143526599) (lf 3391829)) (node (lf 123156108132496) (lf 5436416017) (lf 909393) (lf 10469212167)) (node (lf 3154468903) (lf 119311441764553) (lf 17114816747) (lf 15033172008)))) (node (node (node (node (lf 1204359) (lf 1597504) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 14698569883) (lf 2089087)) (node (lf 1812127763) (lf 8523341871) (lf 141302345490653) (lf 3260711)) (node (lf 88521223348365) (lf 8560262142083443769480) (lf 7315742763) (lf 3490145)) (node (lf 11611185315) (lf 64327672045589) (lf 2023651) (lf 16912539772))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 4228177943) (lf 51132995575837) (lf 17249067233)) (node (lf 10537312403) (lf 811075) (lf 15772459235) (lf 3391803)) (node (lf 10805829787) (lf 7315529805) (lf 7315693645) (lf 3285391)) (node (lf 95668720124038) (lf 990910679573217476) (lf 974951) (lf 16912449560))) (node (node (node (lf 79791760605864921497911300) (lf 15301640271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35738222026797) (lf 121510330736797) (lf 3227913)) (node (lf 117657878806662) (lf 125907571875973) (lf 1062977070778040484) (lf 3342663)) (node (lf 35736342732825) (lf 663631) (lf 8523735147) (lf 3473789)) (node (lf 95119232770189) (lf 1777753) (lf 8523849851) (lf 138548935098396))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 12684992669) (lf 105784551419033653416149022) (lf 3408153)) (node (lf 120407060603027) (lf 44535120453701) (lf 9076870067985174806694) (lf 3539285)) (node (lf 2886000675) (lf 941365585509941392) (lf 1007733) (lf 11543085063)) (node (lf 12819226795) (lf 123709622493385) (lf 16846119099) (lf 17046683688)))) (node (node (node (node (lf 1597603) (lf 14227767360) (lf 1597603) (lf 1597603)) (lf 1532083) (lf 53332555817045) (lf 14093884496544902398014)) (node (lf 12013707411) (lf 140200551866527) (lf 9445746397716005191840) (lf 3424553)) (node (lf 8117414157133615939732) (lf 876623) (lf 15906726115) (lf 3391845)) (node (lf 15369347237) (lf 102762974708232082422267924) (lf 2056403) (lf 327704))) (node (node (node (lf 319495) (lf 15302418532) (lf 319495) (lf 319495)) (lf 1396180759026647062) (lf 139103322218715) (lf 3227907)) (node (lf 117108525670533) (lf 1859779) (lf 15772442787) (lf 3277117)) (node (lf 12819095707) (lf 5167947789) (lf 68726792429613) (lf 3359091)) (node (lf 32438747504683) (lf 990910679573102740) (lf 2023639) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 117661971955796) (lf 24740957921293) (lf 24740957921293)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3211535)) (node (lf 10330573015638421454868) (lf 8412634141899923931268) (lf 1892455) (lf 3457353)) (node (lf 53328528744465) (lf 1712335) (lf 69826438324327) (lf 3383707)) (node (lf 846771849111306380) (lf 53332287348809) (lf 8523833451) (lf 524328))) (node (node (node (lf 139273) (lf 139653278580836) (lf 139273) (lf 139273)) (lf 1564735) (lf 140202833862875) (lf 3522841)) (node (lf 981886983952621714) (lf 99135754491495030974873608) (lf 7047274569) (lf 3473751)) (node (lf 11476967587) (lf 5704933395) (lf 1007735) (lf 13422878792)) (node (lf 16040583343) (lf 1008925627905638600) (lf 14020088513050675347516) (lf 109962706092076))))) (node (node (node (node (node (lf 286739) (lf 125355869110316) (lf 286739) (lf 286739)) (lf 368681) (lf 14967087323) (lf 141304224522429)) (node (lf 10805715081) (lf 4362592287) (lf 9371954918371161129118) (lf 3375389)) (node (lf 51129505521685) (lf 110514274869385) (lf 57731139051561) (lf 3277151)) (node (lf 15235113123) (lf 14430134419) (lf 1007699) (lf 14362402902))) (node (node (node (lf 4630585349) (lf 16912449600) (lf 4630585349) (lf 4630585349)) (lf 1548467) (lf 53332555767885) (lf 9445881521099734106302)) (node (lf 1220629) (lf 4362592317) (lf 6913040483) (lf 3359031)) (node (lf 2080595991) (lf 1794243) (lf 15772442795) (lf 3359079)) (node (lf 3154452519) (lf 121510330785989) (lf 1126035161941164210) (lf 13422362648))) (node (node (node (lf 1630343) (lf 13422420040) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665754) (lf 123709890928845) (lf 3350935)) (node (lf 1677910035) (lf 46734143692805) (lf 107598382910851810972958756) (lf 3408193)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 139104127590573) (lf 3449251)) (node (lf 96218878664867) (lf 103367511432038939215052822) (lf 2023657) (lf 10469629980))) (node (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 11658900736126696652828) (lf 69825498701915) (lf 3391763)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 131407277777123) (lf 3260747)) (node (lf 123705863938193) (lf 6510223437) (lf 7449976913) (lf 3539327)) (node (lf 385063) (lf 48933972287513) (lf 16980599019) (lf 1695784)))) (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (lf 532521) (lf 14967070931) (lf 1153060609606779068)) (node (lf 1204243) (lf 8523341883) (lf 12986944728738600517664) (lf 3178785)) (node (lf 85837127663780156267462668) (lf 7969930299079227113608) (lf 15638257865) (lf 3408225)) (node (lf 55528088969251) (lf 51132995624981) (lf 679987) (lf 15301927012))) (node (node (node (lf 10000375941) (lf 1597519) (lf 10000375941) (lf 10000375941)) (lf 1548437) (lf 53332555702301) (lf 9408965512754617893054)) (node (lf 46731190542357) (lf 565315) (lf 6913024035) (lf 3506487)) (node (lf 6375596055) (lf 1679437) (lf 8389501035) (lf 3506535)) (node (lf 6912598055) (lf 121510599237781) (lf 8523800679) (lf 15033171992))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 9224218816401005428890) (lf 123709890863261) (lf 3547567)) (node (lf 5838725143) (lf 117111747322053) (lf 130307766132963) (lf 3547567)) (node (lf 53328528793625) (lf 15906611405) (lf 1067481769849749676) (lf 3391869)) (node (lf 129205167038635) (lf 9076770979996205891734) (lf 1908953) (lf 123155772080156))) (node (node (node (lf 647215) (lf 139652339056726) (lf 647215) (lf 647215)) (lf 103916399599773) (lf 69825364451415) (lf 3277079)) (node (lf 10404369013426501148690) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 3424597)) (node (lf 123156108116112) (lf 6510223377) (lf 893009) (lf 10470088732)) (node (lf 7449468967) (lf 14564384981) (lf 17114816731) (lf 15301640232)))) (node (node (node (node (lf 1335431) (lf 13422362688) (lf 1335431) (lf 1335431)) (lf 483379) (lf 16846119067) (lf 69827243663455)) (node (lf 82814444134824463330082835) (lf 8523341855) (lf 141302345490593) (lf 3309863)) (node (lf 121506840682645) (lf 8560262142083443753096) (lf 7449960491) (lf 3514795)) (node (lf 125905692565667) (lf 102762974726248130400632900) (lf 2023635) (lf 17046683655))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1396149972701069334) (lf 68725718556701) (lf 17249050849)) (node (lf 117108525670547) (lf 1614019) (lf 15369789603) (lf 3522875)) (node (lf 10805829783) (lf 5436448781) (lf 8389501005) (lf 3375473)) (node (lf 2751782949) (lf 990910679573217428) (lf 974935) (lf 17046683672))) (node (node (node (lf 79174032212100) (lf 16912449615) (lf 79174032212100) (lf 79174032212100)) (lf 35738222026781) (lf 139103053717661) (lf 3195149)) (node (lf 117658348609670) (lf 125908377247941) (lf 1044961022799544484) (lf 3375433)) (node (lf 53328528777241) (lf 647239) (lf 8523735143) (lf 3506557)) (node (lf 130303739125925) (lf 53332287348821) (lf 8389615723) (lf 139648446742556))) (node (node (node (lf 1433759) (lf 139653010145376) (lf 1433759) (lf 1433759)) (lf 16980091053) (lf 105785658228184424664121374) (lf 3424537)) (node (lf 120409073885339) (lf 57729796874309) (lf 1908841) (lf 3359063)) (node (lf 6644097059) (lf 1728595) (lf 958563) (lf 524295)) (node (lf 16040452267) (lf 15101272277) (lf 9372081034554964132026) (lf 102266124582956)))) (node (node (node (node (lf 873787397950718084) (lf 14362001472) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 68725987057755) (lf 14093884496544365527102)) (node (lf 14161191059) (lf 105015844126878) (lf 9445746397716005126304) (lf 3457321)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 16846266603) (lf 3424613)) (node (lf 15369281669) (lf 102762974726246480931749908) (lf 2056371) (lf 11543085080))) (node (node (node (lf 581639) (lf 15436636262) (lf 581639) (lf 581639)) (lf 1396180759831953430) (lf 123709890977949) (lf 3252619)) (node (lf 14295474325) (lf 1613893) (lf 8634112179769926238370) (lf 3326269)) (node (lf 14966579355) (lf 7315628109) (lf 139104127639781) (lf 3391859)) (node (lf 32438613270563) (lf 1761367) (lf 17114783975) (lf 10469507100))) (node (node (node (lf 24740957888517) (lf 123159530176596) (lf 24740957888517) (lf 24740957888517)) (lf 35738221912093) (lf 9298167940976811278492) (lf 3244303)) (node (lf 10330573011789929414664) (lf 8412670172895966150788) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 53330676293657) (lf 1695943) (lf 69826438291503) (lf 3408255)) (node (lf 1062952877763674276) (lf 53332287348761) (lf 8523833435) (lf 548904))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 4362592315) (lf 140202833862871) (lf 3195163)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 7047274537) (lf 3490135)) (node (lf 15235063971) (lf 14430150867) (lf 974947) (lf 1105999)) (node (lf 4362461225) (lf 6376104027) (lf 14020088513050675216444) (lf 11543371820))))) (node (node (node (node (node (lf 548899) (lf 126455380754476) (lf 548899) (lf 548899)) (lf 4362444817) (lf 14832853203) (lf 139104127525053)) (node (lf 14026940553) (lf 8523358271) (lf 9371950412022486253726) (lf 3391773)) (node (lf 51131384569877) (lf 128107132035271) (lf 7047028777) (lf 3293535)) (node (lf 8338730055520019054755) (lf 14698569875) (lf 1007667) (lf 15033171975))) (node (node (node (lf 4630683653) (lf 17046683712) (lf 4630683653) (lf 4630683653)) (lf 1466533) (lf 68725987057749) (lf 9445881521099733975230)) (node (lf 15944596496403) (lf 35738356260897) (lf 7181475939) (lf 3408183)) (node (lf 4228112411) (lf 1925315) (lf 9224444023324234498218) (lf 3408231)) (node (lf 56628003282983) (lf 121510330785941) (lf 8389566565) (lf 647192))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 94905178124557991190806554) (lf 139103322218709) (lf 3449251)) (node (lf 2080579607) (lf 55530236715013) (lf 107598678058756990325784612) (lf 3440961)) (node (lf 1318945) (lf 14832738501) (lf 130307497500845) (lf 3187075)) (node (lf 102816082665643) (lf 9076798002144061571270) (lf 2023641) (lf 13892812828))) (node (node (node (lf 918820095555379332) (lf 125358687682646) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685107373) (lf 69825498701911) (lf 3195157)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 128108608643271) (lf 3342667)) (node (lf 88521290514576) (lf 6510223433) (lf 909421) (lf 196615)) (node (lf 516143) (lf 53332287234073) (lf 16980599003) (lf 14227767336)))) (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (lf 335889) (lf 16846151899) (lf 1139548160517701820)) (node (lf 1543675923) (lf 69823216705583) (lf 12986944728738332016672) (lf 3391779)) (node (lf 85837127663781805736230924) (lf 8560226109437932765320) (lf 15638241481) (lf 3440993)) (node (lf 55528357437477) (lf 46734814781461) (lf 111830139851395718072385586) (lf 15436144742))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 1351829) (lf 68725987057693) (lf 17249067261)) (node (lf 46730922074117) (lf 581699) (lf 7181459491) (lf 3522871)) (node (lf 6375858207) (lf 5436448837) (lf 68726792478821) (lf 3539303)) (node (lf 88859811084653856798556166) (lf 119311307415701) (lf 8523800663) (lf 15301640216))) (node (node (node (lf 40133852274697) (lf 14362001487) (lf 40133852274697) (lf 40133852274697)) (lf 9224227823600260169882) (lf 139103322218653) (lf 3383707)) (node (lf 84023517438318590189256710) (lf 125908377215173) (lf 130307766132933) (lf 3211591)) (node (lf 53330676293663) (lf 14832738445) (lf 1957999) (lf 3416479)) (node (lf 1053937981860438178) (lf 9076798002144061472918) (lf 140753999036632) (lf 125354795368476))) (node (node (node (lf 9961593105864873607174) (lf 125359358771296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 139100906021037) (lf 52232909938719) (lf 3326231)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 9076870068535266394278) (lf 3473749)) (node (lf 1335331) (lf 123709085524113) (lf 1657385143260479568) (lf 327687)) (node (lf 7449600047) (lf 15101272279) (lf 17114816699) (lf 15435874344)))) (node (node (node (node (lf 1335443) (lf 647232) (lf 1335443) (lf 1335443)) (lf 417827) (lf 9224371956933029675162) (lf 14093884496544902529118)) (node (lf 10134659219) (lf 96114251527134608856825886) (lf 9445746397716005191888) (lf 3375401)) (node (lf 121506572181645) (lf 647245) (lf 109412288176133265261609002) (lf 3539297)) (node (lf 15369281699) (lf 102762089264516544363790356) (lf 2023603) (lf 17046757502))) (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (lf 1396180759832051750) (lf 68725718491165) (lf 141304291885280)) (node (lf 14295408787) (lf 1630403) (lf 15772475619) (lf 3195197)) (node (lf 12819112095) (lf 6241755205) (lf 8389500973) (lf 3482023)) (node (lf 10920940888539839889416) (lf 972894631594852500) (lf 2089207) (lf 10469310492))) (node (node (node (lf 109960357789828) (lf 16913129596) (lf 109960357789828) (lf 109960357789828)) (lf 68723839311931) (lf 139103053652125) (lf 3326221)) (node (lf 18143619768329) (lf 125908377182341) (lf 1062975421309026468) (lf 3408201)) (node (lf 53330676293661) (lf 778319) (lf 7449927727) (lf 3539325)) (node (lf 130303739125901) (lf 48934106603593) (lf 8389615707) (lf 11543085096))) (node (node (node (lf 927837191354318982) (lf 126459138850916) (lf 927837191354318982) (lf 927837191354318982)) (lf 16980091037) (lf 105785658223678075989245982) (lf 3473689)) (node (lf 120409073868947) (lf 44535120437257) (lf 7047274597) (lf 3408215)) (node (lf 87650737709102135901454371) (lf 5839167571) (lf 958547) (lf 1105984)) (node (lf 12819226791) (lf 14564368585) (lf 2072701) (lf 11543248940)))) (node (node (node (node (lf 1089541) (lf 15033172032) (lf 1089541) (lf 1089541)) (lf 1466515) (lf 53332555816989) (lf 14093884494345342271550)) (node (lf 10403111059) (lf 139650796044462) (lf 9445746397715736690848) (lf 3522857)) (node (lf 8117414155484147122316) (lf 1679555) (lf 15906726059) (lf 3457381)) (node (lf 1026915284114751620) (lf 102762974726248130400518164) (lf 1859795) (lf 524312))) (node (node (node (lf 1122439) (lf 16912449603) (lf 1122439) (lf 1122439)) (lf 1531963) (lf 139103053766869) (lf 3260675)) (node (lf 14295408773) (lf 46734412161093) (lf 1876069) (lf 3277119)) (node (lf 12819095703) (lf 7315496973) (lf 130307900350637) (lf 3424627)) (node (lf 58827831877675) (lf 103367511432038939215151174) (lf 17114783959) (lf 10469531676))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723839311917) (lf 9298154428528259072156) (lf 3260687)) (node (lf 10330573015638421454856) (lf 1630279) (lf 108203214782563847118798886) (lf 3539273)) (node (lf 53330676293649) (lf 1827023) (lf 140203773485287) (lf 3441023)) (node (lf 1062952877763674252) (lf 48934106505241) (lf 8523833403) (lf 1597480))) (node (node (node (lf 5436088337) (lf 139653412798566) (lf 5436088337) (lf 5436088337)) (lf 35738356244511) (lf 123710025162911) (lf 3244315)) (node (lf 18143888236565) (lf 99135754527527676485877768) (lf 57731273269289) (lf 3539287)) (node (lf 11476983971) (lf 14698586323) (lf 974931) (lf 1695879)) (node (lf 385065) (lf 6241869907) (lf 14020088513050138345532) (lf 116559775957036))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1232441c2cf0765 0x124220fc41f08c6 0x8e2216c365085a 0xa14442c3c10b1a) (w 0x137a066c0cd08d2 0xe7a0d6c1ad0aae 0x8da1cbc3970aee 0xe7e0d484df0b16)) (q (w 0x221e0b2816300ed 0x117a444c6a50471 0x1d0c371488b8652 0x2236004831d0c76) (w 0x223e03880730539 0x224621d844b0655 0x8e2449c74f0dd5 0x193436548958186))) (q (q (w 0x225e1c183d08d97 0x18ea44cc7370e3d 0x196a31dc0090c7a 0x2403786390e92) (w 0x17407380e50c7b 0x1b1a44dc10f0212 0x1d6c352489d8e8a 0x1c92450c6c3113f)) (q (w 0x1d3c3a647258eb6 0x17f4452c6c51147 0x229415548a78556 0x229e0ae88a69153) (w 0xaaa325c64b0de1 0x10bc24646f182ba 0x1bc32286629157 0x8ea456c6d30cc7)))) (q (q (q (w 0x22be2d984df0b16 0x1942458c0bd0461 0x1bc02986590e8e 0x22d639d858e9167) (w 0x1d2a45bc4350bf9 0x163c2fe873b0eb6 0x22e63a786728e77 0x1b0a45dc37d078d)) (q (w 0x8343f048bd8eb6 0x23060d484de917f 0x1692461c5750ae2 0x1d1437c48c586fe) (w 0x1aa2464c75f118f 0x232e3af86a98e8a 0x342466c4670919 0x205204fc139013e))) (q (q (w 0x17a42d24139917e 0x1ca43a2875e919f 0x234e3ad875891a3 0x1ca2357c64d0d5d) (w 0x22f43ac47298e8a 0x22f61be83cc8eb3 0x1d3446ac74f0e19 0x1c4e38a87128e9b)) (q (w 0x236624688d78d92 0xfd446dc4470769 0x237e1a4861091bb 0x1352470c4490769) (w 0x11721d0c59f0742 0x1d2437048e38652 0x2396037831d0cb6 0x1a96352875b0ce1))))) (q (q (q (q (w 0x1c2a473c4bb0b49 0x14242e748e991a6 0x1ccc34948eb8b72 0x1c763a2871c8d27) (w 0x182a476c3810145 0x235437548ef8a8a 0x23b2478c49111ab 0x1d2433e48f3816e)) (q (w 0x23d62df83ca8cfb 0x1c3a47bc3770735 0xd0416e46478c8e 0xed216ec3130622) (w 0x1d3c38d431386fe 0x1a2632686888683 0x19a38dc7150ea9 0x19e0ed81dd06a2))) (q (q (w 0x23e615a82b70621 0xb3c26a48fb803a 0x23fe39b875291fb 0x17ea480c5850bf9) (w 0xf32481c5d30a76 0x1822482c2e90b82 0xd1c30449078bc6 0x1d3c34349098692)) (q (w 0x66c2a284d28d0f 0x24360c982309217 0x7cc03b490f84ea 0x244e0e481dc9223) (w 0x24562db862f0b9d 0x1d2a48bc4270921 0x246e30d891991a6 0x244248ec2710c19)))) (q (q (q (w 0x2446125824d026e 0x1b9a48fc4670c35 0xdf41da46458c8a 0x724126492188aa) (w 0x249614688269247 0x249e23e85bf0c4d 0xa6c03b49298c62 0x97c401492b8532)) (q (w 0x18bc306492d90e6 0x24c6133824a925f 0x15ba370c6e10639 0x10841ce49338aaa) (w 0xb3c268493586f2 0x24de2c385fc89a3 0x24e62d8828d0471 0x1d44376c7450dd9))) (q (q (w 0x16042c3861a9277 0x24fe2ef8242927b 0x187630f857b0c39 0x121230fc3770781) (w 0x5b24a0c13d0822 0xe7a038c16900e2 0x16c4143855509fa 0x24142cf84f082d3)) (q (w 0x174c2fd416d85d2 0x92c208862c9287 0x251e44f874a928b 0x13524a4c37f0765) (w 0x252e25882cf0a16 0x1afe32f87330d7d 0x240a37ac75b0de9 0x246c2fd49038b4e)))))) (q (q (q (q (q (w 0x246e2ec828d0b62 0x25362d981a9046d 0x5b62dc850d02d9 0x253e283836705fd) (w 0x135244ec89d0ce9 0x2244304495185a6 0x19e2448c5990966 0xa2411b49538e2a)) (q (w 0x1940f14955834a 0xc7432086e492af 0x1b9631a88748c83 0xf944acc05101c1) (w 0x257628785ce92b7 0x5544ac495f87f2 0x2586161839692b3 0x1fca47bc2c311ed))) (q (q (w 0xf844b04963841a 0x131c2c4839a92c3 0x259e214896092cb 0x25a61f1815d01b5) (w 0x25ae16185010995 0xaaa375c8b90dd5 0x1b8c18e48b982a6 0x22e612a88b88dc7)) (q (w 0x209a4b6c3670921 0x1fcc2f1896f841a 0x25bc3f949718bc6 0x25ce056895892df) (w 0x1a6a4bac19b0461 0x1724269469b8e8a 0xd0c30849778b32 0x192434e4343868a)))) (q (q (q (w 0x1a7628685ce8c93 0x193c2da80c91111 0x3ee09e80fa8c9f 0x1ba4bcc4a509b9) (w 0x193433d465b8cb6 0x19d63a286748c9b 0x19ee2d385310bf5 0x256233cc71b0cf1)) (q (w 0xf9c4b6471b87ce 0x1c7e47f871e92b3 0x55424848ff8bf2 0x25f638f84c092f7) (w 0x25fe06485b50471 0xc024c0c93b0731 0x18f24c1c05106ce 0xe624c2c0c7018a))) (q (q (w 0x22844bf49878b0a 0x16a421383989313 0x263638784909317 0xedc4c7c5a30461) (w 0x264e2dc887e9323 0x265610d82670461 0x22864bf88a10555 0xc7249bc579126d)) (q (w 0x10bc2fe46e78dce 0x21b24ccc5d9132f 0x16cc43f499b8b6a 0x191e32386f890ff) (w 0x5541e086f9891a 0x12e42d2499d8192 0x1d0c329499f8b7a 0x26862e9861a8ca7))))) (q (q (q (q (w 0x73a4d1c7510bf1 0x11841e549a58a46 0x30c1e549a78186 0x26ae25884ec9353) (w 0xe524d6c32908b1 0x26c62fe89af8b0a 0x18a2445c3231115 0x2532314c62b0b22)) (q (w 0x10141e3462b84f6 0xddc1cc49b3880e 0x16241c784c6936b 0x1024205824a871f) (w 0x197e399865e936f 0x83c14b86bf00dd 0xba41e7429783fe 0x174c2fe46bf8b82))) (q (q (w 0xf242ca83ce9373 0x6a42aa84e28793 0x22263ad8888879f 0x1a324ddc55f0c49) (w 0x13ca4dec6590e8e 0xbcc1df49bf8a9e 0x26f403742f38916 0xe3e1c78394937b)) (q (w 0x11c6238846d11c9 0x27062f881cd0491 0x189a4c0c9810bf9 0x70a4e1c409080a) (w 0x1a8a002c0eb000a 0xc760e1831d0c8a 0x1d61508075053d 0x92214fc1cb030d)))) (q (q (q (w 0x72412442a18be2 0x1a8e3ad88b48c8b 0x1ad2358c75b0d61 0x72c0ee46b58d9a) (w 0xbf616182fc83bb 0x8ea31cc6390011 0x1ba3adc1a10192 0x3241e0465f8cbe)) (q (w 0x13b24e2c377116b 0x126a4e3c5c105d2 0x261c2fe49c988fa 0x273625284de9397) (w 0x10404f49cf8aaa 0x25061af8940813f 0x15a4d2c1f51349 0x1040694057807e))) (q (q (w 0xbb615b82ec81a7 0xbba175c2b705d5 0xd7c24142ef856e 0x121e1af84868907) (w 0x158a25ec2bb0979 0xad416d456386c2 0xe2615c838885b7 0x6ca1afc35f0909)) (q (w 0xd842b040438086 0x35602080d48367 0xdc2068c04101a1 0xd6c1b9436186b6) (w 0x15601f805486b7 0x33a16cc2b505b1 0xf417140cf8072 0xb9601e82e485c7))))))) (q (q (q (q (q (q (w 0x14a173c03d05cd 0xd5c23a4053806e 0xdce1ab847286e3 0x6ba239c35708ed) (w 0x85449c41af8076 0x11de10e890e88eb 0x5b2242c5a91269 0x16cc0d6416d87e2)) (q (w 0x158615d8890835b 0x2712448c5ab12d5 0xdc459490f87b2 0xb7647c82dc9167) (w 0x25ca47cc5f31289 0x16d4066493587c2 0x24e62d58964819b 0xa5a4a2c0391309))) (q (q (w 0xf6c1794297841a 0x226e12c889a85e7 0x22321c6430011 0x197403740098c7e) (w 0x196632c806e8c7f 0x252037c66100dd 0x1a2c09840958cca 0x5de34781768263)) (q (w 0x163a28bc7310a2d 0x1cfc2c7465d8e7a 0x163e3a0858e8cc3 0x1caa332c7370db5) (w 0x1c5436e468b8e6e 0x1b6e38a86fc8d1f 0x252359c74f0d65 0x1d3c0bb40958e9e)))) (q (q (q (w 0x145e3a7851682ef 0x1b6232ec74f0cb9 0x1d1433046d98e8a 0x1a7e366869e8cc3) (w 0x1c02098c6cd0261 0x1d1c32c46cd8e8e 0x19563a486548cb3 0x1ada333c7490ccd)) (q (w 0x1d2431c46b78e92 0x1b763a486e08c73 0x1a42368c7430da1 0x1ccc00446918e86) (w 0x1b8638487068013 0x195a037c70900dd 0x1b0433746578d82 0x1a0e36086828cdf))) (q (q (w 0x190a35ec6c10d79 0xaec00e46438d82 0xad615a801c8577 0x7218fc31f0039) (w 0xc9c00e42b98572 0xade15b801c864f 0x72192c3250039 0x20ac00e46c1905a)) (q (w 0x1c063ef801c8dfb 0x72383c8430039 0x1f0400e47099076 0x1cae41e801c8e2b) (w 0x72398c8330039 0x1e8c00e47339026 0x1cf6420801c8e6f 0xcaa00ec8370039))))) (q (q (q (q (w 0x4419540198032 0x6e00d832a8023 0xb8a195c7790655 0xabc17242e3855e) (w 0xb9e15782e685cb 0xb92171c35505c5 0xd5417342e586aa 0xbb61ae82ec85cf)) (q (w 0xbba175c35d05d5 0x11415b42ef86ba 0xd763be86c0856f 0x1bf2195c77f0655) (w 0x1dc438046c18ef6 0x1c063cb87068dfb 0x1c52383c78d0e11 0x1e3c39547098eda))) (q (q (w 0x1cae3c287308e2b 0x1cda398c7770e65 0x1e4c39e47338ed2 0x763c4801c8e6f) (w 0x1cc239ec5b5121d 0xad41dc473f8032 0x3de07b83248e83 0xc9407b82230499)) (q (w 0x168c1dc40f78be6 0x1d162cd83b68e87 0x3dc3a3c2210499 0x1fb207bc40b0be6) (w 0x88c47647498a62 0x88c11083248e9f 0x1db625985a48ed3 0xf241e585c105d9)))) (q (q (q (w 0x1dee2f984168ef3 0x3c400c85f10495 0x1dfe11189b708a6 0x1e1611189c10031) (w 0xa860e482a10035 0x1e26100852d11c9 0x18f23c6c59b0769 0x90a3c7c7e30fba)) (q (w 0x6ec3c9c2370af6 0x8da3cbc215034a 0x80c40d47a38b62 0x5b23e0c7ff0fce) (w 0x80c3ce47df8342 0x8dc2be81768fff 0x25140d1818b037a 0x1fec4068797042a))) (q (q (w 0x1440268829108a 0x19d406d80e10092 0x1b14363889f0d62 0x1fd20bbc2ab0d86) (w 0x54c0bb827d0406 0x20363ff8177815a 0x17841cc84330dcd 0x90c20185730b0a)) (q (w 0x190c4a281bb0482 0x6ee06280ad042a 0x18bc17684e70b9d 0x25c43f983cd0b4a) (w 0x1bf449f821f070a 0x16ec0dd816f037a 0x1fa4061804b009e 0x19d44bf80db01c2)))))) (q (q (q (q (q (w 0x1b1c44f86b11126 0x2b40a986c30d8a 0x1fc410a827d1172 0x1dbc3ee87e10f36) (w 0x20343eb87d90fc6 0x95412e87f4809f 0xb62027c04f0483 0x12c426a84d30692)) (q (w 0x80c3db44038a12 0x13e02784338f72 0x17862dc85bb10d1 0x13b426985190ac5) (w 0xb740bc81b10c5e 0x173c2cf83850572 0x143448282e902da 0x201c2f080470186))) (q (q (w 0x253407080db1002 0x1b1c44f867512fe 0x85413e88b90d86 0x54c10188090fea) (w 0x1fb22f0c7ff015a 0x173c4ae84f51272 0x43c21487eb0c6a 0x17602e8023004a)) (q (w 0x22cc0de81ab0f25 0x16ec103805d0376 0x36c07087e9018e 0x224c1a0867512fe) (w 0x1b1c44f86b10d0e 0x2b40a986c30d8a 0x1fc410a827d1172 0x1f8c3b787dd0f36)))) (q (q (q (w 0xbc42f087d70fb2 0x1eea027c04f0866 0x17612087b904a6 0x25342e7850d100d) (w 0x200c44f85bb0c6a 0xf8c36187fb1002 0x9f445c83e507b2 0x20243fa879d042a)) (q (w 0x8243eb41ab8406 0x10cc0d5c1ab0377 0x13e3e0805d009e 0x6f61aa88ad05cd) (w 0x62e0d1818b036d 0xd9c120c6751319 0x10a40aa871b0867 0x2b431a8815103e))) (q (q (w 0x190e31388268bc3 0x118432185b71325 0x1cf413d89710352 0x1bd44bf84750476) (w 0x3242da8215113e 0x37402888148c87 0x190e06486430ce2 0x1e4e35686db0785)) (q (w 0x1eee06e86a508e9 0x253411b87df1045 0x3840618671113e 0xa342d882150f76) (w 0x1ffe0d189448fbf 0x124415e83630629 0x2036374870b072e 0x1eec3ef80c91039))))) (q (q (q (q (w 0x68c02d889a8f77 0x8dc3cb87df821e 0x19cc44f86b10d0e 0x1ef2409c2150ce2) (w 0x18d440f425984b2 0x1fdc10287da9053 0xa243cb404f809e 0x16c17a818b1136)) (q (w 0x1c3c08783970922 0x1ac434388930c92 0x19cc33b8675113e 0x2054028871b0ce2) (w 0x2b43ba8811102e 0x207c02dc1550852 0x190c1e9881d07de 0x62e41280ad07a6))) (q (q (w 0xf4c0c585e11049 0x9ec2db86268317 0x119c4098971104e 0x5544ce80db08c2) (w 0x204440b881f0852 0xddc2da80ad0eea 0x119c4ce42f58192 0xfc417a881c8c87)) (q (w 0xf4c3de818b07f2 0x1f7c11d42f59016 0x204c44f86870512 0x32406d86710ce6) (w 0x21ac21481550b6a 0x62c1fc83f110e6 0x1e4441f8855015a 0x202c10a83d30fa6)))) (q (q (q (w 0x20741bb86428317 0x209c1f885b10c87 0x18bc3de842900b6 0xf4c0c582f51052) (w 0x16e40582591016 0x1ffa0c5c70506e5 0x80c02d4259834a 0x80c3cf405b8f82)) (q (w 0x25a202dc04f00b6 0x200c40086750192 0x22e41fc83f10d8e 0xf4c02e827d02ee) (w 0x1fdc3dc80ad0fea 0x13c3e0805b0f3a 0x124417b839680b7 0xfbc3f087eb0852))) (q (q (w 0x25fc07087e907e2 0x227c44986750e26 0x1b0c36286c70d92 0xf4c13e81531172) (w 0x1763cd80ad042a 0x16c3ec87b70fb6 0x253a027c7c1009e 0x1c2202dc05107ce)) (q (w 0x8da0bbc01b0032 0x16c410a847504b2 0x10cc49a42f5851a 0x10ce0aa842907c6) (w 0xf4c2f083f10c85 0x209c2d888290852 0x80c40046438c5e 0x1e4610188028e13)))))))) (q (q (q (q (q (q (q (w 0x1a723cbc59f078d 0x152400847c18b72 0x183430885e50bce 0xbf628282fc8fbf) (w 0x36a3fac36511c9 0x2460758091018a 0x4823ffc0c308e9 0x199433b48138172)) (q (w 0x20ae24486368cef 0x1434416c3f10b9d 0x8dc46586189067 0x20de2d881a50ab2) (w 0x56c13286b70cb5 0x124241dc155029a 0x197c320836d084a 0x186423584650aa6))) (q (q (w 0x1aa4389875f0c36 0x19dc4a7483d8d5a 0x2bc40a867781c2 0x68c31d816d0092) (w 0x208c06180c50342 0x11d411b881d05ce 0x1b4441e897f129a 0x20443ba86b90d76)) (q (w 0x20dc2d883e3102e 0x208a35cc2150bbe 0x1d7c28686190aaa 0xbd444f86a9101a) (w 0x1eec0238049009a 0x178405686430852 0x20ec35c82650bc3 0xf8c40b88110eea)))) (q (q (q (w 0x177c41b85b11052 0x99610a862f104e 0x186420085150009 0x1d7c122893f0c36) (w 0x177c35386a90d66 0x186c20080ea800b 0x1b5435888d3048a 0x6840b68815129e)) (q (w 0x208c06180c501ae 0x11d411b881d05ce 0x1b4c002897f129a 0x1bc33186810d42) (w 0x5540a6815b0cbe 0x20dc2d888170eea 0x242002c2150bbe 0x91430d81290802))) (q (q (w 0x1acc4a9875f0d02 0x1a9c35686a9107a 0x177c2d883e3042a 0x6f405786768123) (w 0x11d406383e305ea 0x5b440a820f00a2 0x207441180c30342 0x25fc4a68475046e)) (q (w 0x205c40887750122 0x8542ef88370b62 0x177c13280050bc2 0x205c1f188270b62) (w 0x16414862f1022 0x20643ef801b0e7d 0x179c30885490a82 0x35e13a80918c1a))))) (q (q (q (q (w 0x74406b80051035 0x143178924800b 0x8143fb400581ae 0x64008873081af) (w 0x1406b42658036 0x35e3178826800b 0x6da173c37b0731 0x143cf45e18092)) (q (w 0x56c0704005841a 0x11ac4724643809a 0x3ac123467788ca 0x197c35086810386) (w 0x1440541c380de 0x1b643af4005841a 0x1ace1f8895c8d43 0x6a427c84a509c1))) (q (q (w 0x1b3434646b98b66 0x134091816106e2 0x37406d873d07fa 0x224c4a986db0732) (w 0xddc1ec86a70d5a 0x1441243fd8192 0x155430c4005841a 0x16bc48f468d8b5a)) (q (w 0x106c21286e68d77 0x185c46483be8d9b 0x13c40fc85628da7 0x177c346456389da) (w 0x5c00780c08e7f 0x12c428484d28f77 0x20ee2ef86ba901b 0xf8c05684290731)))) (q (q (q (w 0x20fe37a8670907b 0xddc1f189690782 0x20ce2dd88329083 0x210e0ae81530f99) (w 0x1aea422c5190365 0x258242ac5df0502 0x1b5a44dc6731126 0x226c49a48ad8682)) (q (w 0x13b244dc0ad0852 0x5da476c2df0a9e 0x143441141778022 0x130c44884a5102a) (w 0x2064132490f89ea 0x247e13b860c84cb 0x183a49ac2811171 0x186a4b2c5e50a7a))) (q (q (w 0x106c1cc42918522 0x129c261496b86f2 0x15ac30e452b8a56 0x16b430b4973891e) (w 0xa0439f49858aaa 0x6c00c86fc931b 0x1a4c34049938022 0x5cc20080eb035e)) (q (w 0x186406280c703da 0x24fc122898d0c36 0x1ac44698475046e 0x85415586c3113e) (w 0x10062ef85b104fa 0x16c406484671081 0x145403c86768d27 0x43c216849103da)))))) (q (q (q (q (q (w 0x8dc49f861b0c32 0x1ac446986870e26 0x1b0c36286c9113e 0x95405684291172) (w 0x5741f1827d042a 0x204a216c5df0b62 0xc2c04380550052 0x6844df40298622)) (q (w 0x1a8c11b86190946 0xe6c374889f11a6 0x16c41748029057a 0x2634330875e8053) (w 0x85401487ef094a 0xa62ef85b104fa 0x145623a86a512d1 0x66c2a289770c1d))) (q (q (w 0x1d8434584dc8cc3 0x1fbc27b898d0aaa 0x16241e6890505be 0xa62d8802906ea) (w 0x1fbc409c54f09dd 0x263430c84a30342 0x227c46986a3046e 0x9f410a839b0dd2)) (q (w 0x186a351c5df0b62 0xb7c23082f90d42 0x1a8c1ba83cd0796 0x1f841b382c30a02) (w 0x14543f480c30052 0x16c41f1827d0d26 0x1e6c21687b70bbe 0xa63f1876f0fba)))) (q (q (q (w 0x640ec85e50c1d 0x1bf410f80f30462 0x48423b806500c6 0x3ce13b87e50236) (w 0x3cc2d580a50051 0x17243eb86610fda 0x9dc12985c30b96 0x57421687b70802)) (q (w 0x18bc3ed87eb0fe6 0x1f743b787e30c6a 0x1f944c940298f36 0xfbc09e848681e7) (w 0xd44250849d023a 0x17942f380f30686 0x1edc13b86110c1a 0xd0e0ae81530fd6))) (q (q (w 0x15243eb82530801 0x18342f285e701e6 0x121e3db82770c22 0x118424d842d0fd5) (w 0x22e436188d30c36 0x177c1a1848700ba 0x1dbc3f186130b62 0x9f4014879b0fba)) (q (w 0x16415e80348687 0x1faa01ac10f072e 0x11c01a84291392 0x19d44bf80e10fd2) (w 0x8b444f86871126 0x1b0c36286c70456 0x54c05688b90356 0x9dc02787b700ba))))) (q (q (q (q (w 0x25c4306825104ea 0x1f6c13e83430fe6 0x1f9c3f882150052 0x143b887d90f36) (w 0x132c16486dc800b 0x156430c40298a56 0xa4201ac5df051e 0x582027c5df08d6)) (q (w 0x9fc1554059937a 0xce41cb405d8296 0xd4c1ab848e82c3 0xae415d85a48357) (w 0x9d413b87b884ff 0xcc41978396851f 0xe401b80de8523 0xd0e25684e08663))) (q (q (w 0x1cca216c41b0919 0x6a243c0b30172 0xaaa250c19312ae 0x130a256c25502ae) (w 0xa4c32d4687831a 0x8343fb4693852a 0x9ec31246a1840a 0x24604887f68d47)) (q (w 0x21062f285e704c9 0x6c00880190e6d 0x14cc36e473790ae 0x8e2014c52b0052) (w 0x12d426b48578516 0xaee25a82ba92af 0x96611b82590471 0x16924c9c5e701e5)))) (q (q (q (w 0x150c079499d8706 0x23924b2c9650bce 0x1e2e42988390f16 0x1ff43b987f911c9) (w 0x1a1e25486868ee7 0xac615882ad0729 0x1fe621885350bf1 0x37a3fec1250489)) (q (w 0x200a41cc14d018e 0xe524dec7cd04e6 0x8544a649bf86f2 0xb2c0c889389383) (w 0x18ea4e2c3411126 0xd724e8c6e30952 0x215a4e9c0b30172 0x255242bc215018e))) (q (q (w 0x129c2604955842a 0x176412d88b693ab 0x1f44059871493af 0x1d44376839693b3) (w 0xa2c144863e93b7 0x2534465873e8513 0x229a145c215051a 0x262a453c5a9084e)) (q (w 0x1b643a849dd87c6 0x109c1b385f90602 0x232c4bf49df8b52 0xa3410a883b13c3) (w 0x14416189de9077 0x277e1f185310a06 0xf941b38155122d 0x3940a4810893c7))))))) (q (q (q (q (q (q (w 0xdb40ad891681cb 0xf644da491787c6 0x275c3a689e2936b 0x199437749e38b52) (w 0x109c4ed85f893cb 0x8c24edc5a907c6 0x257a4f3c2730166 0x27624afc5b70c66)) (q (w 0x1ab24ecc7d10172 0xfbc4e449e98db6 0x1a0c37349c98c66 0x90c122851301d6) (w 0xe52049c2450126 0x1414289c4c10b12 0x1bac06e49eb8586 0xfbc2e7439b8736))) (q (q (w 0x7e402149ed8b76 0x16e427884ed03f3 0xefc476861693df 0x23b62d786f511a6) (w 0x27c62d784670c2d 0x1d4e44c87530bf5 0x8da4f9c6750e1d 0x6a426f854f0d46)) (q (w 0x22b418049f58b66 0x277c16185830982 0xf9402885a90a62 0x1be439e48ad86ce) (w 0x167c1db46f987c6 0x18e24efc2cf09aa 0x18fa4fbc2170432 0x1862237c6e308de)))) (q (q (q (w 0x2ac07049f98b0e 0xc416d49fb8092 0x27fe1d983b513fb 0x342500c68b0d55) (w 0x269c2464a03826a 0x254e4a9871301b6 0x281617186d10dc5 0x196a503c20d1049)) (q (w 0x43c093805f0caa 0x281c3f841278212 0x281e389872c8cab 0x27a64bf89e90e79) (w 0x282611180f10495 0x22ea322c2210c89 0xaaa505c5bb07da 0xed2506c285029e))) (q (q (w 0x11843bc4a0f8b46 0x18dc47547798186 0x1f64106880a9423 0x199633287108fb3) (w 0x1c4622386350c19 0x1692509c15501b5 0x36a50ac5b70bc6 0x36a41fc3c1107e)) (q (w 0x285e0a983990dd6 0x1bda50cc1fb0365 0xddc1cc83bf1126 0x8ec35280dc9437) (w 0x20b62dd882c943b 0x1d7c1df858513e1 0x137439687290db6 0x28861f08490943f))))) (q (q (q (q (w 0x1a72511c6eb12d1 0x288234ec5b907ee 0x146450c4a2186ce 0xf042c286ba9433) (w 0x1b0c37a88d3144b 0x1322513c3dd0de2 0x16341e044c98b12 0x28a606483dd12fe)) (q (w 0x185a3fac36d0fe9 0x12dc2d24a2b8bba 0x196c35b8262945b 0x28be2ee88e48d6f) (w 0x1a3430e85db0ced 0xdf41d94a318aaa 0x28d61bb83be9467 0x123a517c5db145d))) (q (q (w 0x1d7c5124a3791ae 0x289635686a90db6 0x15ac3fa85db0c31 0x1a342c184dc8feb) (w 0x50404b80d09473 0x123a51dc3cd078e 0x624118448f86ce 0x28fe15e84c0947b)) (q (w 0x29064a182871151 0xf164d088c90789 0x273a47ac62111e9 0x15544bc49cf89ee) (w 0x122a4bcc4f70b5a 0xeca521c5f90e9a 0x27941804a458832 0x291e46989a093cb)))) (q (q (q (w 0x29262ac855311c9 0x2394525c5d50bf5 0x292a3c4c2010f12 0x160c2fc4a4b8a5a) (w 0x9040704a4d8982 0x293e20c83b48483 0x2382528c9f70475 0x9cc4c7c0bd131e)) (q (w 0x2956053863a94a7 0x37252bc42111c9 0x2bc31c4a598152 0x18cc2e74a5b8152) (w 0x1d741a084c094bb 0x298605e88e094bf 0x1864531c8cb0479 0x14bc0c6888c94cb))) (q (q (w 0x29a6202835e94cf 0x22f451d8141076a 0xdf41f685bb1416 0x186c474848c917b) (w 0x29b62c683c294d7 0x1a32537c1f70085 0x1232531c1a914c6 0x574538c3e3084e)) (q (w 0x28ec24983b494e7 0x1abc345816894eb 0x189a0b4c7650ec2 0xe143b0c0d1027e) (w 0x11f41e383c90b36 0x8ec2c584e094ef 0x1bfc37d86af0d16 0x280427046fb8b66)))))) (q (q (q (q (q (w 0xf0c2c685890476 0x3241ef82e10df6 0xb7c1e643c38b66 0x1c9411d84e10186) (w 0x50406846fb913e 0x29ee4f980de94f3 0x18f60d281a30c79 0x1bc21b8c70306e1)) (q (w 0x193406f47038eb2 0x109c48089dc94fb 0x2972480c8a31126 0xfb41da4a5d8b6e) (w 0x10643004a7f86fa 0x40c08384909503 0x129e25389d09507 0x17ea4e8c3670915))) (q (q (w 0x22c2542c5d50a5e 0x261c2fc4a8784e6 0x2a2e16889909513 0xadc02085bf112d) (w 0x2672546c3250e56 0x61a4cec5ed0b7e 0x3820f9c1f303ee 0x27fa0fbc05107ce)) (q (w 0x27fe1be83e9088e 0x287c2c185890da5 0xb842d783db08ce 0x5de3e381768da7) (w 0x26d23e3c21b1261 0x251c2fe4931886a 0x251e10a8257129a 0x1eaa46dc3e911b5)))) (q (q (q (w 0x1ea63d487ad07aa 0x1eb61f183d910c9 0x1eb442e83dd10b5 0x13dc26f47a98f52) (w 0x15543a58725094a 0x60410f873090b7 0x17e42d6885a943f 0x275e2d489d690b7)) (q (w 0x216a547c5ad139d 0x122a42dc5310ba6 0x228c38985f90ada 0x290a548c75d0ec6) (w 0x2a444f8856b0ace 0x130a521c5d308ce 0x14c4548c4a509ee 0x2dc15a4a938b4e))) (q (q (w 0x260254ac3b50766 0x97c48149818b52 0x2a5e20c860c9207 0x17a410d826b0495) (w 0x2a6e21a89809533 0x250a54ec5d90fb1 0x15cc2ff4a9f8a6e 0x1d4c54945ff8c06)) (q (w 0x1d342ff46038a62 0x1d360aa842f0922 0xb6a3a9c25b0f79 0x2a861db83b5068e) (w 0x1064260871f0bfd 0x2a8e1db83b5057a 0x26c644988a31361 0x189431181430905))))) (q (q (q (q (w 0x1bb438e8512954b 0x1d32289c6010ea2 0x1692553c3e706ce 0x9dc22d4aa98712) (w 0xca428c86090c16 0x188c0fd81b30646 0x47a555c5e30c4e 0x1242556c26d01e2)) (q (w 0x259a1b4c36902be 0x55421488f1015a 0x13ec2aa86d291e3 0x259e4f283948da7) (w 0x1832175c04505d5 0x28124b2c61112ca 0xf2a4f2c46708ca 0x27a2184c3d10612))) (q (q (w 0x10341af49e988ce 0x15043084a058286 0x5944454aaf84f2 0xbb41b7849f092e) (w 0x13fc1e1436f8366 0x222e2db896e89ff 0x2ac621c84450035 0x8c227fc1a909fd)) (q (w 0x9f44a3419f833e 0xf7450949478bb2 0x35c3064a138192 0x2ad604380549567) (w 0x23f255bc1cd0499 0x131a55cc5930a1e 0x10d450b4abb8e32 0x2af6357858e942f)))) (q (q (q (w 0xbb20cac19503b9 0x11417742ed808a 0x1ace2dd86b285df 0x279a0dec03d0379) (w 0x169c54249e7843e 0x65629f8194950b 0x1fe2330c2750cc1 0x96c4cc47f98b52)) (q (w 0xa8611082a09333 0x24023c7c76f0f1d 0xf9447849018b52 0x216e2d3885a91e3) (w 0x180a4d8c5a91361 0xd5c4f246038b4e 0x19de1ab867693cb 0x27aa250c2730941))) (q (q (w 0xd5c23849eb8b56 0x11be1ab846e88e3 0x28a21cfc5b3073d 0xec31e4a298b6a) (w 0x22162da88848c7b 0x2a22524c3591491 0x16ac0144a898b52 0x289e2338a268053)) (q (w 0x285a289c5a90a25 0x169c5514a178b52 0xdbe022836e9547 0xb923c4c2110f11) (w 0x1fc31f86d10aaa 0xd6401c848d0916 0x1aec0f7861f0256 0xe543aa871305e6))))))))) (q (q (q (q (q (q (q (q (w 0x119c1df87510dda 0xf5437a83770b5e 0x17f43a588d313e2 0x1fe21385a90ba6) (w 0x2792095c37d11b5 0x140445641ef855e 0xb962d78a26855f 0xdba179c0ad142d)) (q (w 0xd4c3fa436f80e6 0x25c421f860886a7 0x187e44585ce877f 0x204a3bdc0f50ef5) (w 0x1a9411e47f58342 0x24f44a6481381be 0x1ca4357875f115b 0x6a427c84e10e5e))) (q (q (w 0x8e246dc4a50b62 0xf5c4c046a58d4a 0x23924f2c43506ee 0x250c2fe8539083a) (w 0x1b0a4f8c5d3150a 0x21ea50bc6f1148e 0xfdc4414a27850e 0x17cc07a824a948f)) (q (w 0x1d1e2f88746957f 0x2b0644988a31511 0x37a561c4b311f9 0x2b1e0ad8ac5809a) (w 0xeca02bc02b00ad 0x25c43064ac98b9a 0x15942454acb889e 0x122e2ee84650c2e)))) (q (q (q (w 0x2712173c0a905cd 0x1da44914565815e 0x248e13680f50be6 0x9e42a285e70c1d) (w 0x238e19188e2938b 0x1e8a4d6c3231359 0x18cc40f47a3851a 0x18cc3c34acd904e)) (q (w 0x15ec2fd4acf8f2a 0xd343064ad18ae2 0x18bc2f18ad38c16 0xb4405d83b695ab) (w 0xb3422983b295af 0x2b6e29884ca95b3 0x212e28185071095 0x2b763f684f70fdd))) (q (q (w 0x2b7428184fd10ed 0x2b7e2a3801a95bb 0xf12570c193150d 0x1e6c23382e10192) (w 0x1f843f487f10fde 0x150400d43c58fd6 0x7642934ae38a92 0x4ec15181f303f6)) (q (w 0x24ac25d87470be2 0x88403280610036 0x54007892304da 0x14fc56f41f38392) (w 0x212c28087ec8a4f 0x2b7e10687ea8e8f 0xc54186850d05dd 0x2b960d4885a861b))))) (q (q (q (q (w 0x9b403281f30541 0x7ce00a800f1246 0x7240f9819303b5 0x1c7426141f384da) (w 0x8f42c082348543 0x6441658ada846b 0x216a11ec5030b4e 0x14344e34581884e)) (q (w 0x18d4227860c9247 0x115c221801a938f 0x864062823a95cf 0x29de2df8a7695d3) (w 0x78a3d1c2150f45 0x6a411a402d805a 0x1e5e3cb84f295d7 0x285a576c19b1329))) (q (q (w 0x51c0024aef850e 0x10e0bf804295e3 0xe540bfc93b0bf1 0x24ee2d482c30a62) (w 0xae240cc20d1031 0x2bce0cb819d0702 0x41e08381030919 0x8ea4e7c1a9139d)) (q (w 0x18c08f4af58c7a 0x14d42ff4af78172 0x2bee1fb89de95f3 0x7823f2c8190fc9) (w 0x8c45941118222 0x206601288b28047 0x1cda512c4671449 0x21843e984530882)))) (q (q (q (w 0x2bf628184c28e6f 0x220a57fc3830ef5 0x103c2d24b0187d6 0x2c1628687e09607) (w 0x2772583c5090fd9 0x22642604b0982fe 0xed448489fc9617 0xc41da49098766)) (q (w 0x25041e549fd8766 0x2072587c09f161b 0x16cc4114b118b6a 0x221e3f288869627) (w 0x244203bc7e500ed 0x1f942b049118fca 0x24ae3f2892a8ac3 0x1e1200dc7e50035))) (q (q (w 0x1f943bf47858fca 0x1f7e3f287de8eff 0x4200cc7e50031 0x1f9425040118fca) (w 0x7ce3f281f28943 0x149a558c7e51561 0x1f9457145278fca 0x1f963f28ae695c7)) (q (w 0x265a573c37d1601 0xb6a2b8c57b0ae2 0x183c4fe83b30a92 0xf1a4cbc27908aa) (w 0x133c3044a7994f2 0xe9426b4b018776 0x16d44344b158b3e 0x57451b82aa962f)))))) (q (q (q (q (q (w 0xaf41f38982946f 0x2c5e2d98b169307 0x225a58cc45104c9 0x18cc43948978902) (w 0x1b944404b1b8c5e 0x150407946e59636 0x5c0684b1b8886 0xdbe1b78076963b)) (q (w 0x10602080450799 0x1fba584c4271611 0xb441dd4b1f8b66 0x11442a189069643) (w 0x6400d82b49647 0xb54593c32b164b 0x6c00e42d585ae 0x22ea594c0190022))) (q (q (w 0x2ac40088019056e 0x2b62558c44507d2 0x5aa1f5c37d07d6 0x46c08f81350106) (w 0x114c220801882d7 0x2cae2288b2895b3 0x2cb612381b903b5 0xb54597c5eb0ed9)) (q (w 0x2cce51d83b69663 0x2cd6009800b0e29 0x157e2af84b709e5 0x188a558c4391561) (w 0x265a59bc5e30c62 0x16c44cd499786fa 0x2ce62d888269337 0x2ca243fc5b110fd)))) (q (q (q (w 0x1f5a594c8030a82 0x182a58dc7b71636 0x643994b3b84de 0x21d42d788648e67) (w 0x22062d8888090eb 0x18b259ec5ef1411 0x26ea59fc5ed0902 0x14fc26b49bb8bd6)) (q (w 0x2d0e01884d69683 0x2d162f585ed0035 0x1cce008801b0e65 0x28a5a3c03109a9) (w 0x2fc13f4b4981e2 0x2f44904b4b816e 0x2d362f28a2c9243 0x1232049c7fd0125))) (q (q (w 0xe3c4b0414f829e 0xe3e16183411126 0x20823fec4671469 0x119c4354a358962) (w 0x2d3e30c861d0ba6 0x1cac12f81991001 0xa9c246472b90d6 0x17a459d42a79342)) (q (w 0x1fc21382a69677 0x160c30a84de854f 0x185615c874089bf 0x10b2153c467054d) (w 0x2814125442d88ca 0x6e60dc81868e83 0xb62502c43f1631 0x1e345804b198022))))) (q (q (q (q (w 0x23de2d588f68f1b 0x2c065508033076d 0x22b25a4c3851691 0x131a456c89f11a6) (w 0x32c31e4b518596 0x100a065c2370472 0x27bc278800f02f2 0x160c58544038962)) (q (w 0x443604b0b8dde 0x233a360c5410032 0x80c4de4b538436 0x13b40bc81f8937b) (w 0x19a4058417989e2 0x6441bd80098012 0xe3c4b08395031a 0x100a0c6c2c31126))) (q (q (w 0xb6a0fcc5b90a12 0xec11a402f805e 0x26bc30c44038072 0x98445489b88cd3) (w 0x20824d7c5a91153 0x10fc5954b5583f2 0x1f603e84909657 0x24144a085a30e81)) (q (w 0x153c3cb47418d7e 0x161c49e861908c2 0x170411a82390342 0x25060cc82308f2f) (w 0xba435f80c30f2d 0x168c4d482388d7f 0x227c35f47978426 0x6445a846bf91a6)))) (q (q (q (w 0xb7401983109353 0x1e5e2cb879696a3 0x8da489c1931225 0x6a43d149f993f2) (w 0x27360d489cc96af 0x88c0788ab70031 0x15540b4861c96b3 0xbac0fc4169850e)) (q (w 0x13f426f868c96b7 0x1d7c355868b0352 0x14140c644df8d52 0x23441cf468b87c2) (w 0x155427e868d09be 0x8d410c80ce873f 0x1b9c0d2866f046e 0xd5c29785390cee))) (q (q (w 0x19be233846b08ca 0x1d44376871d13d5 0x1c341b4866f0bf2 0xa1c1f0868b0d4e) (w 0xda62d484270ba6 0x137c1cf85871299 0x3e609d80f8873f 0x137e1bb837b019d)) (q (w 0x19be5248a2f0c31 0x1cfa345c1891521 0x2582256c4ad0eb2 0x224c0c68713020e) (w 0x109c4d0875d0ec6 0x2032083c3e10b52 0x16e40bc85630a7a 0xa8a0c6c5090962))))))) (q (q (q (q (q (q (w 0x86431e407380e6 0x55c21788a88433 0x1d663ff83ca8547 0x1ffe0ab82610555) (w 0x12e4454c221119d 0x22b44d38aea91a3 0xd242a648ad913e 0x92407c824c92c3)) (q (w 0x269e2d389f081f3 0x186a4f5c74b0bf9 0xf6c4e847798ef2 0x15d426543db88ce) (w 0x50453444c5898a 0xb3c1768a0b079a 0x15d62dd8a7f076e 0x1940e980f708b1))) (q (q (w 0x5a20e9c1190236 0xaaa0b4c287073e 0x18720abc15704ba 0x19a21acc35906ae) (w 0x197c05881ed004e 0x33c335866d0cce 0x197a058c359011e 0x137c30c866d03da)) (q (w 0xd6405883990b0a 0x57c04084908163 0x12440f48352819f 0x53e235814e873f) (w 0xe641ca82cb0011 0x8e2004c58d042e 0xe52058c2370162 0x116638e86ed0992)))) (q (q (q (w 0x27dc4c580270729 0x7a4058865b0b1a 0xd6444f8403019e 0x174c3a588d30c32) (w 0x1d4437682b1050e 0x26e43aa8713029e 0x28e2058c4270b52 0x33e2aa872511a6)) (q (w 0xeda201c53b1481 0xb3c4c884c995e6 0xb3c264894a89bf 0x134c16982ba8993) (w 0x186a15dc50f09b2 0x183a30ec5dd08ca 0x134a333c4570a92 0x11ac52446698966))) (q (q (w 0x19bc23589728cd7 0xd94248466d8402 0xb241cb4973884a 0xde41bd80ea93a3) (w 0x28be02480e093e3 0x186a4d7c435135d 0x2472335c6190cd6 0x110c132491d8bd2)) (q (w 0x1524132445788ae 0x2bce106879a9473 0x2bfa3d8c1690f61 0x8443364aff8886) (w 0x80410486b68cdb 0x235c15546b78de2 0xcbc199845891af 0x98c35e86e6865f))))) (q (q (q (q (w 0x18642ef85db0bba 0x261a131c14f073e 0x27dc12c43338ae6 0xa44156866a873f) (w 0xf8c19883970666 0x11661ac866e8523 0x1edc0cc8b490df9 0x15ce10d87d70fd2)) (q (w 0x199c57f8b590df9 0x1fa43db84770332 0x1184233820d0fae 0x17a40ae83e3091a) (w 0x86c0528231015a 0x1b2c1ac86b68bb7 0x176c385871711a6 0x176e056823f0bee))) (q (q (w 0x29ac38585871111 0x574235814f018e 0xdc01d88128ccf 0x8442ed40378072) (w 0x5741f18667006e 0x224c33a82908bb7 0x1b0c36286c711a6 0xa461f18491085a)) (q (w 0xafc329839f00a5 0x7a422c863f0cb6 0x94535861908ca 0x38440c8396873f) (w 0x1d943ae864d1126 0x1f741008a2106a6 0x6ac2168491041a 0xe7a1a9c15d07c6)))) (q (q (q (w 0x3841cb8333055a 0x234c326889306b2 0x1c2c38b870d113e 0x176c0ae83e306a6) (w 0xd66449833286a7 0x11ac0a78a6b0e1a 0x19be106876e873f 0xd4c040807b0481)) (q (w 0xf8c2ed839f0cde 0x15e40e1408182ba 0x154c33580070562 0x11941ab855912e6) (w 0x177c30c8a6b08d6 0xcc414880ad0152 0x234c44986750e26 0x1b1436386c90d62))) (q (q (w 0x145a003c3e30d86 0x1b9c257875d0382 0x198c3c787dd04c6 0x8344b9856b0ada) (w 0x11ac23283570402 0x90624885df14d6 0x1c49a86f10bee 0x57405480af0fb2)) (q (w 0x5cc123433187c6 0x1e3c07582150f46 0x7a432f820d0d02 0x227c35888d30c32) (w 0x2bc05483310e16 0x29ac235846506ae 0x1c49a83e30bbe 0xe5a198c7d902ba)))))) (q (q (q (q (q (w 0x224c12080e1004a 0x1d943ae80c50c9a 0x25cc3ee82630a2a 0x29ac2328357041a) (w 0x57437883e30bbe 0x1f6400385f7126a 0x1e0ae80810662 0x83452482bf00a5)) (q (w 0x194c012c2ad004a 0x3841cb81e90c7e 0x234c32688930c32 0x1c38587170e1a) (w 0x11ac23283570662 0x5741f185df14d6 0xf8c01b80810fb2 0x1f4070400782ba))) (q (q (w 0x1b1c36486750e26 0x1e108800680a7 0x7640cc8aad0df9 0x8343db87d703e6) (w 0x17a410d860f0462 0x1f621484190fb2 0x11d411b81751289 0x1d943ae86af0cba)) (q (w 0x1dbc3ee82150cd6 0x177c100820d0fc6 0x2bc20d842500fa 0x1c0528393071a) (w 0x2e437e408195e6 0x1edc3eb81f30166 0x1f4131c20d03b3 0x2c3203ec7d90852)))) (q (q (q (w 0x87c1c280a307e2 0x7c02586fd0fc2 0x38412381c10c76 0x1a0432686b501d6) (w 0x197c31f87650b76 0x19ac3f480c311ca 0x145406380c508ee 0x1f743f1883b042a)) (q (w 0x804106876f0fae 0x12e2ef815d07c6 0x64c35a80eb1659 0x197c37e87650d02) (w 0x31405980b90cd6 0x44c10a8515018e 0x1edc3eb87dd0fc6 0x177c11f80050ede))) (q (q (w 0x12c2fb8201041a 0x1064040807d0097 0x1c20d84250852 0x1e143821115e6) (w 0x1b24389815d0521 0x2060ab807d80a6 0x23c2003c209000d 0xf8c040415786ce)) (q (w 0x20621480ad02ba 0x197c36680af00a5 0x19fc34086830c76 0x7b40b981bf01d6) (w 0x1e8c062893f048a 0x1864216821508ea 0x1ac44698713009e 0xaac36186c9113e))))) (q (q (q (q (w 0x177c128815d07c6 0xa3c13587d90502 0x9dc3b587bf0f8a 0xf8c03e88b880a7) (w 0x10a4056828102ba 0x9ac3ec805300fb 0x1e56f8af3000e 0x6bc1b986e10d29)) (q (w 0x97c453405381d2 0xcbc4d140eb8ba6 0x17e20dfc5a90a72 0x844298866b1232) (w 0x7062e98a6b08ca 0x41e1b48505020d 0x91e3d288330f61 0x121c57687af020e))) (q (q (w 0x95c3ce87d903e6 0x1e841de80b104be 0x16a415187990ece 0x32c00487ae8163) (w 0x121c013808f15da 0x7cc1ca898b110a 0x1f6435788930db6 0x1d743b1815f0f3a)) (q (w 0x123412f82570eca 0x119c1bb807f054e 0x1e9c0a780b10f56 0x1e6421387670f42) (w 0x91a004c5a90546 0x18dc00487a907c2 0x14c43d740098f66 0x1f640f9848715da)))) (q (q (q (w 0x17f42fc879d04ae 0x2438688a30406 0x109c2e982a30f32 0xa1c00387b30b52) (w 0x2bc51740278f36 0x215c465804e80ff 0x23e464893c809f 0x2c623389e90e7a)) (q (w 0x1c065c20d0fe1 0x7940f48a64800f 0x12440df81c0820f 0x25d43f687dd006e) (w 0xa8c10d825103b2 0x1f6407587d70b52 0x57410688a704ae 0xde1f184270ba6))) (q (q (w 0x7b403d80af0f1d 0x186406f8969042e 0x234c3268239046a 0xdc3858717113e) (w 0x15cc37e80c3011a 0x1f5c11881f30332 0xa8c10681d90f6e 0x119c12880eb0b52)) (q (w 0x109c0ae8a6b08d6 0x95c3ec821b07c6 0xe2c01385d3114e 0xe2c00382870c26) (w 0x121c4ca40078c26 0x1e7412b87d903e6 0x1c3445182031372 0xa1c15180090f32)))))))) (q (q (q (q (q (q (q (w 0x624309838b0f36 0x109c2d485f7000e 0x86c13182308013 0x3ac12882570fb2) (w 0x62414382a3114e 0x1c00485d30b52 0x106c212804a8013 0x123a013c4190422)) (q (w 0x72c0f0403791d2 0x45c22187e515c6 0x202404087d28097 0x206135826704d2) (w 0x1d94326802301c1 0x80451089730cda 0x8e0ae83e30422 0x18640708025072d))) (q (q (w 0x1c34469864d1126 0x1194011870b0e2e 0x80432c865114d6 0x961f1815d0422) (w 0x177419988d50045 0xf8c2148667004a 0x8e3f187dd0ede 0x294011820903b1)) (q (w 0x1c0c4821b0462 0x8e5798287041a 0x10040128253004d 0x1c309838b014a) (w 0x243f8815d050e 0x177c3f187dd0ede 0x8c3ec807d009e 0x1e8a013c20d15e6)))) (q (q (q (w 0x1c2c3c7889f02e2 0x84405482410402 0x1f743b783e3004a 0x94c02785df0fc6) (w 0x960ae807d0802 0x1f7c57b85cb161d 0x94c3eb80250832 0x87437e8401003e)) (q (w 0x9c11885a3043e 0x8c3ec807d0f6e 0x57400381890c26 0x1fa42dd80090fe2) (w 0x83457982870162 0x1f6403e87b6800f 0x1fc4003808104ee 0xa1c0048af3041a))) (q (q (w 0xe1c5ac400795be 0x2ab405180650b36 0x1862004c0f102d6 0x227c46987a30fea) (w 0x960ac865a8047 0x1bf2013c1a10f45 0x13e3eb81990326 0x22da03ec4210bf9)) (q (w 0x2a7a040c5a904c2 0x14e423840b184be 0x44226812081d7 0x5664528080829f) (w 0x36a0afc153135d 0x17c400c41718cf2 0x10f422681bf96b2 0x24442f981be8383))))) (q (q (q (q (w 0x2ab408d806500c2 0x1c540f2c0f10382 0x2cd44ec89950332 0x4c0f241e983e6) (w 0x8440a58a5683cb 0x80415585fd1496 0x174c3fc82870b52 0x1d2434587ec83db)) (q (w 0x86c0ec8975132a 0x9cc0f682570fb2 0xd0445180b10fae 0x1d943ae87b70d96) (w 0x1e6c143868d02be 0x1f743b785d30b52 0x2c610687ef0fc6 0x2c43f8816910f9))) (q (q (w 0x12a4165878e8163 0x13c26184cb011a 0x7644ca41ed8312 0x5cc0d742418fae) (w 0x1f643d182150486 0x1bc34a81ed0482 0x15a410482110296 0x1c7430c82ab0ab2)) (q (w 0x227c35888d30d96 0x17ec3a587570ea2 0x174c2d487490fda 0x1be0af87e30ede) (w 0x90427780270fb1 0x1f5c30c819b0a9e 0x1d2c104889f11a6 0x14242e985b90bf6)))) (q (q (q (w 0x66c3eb40278962 0x9c2948537101a 0x57c2d484db00de 0x7940274027850e) (w 0x1be10d81d90482 0x97c12b87d70fb2 0x57c3db802704a2 0x2bcc1068007050e)) (q (w 0x202013c0cb0162 0x2c60a980ad02e2 0x86c3e881e9100d 0x2ab403281be82bf) (w 0x30c57541718382 0x6644ca41c18d5e 0x7640b8804e83cb 0x1edc3eb82730482))) (q (q (w 0x8d410b81ae82e3 0x18fc44f869112fe 0x240c08382070e96 0x41e06482870ba6) (w 0x13c21e83870ef5 0x6be3db824102e2 0x5da0f4c44f1239 0x18420bbc5410876)) (q (w 0x182a0f6c44b0a92 0x1b020bbc60d02ee 0x10ec12e87fb15c6 0x18343058ad30f86) (w 0x81e12885e903d2 0x135c2f285e71631 0x66c0f688ef0ac2 0x2640cf42478a8a)))))) (q (q (q (q (q (w 0x93407c800d002e 0x362a6851f0436 0x1504306843b01e5 0x17a41378b3b03da) (w 0x2b4c21d800c833f 0x67c135860b0c1a 0x2bc20cfc5e903d2 0x17dc3db8401089e)) (q (w 0x186c0b9805283d3 0x24fc122898d006a 0x234c42b87a312fe 0x22e4361889f0d62) (w 0x12241c5821503d2 0x1f6414085df15e6 0x9c31a820d033e 0x2abc4c94053800e))) (q (q (w 0x1f5c22789c703da 0x94412a82530f6e 0x18d40cf87d900a6 0x14e1068007004e) (w 0x8243eb8275048d 0x10ec29e80f2833f 0x9ac4b2860b15a6 0x18d40cf41e98bd2)) (q (w 0x263410a89e0833f 0x1f0435987ef0fd2 0x1f64140819f07f2 0xe2c31a879b03d2) (w 0x14c1068027000e 0x234c1438618800f 0x14c42e989430e96 0xf5c47b40278aaa)))) (q (q (q (w 0x960a5802480a7 0x14ec083814b1481 0x52e28d84bc820f 0x1f020cfc277138d) (w 0x5a43f441e987f2 0x91e0cd824083db 0x297a129c15f101d 0x36a12ec68d094a)) (q (w 0x10a131c153015a 0xd2c017404383e2 0x7c610e8ae0805f 0x157a137c2f10e8d) (w 0x16f44dd42918b7a 0xab62df8b3e854f 0x271215fc4471655 0x9842b8432f8886))) (q (q (w 0x6fe13681be8663 0x2b6a1a9c2671225 0x16b44e743698b4e 0xe361a68b1a86e7) (w 0x27321c9c5af0ff9 0x16ac4d4439f89f2 0x12e13c804a8803 0x33a13cc2b3094d)) (q (w 0xa4c41b40cf8b5a 0xe3e2d5838e8567 0x1afa227c5ad14c5 0x16c41e244718b62) (w 0xe4e1ea8392878b 0x5a21cfc5b3073d 0xf841c741698b5a 0xf560e480f8871f))))) (q (q (q (q (w 0x4a4092893d0471 0x27e2092c8d3113e 0x234c44f8559034a 0x121e2c38238834b) (w 0x9fa246c5b1000d 0x61a253c0110036 0x1a9413144af838a 0x14940c284bc8997)) (q (w 0x145e29c84c08a2b 0xee01e803b09c1 0x9a01ec17d1695 0x269a013c5a70b5a) (w 0x228c1058a0d03fa 0x5f63b2875d0d96 0x114c270c441037d 0x183a28fc00908a7))) (q (q (w 0x2af44a6452595c6 0xb541d94545894a 0x166c2f885f30a93 0x5cc0f5831c8a9b) (w 0xce01982b482e7 0x1c0f5c20d0fcd 0x100a2acc5b1063b 0x2192201c5a704be)) (q (w 0x285a2afc3e707be 0x3ac4d0456188ce 0x1eda075c20b03fa 0x32417241fd82a6) (w 0xe0402742e5850e 0x1edc5308a530ad3 0x1d243eb8a4102a6 0x1f8c3b787e9020e)))) (q (q (q (w 0xfd4309899b0b4e 0x1fa42338aee820f 0x15ae309899b0fd6 0x15645798027020e) (w 0x7f4520456d841a 0xdf42d3874914c2 0x2c0445841fd87da 0x227c05e82730f2e)) (q (w 0x1b0c3eb87b708c2 0xaac20182a3142e 0x1fac0ae82870b62 0xfb40fe837d0b4e) (w 0x1564579820d0ada 0x27f405a82b483fb 0xe0439544038766 0x1f2c0f98a8714c2))) (q (q (w 0x1caa2b6c21b1002 0x7cc54380bd0a3e 0x86c12888010f96 0x66428f801c8ae3) (w 0x22c405e892d03e6 0x2a5200ec2510436 0x4fc3bf457393fa 0x1d3c1fa80d502d6)) (q (w 0x13c1c080f11602 0x9443db81d90482 0x28a22d6c26104be 0x9022edca251192) (w 0x98412f81d91602 0x8342d683ed06fa 0x15640fe82570fb2 0x16b6536897e83fb))))))) (q (q (q (q (q (q (w 0x7f42eec20d0fd9 0x1de423a41fd8196 0x1946469889f0bbe 0x28ca329c67101b5) (w 0x2ec0904659857a 0x100e20183b48177 0x1f9a32fc6c30555 0x91c3eb4663891a)) (q (w 0xaac1048153048f 0xa1c30c87650d96 0x21fc10687ef0aaa 0x1692333c5d30c26) (w 0x13541d483b10a9a 0xec610d819b15da 0xec42a6c20d0375 0x199c2dc85090962))) (q (q (w 0x1bd42d6466787ea 0xbac0bc45ad913e 0x1ee4530898f06fa 0x16e428484b10762) (w 0x5a412343b187ea 0x98412883b102be 0x7f4579866704be 0x16c401142478ab2)) (q (w 0xec60cd8a528047 0x24d40cd8a530f6d 0x1d9410486cb0fae 0x22e2333c2810d1a) (w 0xec43eb466b8d86 0x1b0c49a82090f6e 0x16e428484b10046 0x174c10686670fde)))) (q (q (q (w 0x91c3ec828107ea 0x91e2ac81fd15e6 0x27b21d8c0c90b59 0xdf42dd8a0b14ea) (w 0xcc443a45ad87ea 0x1b1446988a30c32 0x54c13082ab0d86 0x1372333c5d30c26)) (q (w 0x17cc16a44ab8956 0x19b628c85a509bb 0x212443284ff10e1 0x266c0f688688cdf) (w 0x19e61f681ed8c26 0x1d8c35786db1451 0x19fe23386bb0eca 0xfb42e9866f0cf2))) (q (q (w 0x8843364679850e 0x27bc26984d50742 0x142425884ed02f2 0x19e41e242218b72) (w 0xbac11083d3050e 0x2704434422187da 0x285c3618467113e 0x95c140866f0de2)) (q (w 0x8c21d0c6131336 0x1d9436586f1137a 0x6043338619075e 0x5e44f7854f09aa) (w 0x142425884ed09e2 0x266c2b583a10b72 0x8843ec828104ae 0x2bcc30983ed05d6))))) (q (q (q (q (w 0x91c2ac85d303fa 0x157c1ee88468303 0x7b2110c55f1092 0xf1433785d30cfe) (w 0x184c5088221050e 0xedc11784d483db 0x16942f885f305aa 0xbb428484b10436)) (q (w 0x7b41be85bb117a 0x28441d041ed8c26 0xe8612b86130ad6 0xbb21d7c7910fd5) (w 0x1f641d088bd1422 0x2bcc309818103da 0x606123855903fa 0x7b623385db0d75))) (q (q (w 0x22c20c0c1810195 0x105a0fec21b04d2 0x2582123c3d1013e 0x183c51988a90976) (w 0x11544cb82710806 0x9c61be80410bd2 0xc76309899b0639 0x28945148647091d)) (q (w 0x8343f480c908ce 0x266c1108adf02ba 0x9ac18e87110c26 0x29821d0c8bf0bd2) (w 0x67e1fa819f0b36 0x324361889f08e9 0xf163f487b7126a 0x67e18e819f041a)))) (q (q (q (w 0xda1e8c5cb0769 0x1fac233885502ba 0x67c110820d0fd2 0x1c0c42a4037917e) (w 0xe8401b87d8833f 0xde143818115e6 0x166c2f285e70a91 0xecc11688de8443)) (q (w 0xdf409589ff088e 0x2d2c46882ec8743 0x9ac2f48231117a 0x16ec1be80410436) (w 0xf4580454987da 0x1b0c2d88650807b 0x18d41d086628abf 0xf45a943a187de))) (q (q (w 0x16ec2f4821b0a92 0xbe201ec37d07da 0x25b416f84190cb2 0x118436c87131176) (w 0x22e451b86c70d92 0x5742dd826f06ce 0x9543f087eb07ce 0x1f641f689210f6e)) (q (w 0x184c24687e7007a 0xa1c01b83a10ee2 0xf61068af30302 0x183217cc16910bd) (w 0x4ac223822d0442 0xbb2095c3ed0c6a 0x16ec5a988bd0962 0x22e2095c12b06fa)))))) (q (q (q (q (q (w 0x4ac3db87d90abe 0xa1c57986131242 0x1f9c1f6837d0ee2 0xf40c0820d091a) (w 0x23c5144037806e 0x32401eca2512fe 0xa040cf408f850e 0x9a413387b88257)) (q (w 0x67e133854c8303 0x1b14451867b0bb9 0xe862ef8af3126a 0x8343db82730fad) (w 0x1f6406582510742 0x277a0cfc209033e 0x8ac28783f9045a 0xe862ac8037033e))) (q (q (w 0xe861d082750a99 0x19ea12ec4f704b9 0x5a443e45498ba6 0x8ac55c454d8fe2) (w 0x143c2ac83f70b9e 0x184c1d08637033e 0x1584433419f806e 0x27aa2afc613144e)) (q (w 0x21c42d38287115a 0x15862e987eb10de 0x21aa2edc8ad0d85 0x18dc35945dd85ca) (w 0x4ac38483c48c8f 0x9d413b87d9075e 0xe841288af304d6 0xe8456f412b833e)))) (q (q (q (w 0x20cc24682f8875f 0xdc33180050c0a 0x1c4135812b0bee 0xf161d0819f04ee) (w 0x21fc30d84610eb1 0xf141be88bd05d2 0x1bc4361889f11a6 0x1f6414085df075e)) (q (w 0x944579861304d6 0xfc42dd819f0742 0x1fba095c0370256 0x9e10687ed004e) (w 0xdfc201419f8a9a 0x1edc0b8844903e2 0x113c140c7710fae 0x94c2b682870192))) (q (q (w 0x95c12f82610fb2 0x94e2a685d315e6 0x21c26f80bf00a9 0xb3c188830b007e) (w 0x94c0cf803f8a1e 0x4ac18e83f705de 0x41c3f64055806e 0x2bcc18e820d0fe2)) (q (w 0x15ca043c05509b6 0x1f62083c59f0972 0x95c12f82610502 0xfdc043820d0fe2) (w 0x1322043c037063a 0x12c41178179008a 0x16e428680871296 0xdc18e83f700aa))))) (q (q (q (q (w 0x1c940f786b880ab 0x2904361855b0a72 0x57450b86f1169e 0x1e0c432886902fa) (w 0xbc4579884f1062 0x21e14385a7006e 0x1d7c54280eb1285 0x2bac35386a91146)) (q (w 0xb943c3883510e2 0x169c14380870192 0x21e309899b15e6 0x15ac043855f10dd) (w 0x21e309899b15e6 0x2bcc04385dd10e5 0x7600e87cc810f 0x32400e83dd03d9))) (q (q (w 0x9843ec8571050e 0x2bcc2e9825704be 0x8d200ec6131336 0x6a414380c9144a) (w 0x1fc4435887d07ba 0x3ae309899b10e6 0x3ac00e803f010d 0x154579812b05de)) (q (w 0x7601b831d07ee 0x15400e86370d39 0x7601b8613063a 0x2b0a01fc8ad0cbd) (w 0x137c2498ab1045e 0x10428786b315ce 0x9c1f885bb06fa 0xdc095801d0ab2)))) (q (q (q (w 0x143417485ac804f 0x742ac802700ab 0x1540af4027806e 0xdf453087b702d2) (w 0x97c13087d90ab2 0xfc4095802704ae 0x19da013c037003a 0x253449b842b0416)) (q (w 0x186442f855d0ab6 0x227c46988a308e2 0x285c36186c508c2 0x57414385b10556) (w 0x1f9c3c0882f10ba 0xfc401385d3091a 0x21e5798037003a 0x21fc00382f90fcd))) (w 0xeb8c26 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,990908478737612924),(3,69826907906113),(4,4543804501661673148192130451275923),(6,5071189253408354293524805956501660),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,138552827437121),(17,8377244302933689243479354057932859),(18,118477608307068424572575750),(19,1135030809679339585),(20,7971868418978875625020946746196004),(22,8707709974639616893061),(23,125357748953229),(25,887299847174111366),(26,1720444884563222575),(27,13422813249),(29,13208400238713586335751),(30,2576158202832953003491392114335766),(31,334873742567327678765333112179329279008800),(32,1108004270019068039),(33,1400999),(37,76472712330718781350584469),(39,90719507546152),(41,12544240881519320178708),(42,1040455223410860233),(43,13422993545),(44,1947304459941199242945950717706246),(45,12101501001654193168409),(46,11806208974139200626713),(51,56825896861039181792673924),(55,557129844091804503893340389404),(56,15033704604),(57,139650795815057),(58,17047216314),(59,95668115996806),(62,114852565098911131306205244),(63,84628054382809525573066757),(64,14020088513048594620445),(67,9298113846097994063932),(71,314472436869256958434007851033),(72,9445872497403911209004),(73,28683330126454147512456834814838543505086860197911),(74,126033542186047456325828627),(79,1269911),(88,309521885305853113591891435542),(93,66498779238544706290942085),(101,16912449601),(102,103374594995274042564943903),(103,15237582619218283118654),(104,10604437650),(105,14362534034),(106,14362591383),(107,141304223744064),(114,703177749821822150881258446868),(117,126458065313857),(121,128657491853352),(123,66801232054392092378579076),(124,619035913036677177452637946002),(125,1004422576154566802),(131,8523418200130002264198),(136,584364524439560528934246506645),(146,15237582626912112730139),(147,212522434585259103273066868442397856799337966311882756),(149,12684615745),(152,130869688240410236721250326),(156,1638472),(165,1067479570826682530),(167,4746640986165563165758628195041413),(171,3726679198787327729689),(172,11843372712350867529757),(176,102762716471831098466869268),(181,67707963312574717930692756),(182,1040449724912812182),(184,8302016720695355310108),(185,262470492037476332792252293159),(187,5192923331760871710534777691144220),(188,9076843046387410583717),(191,12581242475301330321500),(192,103916398542876),(197,14757827656764711682078),(198,1144053409077043398),(202,1058471819131330723),(210,15237582626912112861225),(213,1585320401054588960),(214,1612345848116297775),(215,8302034735093864792092),(217,131407344877742),(220,8338730053320861573163),(221,11543257128),(222,3763523139640452431888),(223,8043699253277296402579),(224,1950141658692042793),(225,15768827496442123310264593983873584913044992463107832351424518),(233,23021148760014644191595623666231735954231065100420),(236,842255046887669788),(238,8707921652069044617379),(242,102815948243077),(244,140752992346313),(245,14227767361),(248,117109599527069),(249,102815948365981),(251,84628386370159656816549908),(252,1040457422232682694),(254,117110539059357),(259,633901772974140981947593662525),(268,193138595286295528811232624644),(272,9335183030712350212309),(282,170428463366166),(286,13134644785965663854597),(288,842263293224878108),(291,619044376771941718199822336198),(300,51509978354137316664296981290180280324),(302,314473646496115906506205462590),(305,84628054382822719511273494),(306,128657491853376),(311,15301681225),(312,5132058765139942704218641725350045),(316,250093812170447533423001124868),(319,75566940325728392431321220),(324,14610172621787475607558),(325,69825901060137),(327,139100904849436),(328,1148547113099509926),(331,38084041293694982806552582),(335,71032730632416633300484259),(336,127243722645510762393255972),(337,38388006981253791136333853),(339,1153061708111863998),(342,1148548761561784510),(343,37782658542155949037395993),(344,12544308438262711230531),(345,572024226241175593),(346,887298196832829572),(347,109412279795844),(348,950348591616016516),(349,8707894637617501847686),(351,1139539363417989216),(362,1053968221517553861),(364,954875284611965060),(365,1026932878649892996),(366,574473094970082794893887996036),(369,179226167279687),(371,102762974726248130400165907),(373,14362935495),(374,15436677319),(377,309511609325692414002767011862),(378,6287861437478485036451390524882948),(382,812119194395164532798566768648),(388,74357535088955371766227094),(390,7969957324525483360392),(393,990912329042010260),(399,923326993851793540),(402,986377388634980484),(403,1058434982672908420),(405,128657491853447),(407,1139536614504374429),(408,14020088511400132485149),(409,12544339963460102823956),(416,3416421),(417,108203214755541697383677987),(425,129754922852515),(428,15385138550811373772820),(429,114912656949392),(430,89070240825423),(431,1144037465621479582),(432,123159329734856),(436,13134644787616005259300),(439,2854838429753127953511065639060073289209856134),(440,14462814860124271362078),(441,1612358492500041769),(452,981902380739747986),(454,9335119975907707912220),(455,1032473428561996332260836057124),(457,12618144956902162473030),(459,12544200349672429617172),(461,2352977417163207235203741757112328),(463,1612349146651205673),(472,124825944703176458405134361),(479,9445872506202085826686),(481,3837386685926860963865),(484,999917878962077846),(487,108203546859985970909462569),(488,1157546064809181332),(490,5071142199596459437693659790934162),(493,12987079838376689066057),(501,968391031631978653),(510,423332202143578285781845620160614044475412),(512,107598235323386772274356229),(513,66498890031626627358892166),(527,106389051204313617468227613),(534,106390158035981287140532256),(537,3579051196402905620505),(551,4686022490505775226902),(553,8154420250116200046739),(555,1139539363417530432),(556,519972560543174243121513048712232929722374),(567,8032096675049588280127517135863814),(569,12913288357382577635358),(570,170432825614358),(571,139099832082580),(577,1008928926708973726),(578,12544348970109400285204),(579,1396183512369315862),(581,7748752016770343704972942597906520),(582,8523522113),(583,12986944728738331959328),(592,8707917164962091655325),(595,619044377214654560520776073350),(597,108203214782565496453390406),(598,38387195238928562608627741),(599,68310876637341842658328739),(606,1053968771944571042),(610,13134568226422339960868),(612,69823915664425224804401286),(613,2393542236369883359745276735856662),(616,8707908163813708046537),(622,9261319493223376789691),(623,69218973125754596944412806),(624,66801010765520802103402643),(639,463918595274252313),(649,20771662155537440301522509057554415676),(650,126459139874987),(651,881451091183166767883663024196),(655,4543787170501123152868281863536787),(658,76473782453573927482794147),(659,1067479020399337635),(661,13134604256868827963428),(674,2474746160557424394478517586640937),(676,1711437685778587708),(678,1135033558458400833),(684,14228119617),(688,22473152570035204786353639312598245420546562465852),(689,76775866397583089350754502),(690,1032473428561955796012945842181),(692,959382730179969064),(697,8117540287063797284998),(698,5152301560964863849787328862765204),(704,38388006922709197151445030),(711,130568490055422470280331314),(749,6511262614561441918149736222146601),(752,89464347758918368374235141),(767,1711436585126035516),(769,4612235514213554421796),(778,66498779121444518171295876),(782,14093884494344469831742),(783,140753059381374),(788,1153061708313116862),(789,1396220894757929001),(796,14499438098204019703812),(797,14647012050793696116740),(798,193138594917351635189179219972),(799,14610172612439680614406),(800,14794766178158820032578),(801,84628386437713650757304337),(802,9224227824150619988131),(803,9372081022459665113289),(804,3481897),(805,3514709),(806,3547417),(807,1860034479020982297),(808,68625776815248363577015079992342069307),(809,15200513451097743081492),(810,2064508),(811,3350797),(813,14462598659850004201478),(814,126035018231867610875183154),(816,1157564207824863405),(818,2892105),(820,1062978720246833316),(821,15200409884801269735449),(826,3449113),(829,1711436586065633340),(830,3219739),(833,3350811),(835,107598678076773038303813667),(836,3547421),(838,1720444884832018494),(839,3514697),(841,14462819353826145992710),(845,3449129),(846,140752992248009),(847,3547433),(848,1409065),(849,9445881521099734106175),(852,3449143),(855,3547447),(856,3383611),(857,140752858046665),(858,3547451),(860,1612345298226036777),(869,3547457),(872,3252551),(873,572013784035156041),(876,3449161),(877,3514711),(878,14499618272979467206722),(881,14610298737421724516418),(882,141295700901984),(883,15053020595190753755202),(885,2793753),(886,3449173),(888,11806353092076257116185),(890,3383639),(892,29319919527919615060738073),(893,562187348295793579883199598435617405812774),(894,89070240825384),(896,1144003375592931454),(899,1026909785281298532),(904,1139548159779446972),(905,3514721),(906,1035916984536039526),(909,84628386370159656615223316),(910,3449189),(911,3121509),(914,3383655),(916,3449191),(920,89070240825408),(921,128657491853336),(923,9298212976966775767068),(925,2535603293493636200440489587474482),(926,1540282755446382617),(927,1720444883556614203),(928,42208060040567997848007791489848926358),(929,990909029164671124),(930,1130522268021588116),(932,125352715067432),(934,309517654397539374763851620377),(937,702630265642000443),(941,11437733491714717794329),(944,77380661420849020724764818),(948,986391134744920196),(950,9224480051571094864050),(953,425883413369146834369548369936),(962,65893984296366659362726035),(964,517249969260242970582366347766753873084422),(965,564532698138107373520033136656),(966,633901773269419509667746979988),(969,93998336303003415255498774),(971,93699942347398217106112574),(977,170432825614374),(982,1008923970248548377),(989,116559172567189),(992,140752992272585),(995,1126004372998037658),(1004,1523770),(1020,1711436586065502285),(1023,11806479210458210877469),(1030,129757876101284),(1044,141304223498304),(1045,141304291885153),(1046,140753059373257),(1049,140752992264393),(1052,10330613578821796044808),(1053,572010484828954649),(1054,102762974748764479068282905),(1055,2393557092557860895820887300947988),(1056,139105066909760),(1057,1008892082800304153),(1058,131407546204334),(1061,125357748199465),(1067,1396180759630569497),(1069,4686036001307275001894),(1087,17047535735),(1088,139654889177207),(1089,8449599696438547857609),(1091,1013405584475791494),(1093,2023550),(1094,2150158270771006118228631549427716),(1095,12819316881),(1096,13134568224771998818340),(1097,3416405),(1098,1396198905532104754),(1099,9408947483511157735574),(1100,3481957),(1101,30528955996465789566951449),(1102,2629913),(1103,3383607),(1104,26296534932603932393078809),(1105,3416445),(1106,3121473),(1107,309521885637894506920878243865),(1109,106390084249006641569333277),(1110,8377244298097395597152883340460073),(1111,108210298332288151586127894),(1113,193140408490553001469529890820),(1114,103367511432038939215151129),(1116,11806208975238712238105),(1118,1144037465084567750),(1120,108203214782563847118798889),(1121,13208395738412560998441),(1122,9224480046622621474994),(1123,3449175),(1126,106390158035981836896362528),(1127,9335160511064274591922),(1129,3383679),(1131,1589806406750928928),(1132,11843246596168608317472),(1133,38387195256958904573607977),(1134,1139534415078768788),(1136,8302007727800892760212),(1137,1135036313747824796),(1138,2150158270771006118235229424582662),(1139,9224480051569819533475),(1141,140752992379096),(1142,562187348620351752458918858299258488676434),(1143,9445872513899338105005),(1145,959364587500781715),(1146,77682892722613247452635286),(1148,631423777755086811763161129138),(1149,574469467638996418572978274436),(1150,8560320698775009566884),(1151,13171538285660035973212),(1152,126035128817739415976878100),(1154,8523368657784919367830),(1155,1153061709319864540),(1156,5192923331760982463072209833967816),(1157,1139538264443338925),(1158,846774598091694228),(1159,881483732180314377269017051172),(1160,619026846056096037842839535750),(1162,140204712984792),(1163,12987070831176964055057),(1165,38388006981259840396427323),(1167,1153060609606779037),(1168,1139529467410686109),(1169,1071983720075550921),(1170,139642272211003),(1171,9445881521098324631742),(1172,9408979025751650787518),(1173,1148522920890466438),(1175,1148557009979408572),(1176,841837009925958029092501790740),(1177,13577375654783514107984),(1179,1711436584052031539),(1180,7221379649562506678158901750562836),(1181,309521885785499997353873653833),(1184,846774598091571333),(1186,193138595101796555179694358532),(1187,37783211971503605842141225),(1188,990912329042010308),(1189,1040457422299799716),(1190,1396172513494843433),(1191,99135496273106796059893768),(1192,8560320698774203957381),(1193,583965419778733641544080756008708475133972),(1194,1396180759630700585),(1195,1062975419295498403),(1196,12986944727637813362713),(1197,84627943648301887787311124),(1198,1153056759906762953),(1199,140203102314697),(1201,17046683713),(1203,19275915537287626663686616996913905672),(1205,102762974748767778006278164),(1206,12986944727638820331552),(1207,2080894),(1208,16980598910),(1210,1031427680707649684),(1211,1157563108783071396),(1212,1612358492500041798),(1213,106389051208817216625811481),(1214,115154464449364470646194244),(1215,1396163717401821209),(1216,309521885453440587979123294228),(1217,99139185693992326349004825),(1218,1720444884832018526),(1220,1445703313302896665),(1224,7969952814327913545876),(1226,102815948374164),(1228,14020088509750864994333),(1229,17047404663),(1230,1148542164492017842),(1231,9408965504506401276067),(1232,14093884498194169839678),(1234,131403183644834),(1237,9076870068535266418886),(1238,1135036313747824852),(1240,126035128795223068785541180),(1241,9076793500193768792262),(1242,102762974726247580644352020),(1243,8154447273364238590130),(1247,102762974726249779869425732),(1249,9445881518899032973502),(1252,1148541614803312800),(1253,7708157486397560741648699153154068),(1256,102762421323925919114043412),(1257,89070979162191),(1258,107598678076774687773073476),(1259,1711436583582261277),(1261,309521886043776930733535469588),(1262,102763306790157805840179220),(1265,37782510914153565823148057),(1266,309521885268959629844599250964),(1267,95118762942611),(1268,38386973832974676936507417),(1270,140753059455191),(1271,1044962122311188642),(1272,10404346509172259651611),(1273,2892057),(1274,487335862208548828691430625266154015703081),(1275,1769950940862922756),(1277,84628054184646193965113349),(1278,990910679573217413),(1280,2941239),(1281,10805764242),(1282,1139539363417989184),(1283,2941281),(1284,9224227824150619857043),(1285,122060220833990),(1287,990910679572963476),(1289,10330613578271906013204),(1290,1148557008368713906),(1291,2576175540340474259265989263196185),(1292,131407546204351),(1293,2393611563733162676467502080901140),(1294,292180447484226824620203999240),(1295,98417498947648),(1296,12986944727638619004960),(1297,103064505173339140929011732),(1299,1144039656389091391),(1301,14093884494345342271579),(1302,9224480051571229081778),(1304,519972560238955430832119850388857202802694),(1305,990910679707459780),(1306,127008827539520),(1308,9335119983066211524672),(1309,9076770979996205891733),(1310,103366039601189),(1311,107601666485343975495213154),(1313,38388006981253792948486231),(1314,972894631594852445),(1315,1031445275242807497),(1316,314470320990737138909272211462),(1318,7708197100478817945883887130083396),(1319,972894631594459229),(1320,973114566983057889694809374724),(1321,8302007727798409789597),(1322,982944339723124794798035222532),(1324,84628054382800728808906760),(1325,118780098020886115820675078),(1326,140203303641304),(1328,1013428677710069917),(1331,1393944954803470532306562123364968728857985028),(1332,1144037465621504158),(1335,12819161250),(1336,106390084249006641368006681),(1337,106390084249006641368277017),(1339,9445881507353825304774),(1340,74356907868128918665093266),(1341,13023797650400015990792),(1342,15975276702193544249352),(1343,120960709206164),(1344,114856106887287382635020348),(1345,106389051190798418794749973),(1347,959364588775964829),(1348,940937193163728710173769506836),(1349,65289853477492265904668805),(1350,77077212341178725563400278),(1351,1612358492500041766),(1352,13134604257418516668452),(1353,1603350193733672996),(1355,1153060609606516829),(1356,139100973129882),(1357,309521885305853122939820679188),(1358,12483272827),(1360,68916741670855888258367620),(1361,35893476559417857741561012497716887612),(1362,633902378359595186578265948374),(1363,37782916796566383028838425),(1364,619044376919506660841263349906),(1365,633902378470275646622476779732),(1366,66497819940297229112336524),(1369,9335178522162772295744),(1370,14026875012),(1371,75566534542408513138040986),(1373,124523639533361798771671076),(1375,8080529691580627828893),(1376,126035128867282862048190484),(1378,84628054184646193696653329),(1379,84628386437713650757320721),(1380,1049459673752289476),(1381,9445872500152691040382),(1382,141295700672576),(1383,141295700672519),(1384,1711436585864364092),(1385,1153060609606656188),(1386,140204712763580),(1387,7969952822025367298181),(1388,1053963823135039635),(1390,15436906601),(1391,15033172033),(1393,1139541012483776675),(1394,4686036001307275001897),(1396,1396180758221234195),(1397,1396172513494769686),(1398,125906632155284),(1401,532504),(1402,421969742677092894486811320950697526165508),(1404,1711436584052170812),(1405,8560320691627378376852),(1406,107598678076771388835045412),(1408,68916741670855888258506900),(1409,9076816020391130185906),(1410,128108607373352),(1411,128108607602728),(1412,2535603292888878138220547728941076),(1413,103065464543666207076425796),(1416,14362271808),(1417,15436013632),(1418,8707894648615906992292),(1419,15436791927),(1422,10940039319),(1423,15436013608),(1424,8117540287063193190533),(1425,9445881522747860492493),(1426,8634058123378244501636),(1427,1053962173263945860),(1428,76473302856242410617045036),(1431,9408947492308190380210),(1432,631423777423040927482622025906),(1433,74356907868130568738226372),(1435,9408979023553500029150),(1436,17046626368),(1438,9408695264887715373203),(1440,8671001163216125796516),(1441,8707894651361397219461),(1442,140204578537635),(1443,8560320698771720806533),(1445,75566940483363176556175494),(1446,9335160516013486391474),(1448,574473094970082794893888233608),(1449,1139545960823275707),(1450,8523350635139266543680),(1451,1396185710385913897),(1453,1040457422366998728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1959321,get4 s1959321 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1959321 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5aa0afc48d0f91 0x28ec04f814114d2 0x5061748905078e 0x344021813f0491) (w 0x166c1c284f10e82 0xba40af81410b3e 0x1f6410d80eb0a1a 0x4ac043825704c2)) (q (w 0x741f880270b76 0x21c2043c613006e 0xaac15186c3115a 0x2bcc42185a7050e) (w 0x21dc2ed87fe8283 0x184c0a0886f144e 0x1f44143803e8283 0xfe57988430282))) (q (q (w 0x228c1e589371129 0x1b0c3628461113e 0x57414382ab142e 0x2f453f84190ac2) (w 0xba443f837d0b76 0x9c5798087117a 0x184c01b801d07e2 0xa1c2d382a28283)) (q (w 0xfc3f587ed0f6e 0xba41be85bb0282 0xfc40138087117a 0xfe01b801d0c26) (w 0x118439781c10795 0xa1c0a0c8db0d72 0x2aea0afc7cf0fa2 0x5a627c84a5115a)))) (q (q (q (w 0x201c0f981bf0e29 0x5a62d3816882d7 0x20140f981bf0e0d 0xaf4143816b02d2) (w 0x29fc1db81890882 0x2f41f58ad703fa 0xdf41f885bb02be 0x184c45e82e905be)) (q (w 0x138453f415f806e 0x7643eb83eb009e 0x1f640af87b70482 0xfc12b825f04c2) (w 0x7430980870c8e 0x1532013c027006e 0x74246886100aa 0x21e201fc027006e))) (q (q (w 0xba4323887d0282 0x21841be88bd05be 0xfc4408287000e 0x741f885bb0c26) (w 0x1e01387f1006e 0x27f41d982cd164d 0x166c2f285e7003b 0x3ac1fc84470e22)) (q (w 0xdc1fc86350f82 0x23a013c0070256 0x1fac3f483dd08ce 0x9c10686131336) (w 0x14cc499403f95e6 0x8441008a3106ca 0x33c39487350ebe 0x1f8c3f68add12f2))))) (q (q (q (q (w 0x1563f787dd0ede 0x2d4c043c4b51695 0x12b43ec85e90436 0xdf402089210f6e) (w 0x1fbc14380550aea 0xb7c174820d0fd6 0xfc2dd837d117a 0x1c013855907ee)) (q (w 0xf2003c0370c26 0x9e06483dd08ce 0x26fa01bc3dd1199 0x51c4ad403d8842) (w 0x2ab403281be807f 0x1962f88ab680ab 0x9e42638a670981 0x9e4263408f807a))) (q (q (w 0x1f62eb807c819f 0x1f2075c43115f1 0x17bc493407d8b52 0x50602782408257) (w 0x6043db87f3167a 0x175419c864082bf 0x17f42ff89b10562 0x228c03e88930b52)) (q (w 0x2b3c095878282d3 0x57a095c7950f0e 0x5ae003827b041a 0x29c20bec633124d) (w 0xbca0c0c9010e1a 0x49a058c0b10b0a 0x43c03d8021067e 0x1bcc326868901c2)))) (q (q (q (w 0x2b404085ff0666 0x67e0588039086a 0x1ec010833b024d 0x1bb4070810f072e) (w 0x1d5c3a8864d0d12 0xe421a80ad033e 0x99c4ba40218162 0x3ac29887730f16)) (q (w 0x1f4142821b0422 0x2042ea84350bfe 0x13c016403982d6 0x99c3e380990182) (w 0x17fc01c85d10a52 0x3f413d838b0102 0xb60b587d7086a 0x38c3e385ef0fe5))) (q (q (w 0xb43ab86890212 0x2b413d80070fae 0x4ac14b816b086a 0x5ac01083e307b2) (w 0xa14003827b047e 0x5d411d402183ce 0x824010402d8afa 0x6142d240218552)) (q (w 0x9241c489a50073 0x17bc55f8a090c4a 0x20605c894080f7 0xd72010c2a50041) (w 0x191403089d3029e 0x7d42918077110e 0x2824125824901de 0x1df410d8269157e)))))) (q (q (q (q (q (w 0x189410d826900f6 0x15ec50d407b8bde 0x98405684351536 0xddc1ec807b0f8a) (w 0xe2c0be8633109e 0x17bc1ab83550b52 0x1ee003888b10b2 0x214c0bd819d04fd)) (q (w 0x17fc052853b0462 0x1df41ab825f0302 0x228c21380071116 0x5741f181ab0e1a) (w 0x1914040827e8163 0x282412480b10ee6 0x1ac034821b04d2 0xc6c18c831700da))) (q (q (w 0x222c42c85ef0efa 0x1a603d8851000e 0x1f1413080ad0301 0x1ec428815d00d2) (w 0x8613d802106ae 0x84034c27d0fb1 0x1ae1f78a768043 0x1972036c6eb1369)) (q (w 0xb652d89f7005a 0x42203dc1cd0365 0x8406540b18852 0x38e00c84a68043) (w 0x2aa2077c3790731 0x2b2a093c183002e 0xcac071412b84ee 0x1044569852301c7)))) (q (q (q (w 0x86c54c826b0492 0x9ec313862500d2 0x18bc2db800712e2 0x148c0fa81b280d3) (w 0x182c28c80e2829f 0x189430689c315a6 0x86034802082d7 0x5aa034c4bd0b49)) (q (w 0x1c4b1416b8c5e 0x1e22010c02102eb 0x11ca0bdc0eb00fa 0x8e43828a73018e) (w 0x1b2444f81690e26 0x15ec2eb86c30d8a 0x109c45382ab0b0e 0x5a6010800702ba))) (q (q (w 0x1b0c3a5805d02f5 0x161c4c441818b52 0x840ae88a70556 0x114274836e8307) (w 0x1ac14d82990c46 0x18cc4f683ef08fa 0x5a2022c5ef02fa 0xaac36487130356)) (q (w 0x36417f416982ba 0x1b644f889810fc2 0x19f420c8363060e 0x944e4849f0ea2) (w 0x174100814702f6 0xfbc31985a90556 0x91416f84f508fa 0x1f8c3b781810d62))))) (q (q (q (q (w 0x962ec82150042 0x24c5838b1f0471 0x1f4075867b0bf6 0x1ac401286c51146) (w 0x1f8c10a8181113e 0x1ac3ec85d90ede 0x18cc3ee804513da 0x1c44580210716)) (q (w 0x5a43f540258b52 0x963f48021004a 0x180c08a87971479 0x1fb424f8497113e) (w 0x1f8c4af83070302 0x1fbc58f82ed0ede 0x1ac3ec8b050bb2 0x1f7402289ed08fa))) (q (q (w 0xe2c3f487eb0c66 0x176003888b0042 0xf9402e82730375 0x9601283d307c6) (w 0x8240b8847b035d 0x854327818080bb 0x1f643b787dd0fc6 0x1faa02ec02100ba)) (q (w 0x1edc012805d0306 0x253450086b8804b 0x1fc4106802480bb 0x8d45638218804b) (w 0x24e064897f019a 0x5da012c20d0049 0x18c414787b915aa 0x33410287b6819b)))) (q (q (q (w 0x1c4b886310256 0xe32075c025019b 0x456305820d0412 0x1c4b88277123e) (w 0x4dc14e412b804a 0x5a62da83b0826f 0x4ae012862f0255 0x1edc3e5807f0125)) (q (w 0x10143e18aab1066 0x2b4c20c845b12da 0x25c4010838b0c1a 0xf8c42187c50f7e) (w 0x1fe003888b0f9a 0x1c4c03f8209051d 0x1b2444f86f50cea 0x9415586c30d8e))) (q (q (w 0x4ac31780211086 0x91a012c02501d6 0x274203fc3830902 0x2a341954093884a) (w 0x3ae009800b002a 0x26d2095c1590555 0x566449826b152e 0x1b120b8c58d1079)) (q (w 0x10d4155812b06b2 0x5ee10687f102ef 0x5f605681530042 0x3242654181804a) (w 0x4da0c1c021042a 0xc1c305849f04d6 0x2cdc17681fb108a 0xfbc03589ed1252))))))) (q (q (q (q (q (q (w 0x182a09bc63308fa 0x9ac59b86271432 0x60c41f87d908c2 0x222c05681530192) (w 0xddc00389710c66 0x6ae10687e8833f 0x9409b8b17033e 0x1c0c089711116)) (q (w 0x27b42748b36833f 0x6be319847d00d6 0x15e433981590fb1 0x16d426582630306) (w 0x25c405680210192 0x60e0d58159800e 0x222c012819f035e 0x6060c08633000e))) (q (q (w 0x67e05685a91261 0x4aa0e0c6731126 0x195402287d90bb2 0x222c0d580210716) (w 0x54c0c083d9000e 0x25c409b4045804a 0x6041ec81ab008a 0x4aa022c0071116)) (q (w 0x13a442686230ba2 0x211c23e806b035e 0xf6452e804503d2 0x18cc0c083d307ca) (w 0x222c01281530042 0x1b45094045800e 0x182c5698b2880db 0xaaa095c80304ea)))) (q (q (q (w 0x6ae214818191b2 0x6ac3f582030255 0x18bc55584610902 0x841c5817d12e2) (w 0x1c445802502a6 0xf8c56f412b808a 0x602095c0450256 0x5f63178aab08c2)) (q (w 0x5620c0c8d71441 0x1c43288730dca 0x227415541598f5a 0x6ae0a9886b1426) (w 0xe2c0ac842902fa 0x1eb40bb80071116 0x54c05680450256 0x2b7a095c021004a))) (q (q (w 0x840c0417d808a 0x4e609c842902a6 0x4e4419862f02f5 0x54c010817d07c6) (w 0x4ae0958025015a 0x5640d5862f0305 0x2b40a9802102ee 0x11409587ad004a)) (q (w 0x288c4da402582ea 0xe144d68068808b 0x5040ec81f30012 0x66c10d87b70fae) (w 0x1c32034c7d70482 0x288413787ed071e 0x6240cd815d084e 0x1f5c12087eb0fc2))))) (q (q (q (q (w 0x834012825f04c2 0x1edc03787d68257 0x984128820d00df 0x4ac012813984be) (w 0x95c09c87d88257 0x18841e34139804a 0x1a41c2883305d2 0x222c2f7814102be)) (q (w 0x9441c5820d07e2 0x4ac003825f04c2 0x4e401282570fb2 0x37c10088b280d3) (w 0xc3c16f81690ce2 0x6fc1a3830d0b9a 0x28c23480af070e 0x1be40228089010a))) (q (q (w 0x84406481d301aa 0xa6c495815d084e 0x1fa404080f10012 0x9040ec815f0fd6) (w 0x1edc3eb87e30282 0x84003838b0ee2 0x97c13085a904a2 0x1f6409582f10436)) (q (w 0x1a43d6802504ae 0x160c57e40218272 0x83401040458bf2 0x12041e540218196) (w 0x3f408a40698706 0x25c401282510c1a 0x216010862f000e 0x22a051c1af026d)))) (q (q (q (w 0x7541b0899500ae 0x61449581cf03ae 0x102c4ce824d01d6 0x1c422d8329080a) (w 0x183456a83bd0146 0xa6410d862f0c16 0x3341f2818280af 0x5ac02b862f040e)) (q (w 0x25c444580850436 0x941288021000e 0x139428840718716 0x24543118b53099a) (w 0x116c1fd8405080e 0x2b541c5805700e2 0x214317860b0c1a 0x25c4445821b02d6))) (q (q (w 0x9412880070042 0x116c2028aaa80af 0x1c631788330146 0x10ec006854101c5) (w 0x182c3068ad512be 0x1eda006c21b0c5e 0x60c042808b841a 0x15c038800d0f5a)) (q (w 0x183456a888b0716 0x25c401282510c5e 0x3604280070042 0x943ec82550115) (w 0x18b2006c00d010a 0x8614c824903ea 0x9608f80830235 0x33a02bc52709ad)))))) (q (q (q (q (q (w 0x1c6212841b0722 0xad2006c00d02e9 0x17ac3b6821d043e 0xedc22082d705aa) (w 0x1fa41f6837d14fe 0x2f4309888b0ee2 0x2b4424385fa8107 0x1b0c362889f1146)) (q (w 0x2ac52a40858556 0x28e2988aa68117 0x9f44cc88a50ffd 0x26543228b4a819b) (w 0x1f642f782670436 0x462067c27b04fa 0x3ae04f80d1026a 0x6ca08ac00d0fcd))) (q (q (w 0x169412784eb038e 0x1d5c4598a7c8233 0x10bc3a685ff06da 0x17bc08c82ac823f) (w 0xa6c58e84bc8233 0x2314505811905d2 0x1204034840b0ed2 0x238c1a382d108ba)) (q (w 0xfb40208a7f076e 0x17bc1be86131116 0x46629f86688083 0x4ae13682230a3d) (w 0x21e10d808715d9 0x2f4530812b0281 0x6ca09ac1d101fa 0x188c01084e90a42)))) (q (q (q (w 0x18cc035847d13da 0x86c2f786131116 0x1f843a48aa68043 0xa6c0688068826f) (w 0x2d2c0e4864501f2 0x86c13385ef016e 0x984020813681a3 0x1edc01087eb01a2)) (q (w 0xdf42d28087026a 0x1dc4309888b07da 0x86c13385ef0fe2 0x2d2c46283d48043) (w 0x2bb404381fd016e 0x10610d82670336 0x2f40a0806f0255 0x1be13381d101fa))) (q (q (w 0x8bc02780a11601 0x21413d80cf0f8e 0x169c06481d10e92 0x1dc42f780410fda) (w 0x9840a986131116 0x1fc40dd806f0f6e 0x1ea027c11507ea 0x9ec1248625038e)) (q (w 0x13c0f48749010a 0x32410d82670c66 0x17bc02087ed0b4e 0x54c309888b0ee2) (w 0x45403787b704c2 0x4da027c7f10376 0x284a03dc7f104c2 0x1d5c08f864d0156))))) (q (q (q (q (w 0x2142ff8283050a 0xf7403d82f10e92 0x98402787eb085e 0x169c03787b702a6) (w 0x1fa406480410fda 0x184c44581bb0042 0x1fc43f18771022a 0x14b40b940218bde)) (q (w 0xcc42ff82370a6a 0x23ac176404f885e 0x1ae319806b12be 0x90c12280e9009d) (w 0x227c35888a30f6e 0xaac36186c50106 0x74403587eb02ba 0x95c3ee87e30376))) (q (q (w 0xfb41de87f10bb2 0x1f6413e8215022a 0x29843f5404f8042 0x22e415587b702ba) (w 0x1fb433d87570d96 0x176412b827d009e 0xfb43f880210fb2 0x2382027c11506fa)) (q (w 0x7441fa8a530ad2 0x227c335406b817a 0x13c3f4821512fe 0x1be01087d904fa) (w 0x1fac037806b0f6d 0x25fc44f86c30de2 0x4540dd821504fa 0x1fc401087d904ae)))) (q (q (q (w 0x3ca010c04f0fd2 0x182c3068541087e 0x9d431785e315aa 0x340dd80210fce) (w 0x18b43198482809f 0x1be2f6841680d7 0xada03dc5eb1459 0x20e4a58197033a)) (q (w 0x1f6a042c8e701c5 0x21e41087f7031e 0x4aa050c0b71329 0x28d427640b5816a) (w 0x26aa067c4f50a02 0x13040288821160e 0xcdc19e80cf0602 0xffc30b854f1492))) (q (q (w 0x20442bb85850b12 0x1d9439186df0eea 0x5340ad88b50b72 0xd9c369848f1046) (w 0x1bfc40a82eb07b6 0x119c2d783bd0e2e 0x6a445740cf87ba 0x1c9444f855509fa)) (q (w 0x3ce414860a81a3 0x34208ac3ed1465 0x16ec411881d0192 0x2aca068c88b0b72) (w 0x16442e7411f92e2 0x4ae414871107ea 0x184430685e715c5 0x10fc29e8264826b)))))))) (q (q (q (q (q (q (q (w 0x4de306860b15a6 0x182a09cc4ff1039 0x182a0a0c5e304ea 0x56641385e30456) (w 0x1c431800d0f69 0x194436a805a82bf 0x1f6440a828d02d3 0xfb45a982df05d2)) (q (w 0x1ddc2dc837d117a 0x1e7c413881f1672 0x5ce0568a1282d7 0x6e20bbc5510955) (w 0x1abc11b82430342 0x16920bdc2150d6a 0x53c312417d8be2 0x272a0a7c5ef0492))) (q (q (w 0x6062d488931146 0xfc440a82f701c1 0xdd41f184910796 0x36a0c1c81d0b76) (w 0x19cc05681830186 0x1c344558461086a 0x20f40cf815507c6 0x10d41cb85a90302)) (q (w 0x17a0c1c0ad07c6 0x1a0c07680010a6e 0xcd42ea86e70cae 0x17fc2fe812900f2) (w 0x2c408789d700fa 0x1bcc37686890ea2 0x1c3424888ab0306 0x16a440b88110302)))) (q (q (q (w 0x5541f18435015a 0x175429785f88003 0x83c0ff88e480bf 0x1f64be85f880f3) (w 0xa9a058c6a315d5 0x21a076c29114de 0x173a043c189132a 0x237422385950f1a)) (q (w 0x17c426e410f8c6a 0x2774057802c8253 0x1bdc32d86af1126 0xa54149815b0dfe) (w 0x9c06486f90e7a 0x16c42e9846706ee 0x1cc2016c4270b52 0x99c0f88081016a))) (q (q (w 0x26412540b58436 0x60610e890c8133 0x60e3de825b0001 0x20720c7c1c102e5) (w 0x1c3c01b406d80da 0x206c44d87bc832f 0x163c357823a8357 0x8ec2bc883c835f)) (q (w 0x19c4339889f1126 0x5ce1bb80c902e6 0x6e610a885715e9 0x206a0ddc5411471) (w 0x1a840d180b514b6 0x9a41188189036e 0x196c05281550f7a 0x37456380df0436))))) (q (q (q (q (w 0x1a7c40582950526 0x33c41d80270c9a 0x1dd440b88110192 0x1224028850705e2) (w 0x9e4138b3907ce 0x115c41082af1049 0x3c4004819b00ca 0x20439889e70166)) (q (w 0x122421987bd03e6 0x19ea004c2670436 0x174441280e11506 0x233c32688a30e1e) (w 0x1b7c36b86d90b4a 0x16c0aa84e71042 0xbb43de85cf11d6 0x2d41f6837d05be))) (q (q (w 0x86c004881b117a 0xd9c244805105e2 0x5a2004c5bb07ce 0x22f41f6837d05be) (w 0x196146848905e2 0x154c232820f0385 0x186430d80c50346 0x234c23a88570f46)) (q (w 0xa3436a889f0d62 0x3162ef82150566 0xc0416f82c316a9 0x206c21980c500b6) (w 0x202c145882300ca 0x1dd440b81d10012 0x14428382f10eee 0x209c59c83e706ce)))) (q (q (q (w 0x263508027103a 0x281441084430355 0x183447781bb0a82 0x9e13a85e30c16) (w 0x176447180b51015 0x10641a685f90a96 0x2d641288210b4e 0xdf453f82290b49)) (q (w 0x189431181430906 0x16dc194851b0bd6 0x166c56484ec818b 0x208c55280cf8b32) (w 0x45440e82eb09fe 0x3142a583210692 0x14c42db82f1016a 0x77a05ac8251042))) (q (q (w 0x19ec017804304a2 0x16642e880cf09e6 0x162c0da8afc8087 0x189413d897f046a) (w 0x13fc06488230086 0x16dc178881d05d6 0x14c439087550d5a 0x78a021c8210b4e)) (q (w 0x454117822d005e 0x10e178804314fe 0x2bf413d819104b1 0x15ec2e885830c4a) (w 0x10c20c85f90b0e 0x15bc107854f016a 0xabc29885a71036 0x141c40b88111042)))))) (q (q (q (q (q (w 0x9c41285b706ce 0x1ab424480090d42 0x2639087390eaa 0x9e25281a9035d) (w 0xecc117834d09ad 0x17b416a82650e8a 0x10e2cd85990bd6 0x2d62a3853f04c9)) (q (w 0x23ac258816b0c6d 0x293c4ac40c587da 0x33e38d8155014a 0x1ef413886370011) (w 0x193438780c5019e 0x253c36f86d90d1e 0x19445e880b05be 0x16ec3bb80510b62))) (q (q (w 0xf9c41383ed06fa 0x2640f88150f3e 0x2072032c28d0ca1 0x208c17686d3117a) (w 0x31640a8827103e 0x1f6c0c6800905d5 0x28141dd4009818a 0x134447e853d045e)) (q (w 0x281452340c5859e 0x316062859f0966 0x1224087822d0255 0x31648a80c50012) (w 0x26062850f0011 0x133c303894904c9 0x89459740cf8a7a 0xefc4838265162a)))) (q (q (q (w 0x2c8c09b80cf02b2 0x184c2db80430c5e 0x33a004c0c50012 0x88430481370a86) (w 0x31400484470c6a 0x155c0d384e28013 0xad415c83b28087 0xcac00d80110032)) (q (w 0x167c25d801c818b 0x3860dd87f6819f 0x3c616882cd1649 0x24ba087c0971405) (w 0x104407d412b8bc6 0x4de2de807a81f7 0x169c29885010981 0xe0402b82b88287))) (q (q (w 0x149c4ab40578b3e 0x5a62878afa82b3 0x50a05dc0630175 0x14c4289416b8e3a) (w 0xdfc1d48056831b 0x65e376819680af 0x2b120d3c42912f5 0xa4c0d2415182a2)) (q (w 0x175c20e85f8834b 0x6be10f88f28357 0x6fe411820d0fdd 0x70621385311511) (w 0x1163aa87210089 0x2d020e1c71f0cf5 0x2bf20e3c19b0966 0x108407741cd8946))))) (q (q (q (q (w 0x24ec585839481df 0xb0c2d583e1084e 0x74626d82ec839f 0x6fa0e9c4b1037d) (w 0x136c25e41d5896e 0x77e27281be83b3 0x6fa0f3c4e7037d 0x13c40df41e989da)) (q (w 0x7be27781be83db 0x6fa0d9c4db0365 0x14340df41f58a16 0x80e2dc81be8403) (w 0x6fa103c5c1037d 0x13a40df420b8a12 0x86625c81be8423 0x6fa110c2e9037d))) (q (q (w 0x23ac0df41b18362 0x90648281be8447 0x6fa0b6c16d037d 0x267c0df42439296) (w 0x91e41981be848b 0x6fa125c80d037d 0x23b40df424f93de 0x97e34e81be84a7)) (q (w 0x6fa130c563037d 0x136c58942639246 0x9ae5a681be84d3 0x6fa0fcc1f9037d) (w 0x5e40df426d96b6 0x9be26481be82f3 0x6fa0a5c4db0295 0x41c0df42718f82)))) (q (q (q (w 0x8e01181be820f 0x6fa03dc07b037d 0x136c0a740838106 0x4de09b81be829f) (w 0x1452076c0ed037d 0x83437e41bf89b6 0x54009873104ef 0x162403e400b8016)) (q (w 0xb0c29881cf0b0a 0x4e21385a90a02 0xfb400aca790799 0x73e1fb83b680fb) (w 0x135213fc2e30685 0x93a140c1d30416 0x2c03b42838b9a 0xa1e005891080ef))) (q (q (w 0x3da147c00b063d 0x2c15c40f78016 0xa6600583268523 0xc9214dc00b11f5) (w 0x2c15a429d8016 0xa960058b4a8547 0x137a153c00b0c29 0x2c15d42a98016)) (q (w 0x9be005826e855b 0x41a157c00b0ae5 0x2c32841078016 0xace00584028563) (w 0xca020c00b0081 0x2c03240338016 0x3c600580f080cb 0x3e2005c00b00ad))))))) (q (q (q (q (q (q (w 0x15e00b81c903e6 0xad64ac866500b5 0x53a0dec36b0379 0xafc00e414f84f6) (w 0x20c05b826e856f 0x9be56f881e8107 0x80c10c88c500ad 0x10d40bf819e8573)) (q (w 0xa1c08d417f8b52 0x88451d4025804a 0x16240a14287840e 0x50a15dc2c3073a) (w 0xafe37785831132 0x88412780170029 0x2fc0f240178b76 0x5ee146817a83cb))) (q (q (w 0xb362dd883b1039 0x9ba011c28d0045 0x179c15b42e587f2 0x9ba15bc59b0bca) (w 0x18cc13742e987e6 0xbbe31a826e85db 0x9ba179c3f504dd 0x111c13742f787de)) (q (w 0x5960b2826e85f3 0x9ba17fc44904dd 0x113413743078896 0xc3e222826e861b) (w 0x9ba18bc49304dd 0x11ec137431988fa 0xc7624a826e8637 0x9ba18fc47f04dd)))) (q (q (q (w 0x10e4137432587d2 0xcae21d826e864f 0x9ba198c43d04dd 0x58c137433388f2) (w 0xcd624b826e82c7 0x9ba19bc49b04dd 0x12641374339893a 0x9be24f826e8677)) (q (w 0x116a19ec48906bd 0x122422e433f8912 0xade17482b68687 0x10a02fc5a700bd) (w 0x16c4092404389fa 0x5ce2da8172824b 0x1120d2c5b10349 0x16cc2a240458a62))) (q (q (w 0x9e2d9802686ab 0xac200bc201002d 0x169c04742b18b62 0xd5e17c860c811f) (w 0x8343f142b7856e 0x22419a4359902e 0x67455a4089866e 0xb3c12183110616)) (q (w 0x20e0fa82e90106 0x105c05e813302cd 0xc9c19b83b50112 0x1fda044c5ed06fe) (w 0x2bca099c79d001a 0x179c250419d801a 0x9cc025860f0bca 0x2cc05c87310326))))) (q (q (q (q (w 0x9cc0ca84a083eb 0x90e15682d8832b 0x64c4ab81950642 0x7d441285311042) (w 0x14a405980b90e62 0x1ba406885a4832b 0x20940f089dd030a 0x45c1988409080e)) (q (w 0x255a0fac0a50886 0x90e398838b0486 0x47a0cac38b0329 0x12c09a82ef1076) (w 0x202c0c9879f04e6 0x2cc05c873103e6 0x4d608981e2823f 0x78e20984150b49))) (q (q (w 0x1a9c1fe889313b9 0x9ec03a897f0c26 0x1d6405821506ee 0x12ba167c40d1605) (w 0xb3c0a280770362 0x78c08e806100ea 0x7d41018219026a 0x854064854b004e)) (q (w 0x9cc07e80a501a6 0x1f6c10e81930f3e 0xddc1de83290642 0x47c41285d90b56) (w 0x1cc40f9880b1042 0x76a08fc0b30172 0x58c0b28077038a 0x5962d48b0882c7)))) (q (q (q (w 0x80a0e2c11302c5 0x7d6405888b0516 0x1dc1fe828b0361 0x85406481450476) (w 0x68458880d300ea 0x47403081d7030e 0x7140fa81e3059e 0x16a42ec81650662)) (q (w 0x12d41978243104a 0x2941de8377023e 0x64c3cf827301fa 0x1cc40f9880b043a) (w 0x6543ed80b30172 0xa1c1ad40758642 0x47419d80610516 0x9cc0fa81e305ee))) (q (q (w 0xe0c19081f31016 0x267441383330662 0x2cc05c8731043a 0x17dc00240d3903a) (w 0x105c2a58110800b 0x166425a8219037e 0x1cc40c9827301a6 0xca419080b30172)) (q (w 0x207419983310706 0x1cc40f98331000a 0x34e3ed80b30172 0x160f9804b0009) (w 0x205425a850f09a9 0x18e411e82c51042 0x215c4aa86430cb6 0x1d4435386730e3a)))))) (q (q (q (q (q (w 0x276c2fc8ac1057a 0x109c0b2857f06f6 0x1441285a90bb2 0x2941c580d307c6) (w 0x5bc408879f0eea 0x1cc40f9880b0326 0x6543ed80b30172 0x254a025c35900ea)) (q (w 0x1d5425a84d50b9a 0x276c2fc854b057a 0x176421385bb026a 0x202c05288250b52) (w 0x34e1f1814703e6 0x179c2dd803903b5 0xca4190879f01a6 0x12c0e281130706))) (q (q (w 0x64c1398075103a 0x2cc05c8731043a 0x9cc0b14039832a 0x2cc05c87310326) (w 0x3444a9404b8226 0x1d2c3aa881d07e2 0x17e41ba8377102a 0x176421381650026)) (q (w 0x2d441288210b52 0x202c05281350376 0xf8c0a387db03e6 0x64c3cf82730096) (w 0x65405980b90e62 0x72c0ed404b8072 0x1d608b830d04ca 0x1c9c4138acd13e9)))) (q (q (q (w 0x163c32e828d0d5e 0x854252826906aa 0xd6c18f833a81a3 0x3440d8826300ee) (w 0xdd417b81db00c2 0x14640c385a5024e 0xc8c0e584bb0a3a 0x208428181f31016)) (q (w 0x172c19d4061816a 0xd1408e80fb0672 0x7cc030801b06a2 0x77425040618fb6) (w 0x87403a81f500c2 0xe440585d90b52 0x12c1c58005104a 0x1cc40c981f30fb6))) (q (q (w 0x18613980b30172 0x196c410823d0c71 0x255432181590e3a 0x19cc15e875110ae) (w 0x17e42bf837b0d4e 0x109c0b28ac113b6 0x16a42ec806107c6 0xe40258005104a)) (q (w 0x1dd4052838b032a 0x64c0b788110f3e 0x2e439881f31016 0x6741ac87db0166) (w 0x4413b40058266 0x4613280190036 0x1f6c2a1828b0495 0x1c2f385e504ca))))) (q (q (q (q (w 0x662f487d912e2 0xa5a00dc3591289 0xd6417a403986b2 0x1861ac863e8097) (w 0x1b7203ac3590dc5 0xd64320407786b2 0xa61ac80288167 0x1a4a05cc35911c9)) (q (w 0xd6412c40d386b2 0x1661ac805881fb 0x18f2088c3590511 0xd6413c411386b2) (w 0x4761ac888c822f 0x1c2047c359011d 0xd640dc407186b2 0x1e61ac8078823f))) (q (q (w 0x1a82016c3590059 0x1c3ed80190336 0x1c3ed401992e2 0xdfc1938882824f) (w 0x4d6208833c8267 0x4619583070021 0x962f980f50049 0x3d617282f705d5)) (q (w 0x206a0a2c1eb1035 0x1e20b1c863000e 0x8844d94165852a 0x154403c416f840e) (w 0xd1c22f4187873e 0x3d417281f8832b 0x11841b1833481eb 0x15544c2856f0363)))) (q (q (q (w 0x71618c83c88373 0x72e18c82f7078d 0x1fe2f689b300fd 0x22820ebc59f049d) (w 0x520edc27d042a 0x44a0eec5a3043e 0x83c0d1801b14b2 0x78e41c81b703fe)) (q (w 0x31c11a8285104d 0x7ce094804083d7 0x7be10581d303dd 0x2ec15983810e01) (w 0x7d613982f303e2 0x7d20fcc15d0f69 0x57c0a987d505fe 0x54e0a381f90f6a))) (q (q (w 0x6da0c8c1910bc1 0x2ac06c81490226 0x47206cc10d0216 0x160c26084010592) (w 0x17e02f86870bf2 0x18400d86d104fd 0x62a085c0c9018e 0x8e42a9812d0166)) (q (w 0x2ce2e989a10c32 0x46a04cc09b0131 0xe04148409b81f6 0x43607881d081f7) (w 0xa7414783430189 0x39c04a411b8532 0x17640e184c0812b 0x13dc25285a70a62))))))))) (q (q (q (q (q (q (q (q (w 0x1de03b837081cf 0x1692096c2110c45 0xb9413841498296 0x179c1bf89088297) (w 0x1d7c0dc418b887e 0x1c9439484190e6a 0x140c2e9837310b6 0x72a0dcc1a90a62)) (q (w 0x1a843eb41c386fa 0x88c179826c83eb 0x7e61de82f109fe 0x9840bc85190495) (w 0xf3a0f4c1d303d2 0x8ac154420789fa 0x5f2121c3f702d2 0x10c40b0417d83aa))) (q (q (w 0xdec28b808e82c3 0x4f409a408f8b12 0x4942358130826b 0xba40994125818e) (w 0xdf419283b48263 0xb4405f83b68267 0x98e217897a84b3 0x4960a682950249)) (q (w 0x5ea00ec3f70039 0x287c0f6414d8bbe 0xc94032417b8b4a 0xdec1bc811c83db) (w 0x1194515426d872a 0x7b61be81ec84ef 0x9e60d485810371 0x228c17381ab00bd)))) (q (q (q (w 0x17e21388930682 0x6442a7810b0161 0x1a641cf81ad041e 0x6a42d986a70e4e) (w 0x24ea058c4a509fa 0xddc1618395057e 0x22c030410b87ae 0xa4c14a820f00b2)) (q (w 0x162c0da84c280c3 0x37c030897f046a 0x1441ef80c901ba 0x6a030c5010d0e) (w 0x22e119820f0322 0xf9417e81bd0601 0xce20d5c0510a02 0x10c408b41ad86c6))) (q (q (w 0xf40a180af0152 0x224c1a08053072a 0x98a01ec2c306ee 0xe52029c15514f6) (w 0x159404740a9811e 0xc0436b88930682 0x14141f282c312ce 0x1594054408f80a2)) (q (w 0xf9416188930682 0x5ac3a840a98a0a 0x14c449d85f90b12 0x29420a1c2c30ba6) (w 0x16c414a80d30226 0x69c4f980da82d7 0x2cca06dc155015a 0x6f62dd83ed06fa))))) (q (q (q (q (w 0x173a119c0230e95 0xcea13fc5bb05ee 0xa741a1410f821e 0x169c0664285851e) (w 0x1f2c4358867019b 0x2a8a144c15d03b6 0x208412d85030a62 0xa3e3de88250fb6)) (q (w 0x95612b82550e6d 0x1e62149c2890f65 0xa4c14487af019a 0x26dc3ec828f04aa) (w 0x7640b780d5027e 0x102c2d281af0946 0xd1c1a183290812 0xa141c083b71542))) (q (q (w 0x251c03d40cd8716 0x1e6c3d787b50b4e 0x5c43640d58f66 0x1fca09bc1d5026e) (w 0x227c09b894d0042 0x9f40ed82ab0d86 0x3c406a815d042a 0x35600383b71542)) (q (w 0x32e06a82570195 0x14c42ec85a711fd 0x1f6c410850306d2 0x114c3ec80cb104a) (w 0x3ec1db82bd0546 0x170c2e580cd0882 0x66c115822f044e 0x10640c481990326)))) (q (q (q (w 0x61c11080148197 0x424072881d01d2 0x73c05280b71426 0xcb41a3881507ee) (w 0xd0c12d81550146 0x1c9440887750f7a 0x1d5c344864d0e96 0x176420c85a70bf2)) (q (w 0x563cf88250a62 0x9641db89831029 0x7c44f387310b96 0x1ae2066c79f017a) (w 0x874122807f05be 0x2dc509829d103a 0xa6a03fc79f014a 0x5ec10e821f060a))) (q (q (w 0x128c25288c50402 0x102403f8aa3039e 0x205400a83f704b2 0x3343de825b0146) (w 0x20ac2db879f0196 0x19343a587250a06 0x17e43a886d90eae 0x14c42ec84190b4e)) (q (w 0x29c08b407f904a 0x854509873b083e 0x2c440aa832d13f6 0x1ef41a1825107ba) (w 0xe9c5438231103a 0x168c1ba837d06fe 0x1d54326871300fe 0x169c29885f90eae)))))) (q (q (q (q (q (w 0x1e7c3ba80cb0832 0x2c5203fc8250bb2 0x6f2066c37f016a 0x20741f681dd1662) (w 0x1e7c40a81d109fe 0x2dc15640d58b6e 0x92c06a80e582d2 0x2072074c0cd016a)) (q (w 0x74415a8a0b05c2 0x1e7c12580e5102a 0x23f425a829c81cb 0x9640b4850f016e) (w 0x14a4553881507ee 0x1ef412d815501ca 0x33407484050882 0x32c20c807f1042))) (q (q (w 0x1fe415879f104a 0xa940e480f700ad 0x99c4ca81e50bde 0x1fc3ed40cd8436) (w 0x20ac2db80cd0fb2 0x843cd407f8196 0x13c3cd402180fe 0x84106807e809f)) (q (w 0xd341a781e08043 0x46c0e480f70686 0x26540f280a1075a 0x64477407f84ce) (w 0x32e2d986fa8033 0x336064820d1039 0x189447c813d00d5 0x17bc13387c70c5a)))) (q (q (q (w 0x84c10a827b0fb2 0x16cc066823b15d6 0x6a4547888b113e 0x7d4392839f0a9e) (w 0x85401c406b840a 0x7ac064823b15d6 0xec44f806b10da 0x16cc0d48725151e)) (q (w 0x51201dc503094a 0x7fc00d406b801a 0x83c2d385310d0e 0x6e0d485030322) (w 0x16ec44580071039 0x1ebc006882081cb 0x8601081f481d3 0x3244bf83d90f25))) (q (q (w 0x1c41040f786ee 0x3d4111410990f6 0x4de296807881eb 0x4f63cd820d0f3d) (w 0x7d20aec1c703e9 0xc1c39941698336 0x8243cf416f8656 0x4ac2a0816e82f7)) (q (w 0x1ed4177814104ea 0x5ec0fa879f000e 0x5ee13a81f482df 0x86c5a981bf0499) (w 0x1e613b8078830f 0x6ea0acc15903e9 0x9d40a0860d0656 0x6be13e89248337))))) (q (q (q (q (w 0xc942df83190795 0x6ee40d881d06fa 0x2f40f889e7054d 0x640fa40bb8176) (w 0x6fe25d829e8033 0x8d20e3c35303e9 0x44e563811302d6 0x7d20b5c5e90491)) (q (w 0x6640fa41d584e6 0x64e0c981f48333 0x7d20ecc26703e9 0x7240fa41e183c2) (w 0x18e03181f48393 0x7d20f5c54103e9 0x11dc0fa406780ce 0x89e4ca81f48413))) (q (q (w 0x7d2122c78503e9 0x242c0fa42498cc2 0x9564f381f4849b 0x7d212ccaad03e9) (w 0x19140fa4267950e 0x7c60f881f484e7 0x7d213ac52703e9 0x2bb40fa427792ea)) (q (w 0x20604081f4850b 0x7d2020c04103e9 0x6040fa41198232 0x28605081f48303) (w 0x7d20dfc1bf03e9 0x2d40fa42898a4a 0x2e00581f4816b 0x7d202bc05703e9)))) (q (q (q (w 0x7940fa428f8572 0x7ce0f981f483cb 0x7d202ac05503e9 0x5040fa415382a6) (w 0x1fe03f81f48283 0x7d20cdc19b03e9 0x5a44bb40bb8176 0xa2c0e387d883eb)) (q (w 0x6a442d8419055e 0x71e2cd81f50212 0x7d61a4834d0765 0x74440a8a0b0271) (w 0x9942a58131081e 0x1f6c0e3851d03ea 0xbcc003879f0b36 0xf2c1b1810e8263))) (q (q (w 0xb7c17586d505f6 0x103c20483130046 0x14428381e90fb2 0x46415e812905aa) (w 0x82c0b48281102a 0x17442cd85990106 0x1c17987db0f3e 0x7640e481e08107)) (q (w 0x3142fa83490696 0x3162cd83b3055e 0x80412d82330a91 0x17cc087c2db0fb2) (w 0x4662e885990642 0x31419185f1021d 0xecc4fe822f0232 0x17442cd8599076a))))))) (q (q (q (q (q (q (w 0x172401140c58212 0x17c43ec85d10b32 0xc3c2fc82650e96 0x169c0628419064e) (w 0x4c404181090a62 0x1c3de881b05e6 0xbcc1da410f8ba2 0x8c208cc2ff017a)) (q (w 0x168c1c083bb0066 0x46417f80bd03e2 0xca08cc2f303aa 0x39c12741298326) (w 0xb4416b82eb0212 0xaf41be859f01f6 0x4c613a84d281cf 0x168c2cf814d104d))) (q (q (w 0x1ed40ed886c838f 0x71c0edc00702a6 0x42433d81c78eae 0x266c2ec80e70262) (w 0x89c12887d90b92 0xbcc1dd81290462 0xe041bf85a30b3e 0x71c2fd40e786fa)) (q (w 0x4a64cd81930bb2 0x3e60ec81c901f1 0x4c62d385310251 0x4c40e3c2570ea5) (w 0x56408480f90fb2 0x46415283a90326 0xdf41c0837f0b46 0x94409487d88263)))) (q (q (q (w 0x3e62d1818101f2 0x209c3ed8b570045 0x17fc3a5889f03b6 0x1f6412885c90bb2) (w 0x3ec0cc81e50462 0x42429885a701f2 0xc3c1d280e302ba 0xdf409880e70832)) (q (w 0x167c2d1837f0702 0x7b441340e78232 0x54c13e82aa81f3 0x11d44134129800e) (w 0x1d5c44f86cb0252 0xc4c0b141298e96 0x17ec2ff85a90832 0x8c29480b50e96))) (q (q (w 0x209c2e981d30496 0xf2c40e41318406 0x8c06180c90b3e 0x246c3a5812908c2) (w 0x42429885a70cf6 0x209c2e9879f0262 0x80c1778175104a 0x26a094c5cb0b92)) (q (w 0x3ac1e58317063a 0xb7c07b8063103a 0x168c127881b0e62 0x60408c82550b42) (w 0x4a412881c70462 0x20943cf85c90b96 0x8541468b3905de 0x8fc3ed828b0406))))) (q (q (q (q (w 0x73204dc175104e 0x1d2c3a880230e3a 0x25fc05940f78516 0x472059c89f11a6) (w 0x1c642958687047a 0x206c3fc84210166 0x19ec2fc81c70232 0x140c04685c901ee)) (q (w 0x42439885310b4e 0x6240b481990326 0x1f6c14582030136 0x2ce43ba88110f3e) (w 0xa3417788250ba6 0x26e0ba8215104e 0x206c3ed82c30355 0x7bc40a80f90212))) (q (q (w 0x20740d0854f02da 0xd439f80c301ca 0x25fc42b82370c32 0x227c46986d908ea) (w 0x174c3cf874b0ea2 0x209c2d882ef104a 0x1ef201ac1af042a 0x1692059c9d7000a)) (q (w 0x1d9439f82030106 0x42400584b5029a 0x71c398867b043a 0x46405b80bf045e) (w 0x6bc01a80b302c6 0x209c2e9809b0b62 0xd60ba82ef104a 0x205411081d7050d)))) (q (q (q (w 0x1bb438e83730576 0x20743a587510e4a 0x1f6c298817f0bf2 0x10d405285a90ba6) (w 0x2745a382908107 0x17cc05a409b8b3e 0x1212059c5a509a6 0x14b40b284d9057a)) (q (w 0x1fe42fc868d0a52 0x1ca444988a30ebe 0x13f42aa88c10e4e 0x26c05984a303a6) (w 0x1eec21a80830212 0x294002822f0f7a 0x1dd4408879f0436 0xe2c41385d30fb6))) (q (q (w 0x152041cb390b52 0x106421a87bd004a 0xf642368252804b 0x154110881c80ab) (w 0xb2440a807502f2 0x1a1c31d84a30b12 0x130c29583691122 0x1c9438e8373047a)) (q (w 0x942fc874b0ea2 0x14c42818731011a 0x21c0c081090332 0x170c0418285044e) (w 0x86c2d485c90b96 0x1dd4408879f03b2 0x174c01a87d90fb6 0xbbc0ba8825104e)))))) (q (q (q (q (q (w 0xa3c152808680ab 0x1c9438e83730986 0x76410d874b0ea2 0x1d63ed85030082) (w 0x9cc15e827b04b9 0x106415783b3020e 0x14c42d380750bf2 0x1042d281090946)) (q (w 0x4642e1810f01ce 0x174c02a881b05e6 0x7640ba8827104a 0xbbc01a87d90436) (w 0x169414780fa806b 0x41c062821b03ca 0x94412d84190fb2 0x169c0dc867b0bf2))) (q (q (w 0xbcc01a84bf0a62 0x2072020c5d30bee 0x1f641e181f3037a 0xa2c0d4881503a2) (w 0x1f6c3cf822312ba 0x99202ac5cf09ea 0x5f41938075861e 0x2072041c37d022a)) (q (w 0x1dd4408808300c2 0xa92030c5a70a62 0x21c0f080c50392 0xda41a4830f0312) (w 0x18415e82db005e 0x1e7c10d81d903ca 0x20542fb85cf09ea 0x1d2c44f81b904be)))) (q (q (q (w 0x1d4438e87570c9a 0xbcc02a81090082 0x1f6c08c87bd006a 0x25fc40e4061904e) (w 0x1f640f68215035e 0x97c3a5889f00c2 0x15408481b90082 0x1f6c3cf8827006a)) (q (w 0x4643de82f31672 0x62c07086108083 0x5ec00c82b705f2 0xd41798041104a) (w 0x17940f580f28083 0x460bd80910022 0x9c440a83e50285 0x1f6202ac5a904f2))) (q (q (w 0x42411182850516 0x209c3ed879f00aa 0x42c0fc810880c3 0xbdc172881d102a) (w 0x2d426b40838b52 0x28ec4d9859f032a 0x74440a83c3103a 0x8bc111895d0352)) (q (w 0x18427a8109000a 0x106404185cf00aa 0x4441287db0f3e 0x10440d8035104e) (w 0x30405a8b428107 0x28ec2cf809d0706 0x74440a83c3103a 0x8bc111895d0352))))) (q (q (q (q (w 0x1540308109000a 0x206c3ed879f104e 0x77202ac5cf09ea 0x26e111827703a2) (w 0x1f6438c81af0561 0x6240128385098a 0x209c04082310e62 0x1ef40ea80050302)) (q (w 0x20541618531086a 0x19436a82fc804b 0x86c0ee87d905be 0x26c08480250b46) (w 0x173c27a88271672 0x10d43de81d5000a 0x1f6c40a805107ca 0x6c418040258f3e))) (q (q (w 0xb0c37b86d70e7a 0x20740fc8109007a 0x20541f28051004a 0x16a43ed87750f3e) (w 0x173c27a80831036 0x44412804100aa 0x6e40844025806a 0x1f6c012895d0296)) (q (w 0xd44138011104a 0x11840a381ac804b 0x1b5c39e80df0602 0xf416186f70ce6) (w 0x7e402885070212 0xb9440e88150192 0x20c01283d305ee 0x1e7c020881b0b52)))) (q (q (q (w 0x4441287db0eea 0x9cc3984025806a 0x135413d82d30132 0x20540ec816904ee) (w 0x13fc3ec8109089e 0x39414581b90192 0x164410185c50b8e 0x174c01285930b2e)) (q (w 0x1e7c3ed8011104a 0x460ba8035104e 0x48c1b581ff00b1 0x2b439e80df0602) (w 0xe6c37b86730dae 0x341bb80c9007a 0xb0c02883e50b52 0x167409681dc804b))) (q (q (w 0x1a3c16f82fc806b 0x22441c287210396 0x8c404081890e62 0x442db80050302) (w 0xfc137403d8fb6 0x23c05483630ce6 0xf43de8435015a 0x9fc18c82f7006a)) (q (w 0x1442988025103a 0x205442580e907ca 0xbb42db814b01ea 0x1dd4408838b0022) (w 0x962d4800d0fb6 0xb7c311859b0395 0x16dc1cf86b90a9e 0x1f6201ec31905da)))))))) (q (q (q (q (q (q (w 0x6c08f8235029e 0x2ba41a0820f0322 0x1cbc39386af0d3e 0x16cc17685b7007a) (w 0x1d8201fc4fd0352 0x72c1e4859b013a 0x16dc4ae809b03a2 0xbdc008831905da)) (q (w 0x6e00d823a8083 0x84c357869f0682 0xf401f872f0e4e 0x2044008804101d2) (w 0x1f6c01281a90b66 0x2a74013403f801a 0x1ba2013c2130436 0xec38c40598076))) (q (q (w 0x1411881891526 0x9c02c819f0f7a 0x2054172895d01d2 0x20741bb80c909fe) (w 0x1f6c2d48025007e 0x16dc09e800d104a 0xea012c01105da 0x17640684027877a)) (q (w 0x166c1bf80570fb2 0x21201dc5a706ea 0xecc193830f168a 0x2fc05b87310076) (w 0x62415e89910452 0x13d42db8a930982 0x184c17682f30c3e 0x14c42d387db0022)))) (q (q (q (w 0xf440e403b894a 0x1c64013c725004e 0x1f6c3cf80110076 0x20540fc881c8077) (w 0xec410895d0082 0xbcc00882ed0b6e 0x1f6201dc7db0f3e 0x29c06c8087023e)) (q (w 0x3fc08080a50156 0x54406e81050206 0x1934344869f01be 0xf63ed88110f3e) (w 0x283c2ec825b1501 0x62404382310fb2 0xfe41085310b4e 0xedc020c19901f5))) (q (q (w 0xfc1b482bd1322 0x1d5c39188210302 0x18ec04a803880af 0x8e41e0846f025e) (w 0x162c2c481ff041e 0x2bf429582c70582 0x169c34385b506d2 0xdd452240398a62)) (q (w 0x176412d865d0c02 0x17bc1474059842a 0x8540da823a8103 0x19cc01c80810fb2) (w 0x2fc05b80dd0e62 0x1c8c02b80a50452 0x13d444f86f5007a 0x1dd440886130c3e))))) (q (q (q (q (w 0x1f6c02881190f7a 0x16d417982231042 0x20543cf83df0192 0x44176803b04be) (w 0x29c01f80d88073 0x40c07f8101014a 0x37c0a880dd020a 0x19c434286970e96)) (q (w 0x13d406483df0072 0x1ef440886130c3e 0x14417982230232 0xbb401d825f102a) (w 0xe63cf87db0022 0x4fc1878167066d 0x18a413285ef111e 0x22401a807b0b4a))) (q (q (w 0xc641be821103ce 0xe40dd881d0386 0x4642db88250076 0x940a282f30c3e) (w 0x96008861305da 0x4401ac20d009d 0x222012c0250073 0x1ac0cd403b8636)) (q (w 0x944b8835702de 0x9600882ed0c26 0xb9440e89e51029 0x20942ec825105ee) (w 0x2b40ec87d902f6 0x51401281d50f7a 0x71201fc0390f3e 0x13fc50e881d0186)))) (q (q (q (w 0x74440a83e500a2 0x9c3a540578352 0x257441085310c02 0xbb42db826900ae) (w 0xb0c0c640278b52 0x3d440a882107ca 0x1f6c10a80270296 0x2b401f861f09ea)) (q (w 0x20943de85d9086a 0x184c0a280390f3e 0x5ec128801105da 0x940ec87d903aa) (w 0x30c06481ba804f 0xf0442b80768073 0xdd440e8b1113aa 0xeec1da8a7f057a))) (q (q (w 0x180420c8423086e 0x227c37a83411146 0xbcc06e86710ce6 0x14c42d385d91022) (w 0x4cc03d8074807f 0x1d41da405786fa 0x227c01e406b80f6 0x163a01ec74b0eae)) (q (w 0x41408b80df0c9a 0xf43008423086e 0x2ac053806b06ea 0x207458883df007e) (w 0x1442d3853100ae 0x97c11188151042 0xbcc30f84f50076 0x17643ed87750c26)))))) (q (q (q (w 0x16dc1768039042a 0x16201ec38b0f3e 0x169c2528531147e 0x4e201fc8a30682) (w 0x257406a881506fa 0x8ec353803f1042 0xe401e82690352 0x20943de87db042a)) (q (w 0x16dc01d838b0f3e 0xbb4179861f09ea 0x89411680350c26 0x5ec0ea81d90fb2) (w 0x44013802504a2 0x3ec1528b208023 0xfdc15785a30b36 0x1a404f806e804b))) (q (w 0x1f40e880cf0902 0x38a013c3ed0b3e 0x4ac56a843f03d6 0x5ec2f1862f0282) (w 0x73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37782510914148618087931929),(2,86321662697516),(3,1040449),(4,1139536614303375424),(5,69218862436262611849871404),(6,5704785945),(8,786476),(9,563005485268770889),(10,2810228769588254195559376613028329979751391273),(11,8338901217047823851622),(12,1153060608197230636),(13,3969954644657404320315379031032867910150570009),(14,8634067138275155001545),(16,77682892884746132773412908),(17,1022612829947937540305115201595),(18,1108006468908032162),(19,5172623584045162164115466127294567),(20,973128469113632278444939690020),(22,314474552489409757186994937862),(23,125357748953229),(25,108312969625746),(26,2089025),(27,106390158035981836828803097),(28,9408979023551821922348),(31,69290390808163368657257502280455249949),(32,959382730180935724),(33,13208400238161615511593),(34,129359674907256837367996452),(37,767561210186944487563095834628),(39,17113292840),(41,309514329519457984369934909448),(42,5192925806431692456281528508874796),(45,12101501001654193168409),(46,3800484181233600184361),(47,38091780377420530408509117333757692326060186869766),(48,5192925797362239660146475206705196),(49,86321126219820),(50,1022603762377029114618652311611),(51,56825786153548742919225388),(54,4340722886590417388353963061092372),(56,3969690553638714943402758307590014266570227716),(57,139650795815057),(60,519972560543223769791171872226908334964742),(63,623988580810520605512071651372),(69,49183545464724504607332350068045062167),(72,9445872497403911209004),(73,102762421346443917250895892),(76,9224227824150619791507),(79,1269911),(80,959369535974170668),(81,37782658542149351095115801),(88,4638903492812310231568755157552476483903234054),(89,40878466956459060329317597273959956524),(90,1067479020398444588),(92,262470491963644309505084358662),(93,66498779238546905515663404),(101,68626385290013864731772837536035389478),(102,117650495840279),(105,1765480877145587718),(107,141304223744064),(109,29319698135461681105674262),(112,1139541012482883628),(114,2023510),(116,15301640277),(117,6936682919879349780620),(118,9445881512850175049830),(119,102763306875729497698246676),(120,1053962173867958469),(125,117112149655684),(126,6287839150930852826277568493780996),(132,17047519332),(134,8634058128326181560423),(136,1783460091014545414),(137,28319716500493599397737305777918649312491612454916),(138,120960709206212),(139,30529029805961730265759748),(141,623987069653133492836201693281),(142,262470491963644302907209203716),(146,15976740424304073891865),(147,1040424),(149,140204712886460),(154,139652943274081),(155,309517956370685810495826673670),(158,24),(160,1153061709319864364),(162,1736788),(164,619044377325380064257842102375),(171,3726679198787327729689),(175,17047388225),(176,102763306844202650837819412),(177,17047388244),(180,15369281580),(181,9334908288592877338794),(184,102762974748764476987908121),(185,3579060210199028801561),(187,13208400240362920927302),(189,16980090924),(190,9076856545638803193958),(192,103365032968236),(193,47152719087884862596014105),(195,5132068674100865874852698328875111),(199,4612122915425703141401),(201,11074297900),(203,103065612032041606598361113),(204,11074052140),(206,696385),(210,227057674346537),(211,106389051190801168848887833),(217,131407344418919),(223,8670771446647633502252),(224,940937193163697187725156982804),(231,959382182841319572),(232,13423403111),(234,12684861484),(236,12685107244),(238,1108004270018969779),(239,131407277744230),(241,3300891422915415232864964866741520109779615748),(242,117110538805292),(245,139104127639596),(251,84628386370159656816549908),(254,117110539059357),(256,15638012006),(259,13208440778806813835305),(260,139099160870956),(268,15235047526),(272,118210990497894),(275,102815344263212),(288,7969961829224621981798),(289,125908377215124),(290,65893984296366659362512940),(291,140751918407782),(292,1157564207824863276),(293,129757741351014),(294,1139538264443338796),(295,1044959371652776038),(300,66497819868234687204917292),(303,140751784190054),(304,76775866397583089014980710),(305,106390084249003342497554457),(307,959364588171927596),(308,7986798656),(309,9335160516012076843110),(310,3791284592382594393244929773927636009186541572),(313,9224227824150619906092),(315,1031427680707444780),(320,125907236061286),(321,1017932826086228070),(323,7969961829224621973606),(324,76473782453573927482712108),(325,69825901060137),(327,619034401879402659165699358764),(336,127243722645510762393255972),(338,9224480039473044013205),(343,990910679573217442),(346,29319845655365578500866073),(358,9113263582895803949081),(366,574473094970082794893887996036),(369,179226167279687),(371,102762974726248130400165907),(373,14362935495),(388,74357535088955371766227094),(393,990912329042010260),(415,8154442781860312612961),(416,3416421),(417,9298154428527721807969),(436,13134644787616005259300),(441,1612358492500041769),(457,12618144956902162473030),(488,1157546064809181332),(534,106390158035981287140532256),(537,3579051196402905620505),(555,1139539363417530432),(556,519972560543174243121513048712232929722374),(581,7748752016770343704972942597906520),(610,13134568226422339960868),(639,463918595274252313),(661,13134604256868827963428),(782,14093884494344469831742),(783,140753059381374),(789,1396220894757929001),(796,14499438098204019703812),(797,14647012050793696116740),(801,84628386437713650757304337),(804,3481897),(805,3514709),(806,3547417),(809,15200513451097743081492),(826,3449113),(829,1711436586065633340),(835,107598678076773038303813667),(845,3449129),(847,3547433),(852,3449143),(855,3547447),(857,140752858046665),(873,572013784035156041),(877,3514711),(886,3449173),(905,3514721),(910,3449189),(911,3121509),(914,3383655),(916,3449191),(920,89070240825408),(926,1540282755446382617),(929,990909029164671124),(941,11437733491714717794329),(989,116559172567189),(1004,1523770),(1020,1711436586065502285),(1045,141304291885153),(1046,140753059373257),(1053,572010484828954649),(1056,139105066909760),(1061,125357748199465),(1067,1396180759630569497),(1089,8449599696438547857609),(1093,2023550),(1097,3416405),(1099,9408947483511157735574),(1100,3481957),(1101,30528955996465789566951449),(1103,3383607),(1105,3416445),(1121,13208395738412560998441),(1122,9224480046622621474994),(1123,3449175),(1129,3383679),(1146,77682892722613247452635286),(1159,881483732180314377269017051172),(1163,12987070831176964055057),(1180,7221379649562506678158901750562836),(1190,1396172513494843433),(1191,99135496273106796059893768),(1192,8560320698774203957381),(1193,583965419778733641544080756008708475133972),(1196,12986944727637813362713),(1198,1153056759906762953),(1201,17046683713),(1203,19275915537287626663686616996913905672),(1205,102762974748767778006278164),(1207,2080894),(1208,16980598910),(1215,1396163717401821209),(1228,14020088509750864994333),(1242,102762974726247580644352020),(1249,9445881518899032973502),(1265,37782510914153565823148057),(1268,38386973832974676936507417),(1273,2892057),(1282,1139539363417989184),(1283,2941281),(1287,990910679572963476),(1289,10330613578271906013204),(1290,1148557008368713906),(1309,9076770979996205891733),(1313,38388006981253792948486231),(1318,7708197100478817945883887130083396),(1343,120960709206164),(1349,65289853477492265904668805),(1352,13134604257418516668452),(1353,1603350193733672996),(1363,37782916796566383028838425),(1376,126035128867282862048190484),(1385,1153060609606656188),(1388,1053963823135039635),(1394,4686036001307275001897),(1397,1396172513494769686),(1406,107598678076771388835045412),(1408,68916741670855888258506900),(1416,14362271808),(1436,17046626368),(1438,9408695264887715373203),(1448,574473094970082794893888233608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1959321 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8c201dc5ed1189 0x2f401ec1810082 0x17ac086404183aa 0xfb408a85a51476) (w 0xee01d837d14fe 0x15e0cc819301f5 0x16605e804107a1 0x1a605f81991515)) (q (w 0xd6003803512c5 0x194035c70b12b1 0x97c1be83ed102a 0x49c41d828b103a) (w 0x20ac3ec88271672 0x1e7c0aa8825085e 0x1d615a881480df 0x19416f86d5129d))) (q (q (w 0xfb40ee83e700a2 0x20ec12f881d102a 0x1f6c59c85a30516 0x20ac03787bd04ce) (w 0x44413879f059a 0x982032c7d9006a 0x2054369821902fa 0xe8c2e6881d05d6)) (q (w 0x209c2e383ed07ee 0xdc4f98a1280df 0xc0c03a403782aa 0xdf41d98a3b05be) (w 0xdc40e80e50b9e 0x554217882b00de 0x1cc4413879f104a 0x1fc3ed87bd014a)))) (q (q (q (w 0x7940fe82270142 0xd400880650436 0x1064572825e80cb 0x8bc1f68a7f1602) (w 0xf742d38a4280df 0x96441d87d880eb 0xee43de83f7005e 0x1d420c842f076a)) (q (w 0x1f6c415806f103a 0x209411781090e62 0xd400888270f3e 0x15c0c9819902d2) (w 0x8c035405780ca 0x20542d085df0516 0x79403482310fb2 0x209c09380bf0332))) (q (q (w 0x11543de81550832 0x172c2e480110f3e 0x1144420860b0b86 0x15c21f80e102f6) (w 0xf2c0664065806a 0x27c09a827b15d6 0x1cbc0c382450d5e 0x9ac14583730fb2)) (q (w 0x1e7c07d8731043e 0x281441381270022 0x172c00481090b86 0x5ec22888410c16) (w 0x15c01a843f01c2 0xe9c2d2400980ca 0x24104821d0976 0x384420860b0b86))))) (q (q (q (q (w 0xd421f8451140a 0xa22004c05702f6 0x7da032c3290bca 0x205414580230ce2) (w 0x17442f4801d0fb2 0x19414485990b36 0x19c09d8072803b 0xa2c3ec818702d6)) (q (w 0xdfc4628219030a 0x64c052801d0bce 0x209c093800f0412 0x55412485c30b92) (w 0x2404880590f7a 0xd43cf805702f6 0xa9401e400f8022 0x172c00782af0b36))) (q (q (w 0x5ec00480910b86 0x283a007c057006a 0x2442e5800f0452 0xd402b817b0012) (w 0x3e4f981f68013 0xd9c0aa82630fb6 0x1e7c41287bd102a 0xd400883d307ee)) (q (w 0x256200ec0bd014a 0x2c441400f801e 0xa3c31582728017 0x17e43ec85870ba2) (w 0x19cc44f88a31332 0xea02bc42f0ce2 0x20741be8287004e 0x169c29880571426)))) (q (q (q (w 0x3c40a800b1042 0x1ef40aa842f0fb6 0x46c3cf8825045e 0x2dc05e8229003a) (w 0xd400880a5017e 0x2e004812b0b6e 0x763a1803d0771 0x2ec0908169005d)) (q (w 0x1b7c32680df028e 0x14402987bd0602 0xf7406483670a0e 0x20943ed881d102a) (w 0x4ac01a80110f3e 0x16dc0c0802514fe 0x2c00e82bd0012 0x2c42e885f88017))) (q (q (w 0xda438e83410ea2 0x209412f85a70a62 0xbc428180390042 0xcc5808821043e) (w 0x16dc008818902d2 0x1e7c1d282bd0832 0x241d587751022 0x14c4526401d806a)) (q (w 0x7ac50240278b4e 0x2094017c62f0282 0x1b5c1a088a3004e 0xf9c1b380510602) (w 0xb5c40a88211096 0x8c410f873100d2 0xeac3cf87db003a 0x2401a8011057a)))))) (q (q (q (q (q (w 0x760c0800b0832 0x9e0048035005d 0xbac40e84ff01d9 0xedc0e783ed102a) (w 0x168c020402f8fb6 0xc8c1948343005e 0x9c01080350f3e 0xa0a017c0090022)) (q (w 0x2054175881d09fe 0x168c1db81cf07da 0x1e7c00e81810b42 0x1ef2019c0350fb6) (w 0x1c4c1b3826315b2 0x11439883d3102a 0x6641db81cf0b4e 0x8c401e88210312))) (q (q (w 0x2094017803304ee 0x443cf87db004e 0x6040058419006a 0x17b4058401d803a) (w 0x9a4410803f002a 0x3c40a825f12ba 0x1f6430f87db09ea 0x1fc010882502aa)) (q (w 0x1dd411780270f7a 0xeb41d3879f1022 0x106400e80a5017a 0x184c01a80110016) (w 0x8b4005c0090b6e 0x2c443ad81be802b 0x9450780f1103a 0x1e7c1dd831314fe)))) (q (q (q (w 0x19ec3a5889f07ee 0x242db82431042 0x5ec41282510bb2 0x1f6401a8015042a) (w 0x6a00ec00b03b2 0x8412f82690352 0x20443cf8215003a 0x1a7c3a5889f0fb6)) (q (w 0x19ec3a8871d0eae 0x5400482431042 0x9440ec87d90bb2 0x2c0bd88250022) (w 0x26005822b006a 0x26643ed85671185 0x92c39288a309f6 0x14a4385870d02d2))) (q (q (w 0x28c55389591042 0x5542178009102a 0x1f64412879f0f7a 0x9440ec817b03aa) (w 0x2600880350016 0x75441280010f79 0x2542000c25102f6 0x225c40e400b8a1e)) (q (w 0x74427f80b5104e 0x205414084d70516 0x1fe409b85f8802b 0x1b5c44f88a310ae) (w 0xc042bf83790daa 0x3ac00a82bd12ce 0x17644f187bd00c6 0x1dd440884270b52))))) (q (q (q (q (w 0x144283836707c6 0x932005c00b102a 0x2c41280190b92 0x168411387d90fb6) (w 0x8c410f87310b2e 0x2440d80010302 0x194a005c0110f3e 0x207418480cb0186)) (q (w 0x80425281a902e6 0x2b40aa889b102a 0x38422b84050f7a 0x1724048860b03d6) (w 0x5628183e30b9a 0x226c40a882d00d9 0x7ac22b87bd015a 0x16ac048860b0832))) (q (q (w 0x88402d88148037 0x93c40e86d505be 0x177c145883b0046 0x1f6c00a801b01ae) (w 0x884127401d842a 0x25fc4a6881d0402 0xb9c343863b0222 0x1d4448b86ed0e3a)) (q (w 0x17c2fc86a70e1a 0x109c2ec8531102a 0x140c00e88250026 0x7c00580e90b56) (w 0x16742d1821f0e62 0x85411885a10b2e 0x1dd440882270fb2 0x43ed818107c6)))) (q (q (q (w 0x443cf80091036 0x1f6413d8b3c8017 0x15ec2ec87bd01fa 0x17e405680af0b0e) (w 0x17c35384270382 0x140c1f188110a62 0x5a00ec7750b56 0x1c745488afd0946)) (q (w 0xe14415801d0ea2 0x14c42fb83f1105a 0x245c3258013102a 0x109c3ed80450e26) (w 0x45c15040178b56 0x118c00e82c90ea2 0x1cf44138395015e 0x20440168377136a))) (q (q (w 0x23428183e30eea 0x245c36d864b0a62 0x16ac21380450e26 0x2a4c38f801c803f) (w 0x5c2e4820100c2 0x245c00f881d07e2 0x11440a864b0e26 0x6243ed8013084e)) (q (w 0x1cc40b480e90b56 0x40c0800b0332 0x443cf80091036 0x8841c9881c802f) (w 0x6c2e58b5105be 0x12c10087d90bd2 0x11c028804d102a 0x206c1f1881103c6))))))) (q (q (q (q (q (q (w 0x1a6c33a85030312 0x1ca41b988c70d52 0xb2c0578938803b 0x1c4254826c803f) (w 0x131449c84c70a66 0x34a010c5ab0a56 0x47430e842d02b6 0xb72011c3e30c72)) (q (w 0x80411081b7008e 0x1aac1f8805d0c92 0x27a407e881d05c6 0x1dd440886cf01a6) (w 0x9640a85031036 0x94014841b0915 0x68c3438217041e 0x8416182c90046))) (q (q (w 0x7c00e870f0ebe 0xf8c3ba88110a56 0x140c40d85ab0312 0xfc41c28240803b) (w 0x30c064881d003f 0xb0c16588150226 0x2341f187751022 0x207400f88148043)) (q (w 0x78c06180c900a2 0xf8c3ba88110226 0x22c22c401f811a 0x83c4b5809301ba) (w 0x7c0018049015e 0x494326869f06e6 0x227c39288d3034a 0x2ce400e87190e46)))) (q (q (q (w 0xf8c3ba8811104e 0x140c40d85ab0312 0x5c400a4003811a 0x115c00d84070f7a) (w 0x4ac2f181eb01c2 0xc2db862f0282 0x664008879f0002 0x206c0b480e90b56)) (q (w 0x243c00d40038012 0x18bc0a085e30a52 0x16ac008879f0002 0x1e200ac0091036) (w 0x8426285330ace 0x209c59c812506e6 0x193444c852b002a 0x1bbc44f872511a6))) (q (q (w 0x209400186e90de6 0x1cc42d58503002e 0x6240b4819901d2 0x40c087db0016) (w 0x1e7c40887751036 0xe0ce80090022 0xe00180090289 0x26d2005c00d0305)) (q (w 0x281c0d34015832e 0xb7c1108363040e 0xc40158311062a 0x1cb4271401787c6) (w 0x155427e81a905be 0x27412083cd12a6 0x207400b8731012e 0x5542198037102a))))) (q (q (q (q (w 0xf8c3dd87bd0852 0x58c3ed879f000a 0x440af8b39104e 0x17242e18003014a) (w 0x26200bc0090b96 0x17bc04b809d11ea 0x58407780b8803b 0x2b0402181770c86)) (q (w 0x31c392864d1126 0x36c38587170e1a 0xd8c2d984fd034e 0xc4418a82df0442) (w 0x7406080310056 0x10cc3ec881d102a 0x109c2d4800b031e 0x20443ba88250f7a))) (q (q (w 0x3400283e30fb6 0xc11680a50022 0x18bc00485cb0b92 0x4f40048145002e) (w 0x240ce8144801b 0x28540ef801a802f 0x101c00c88210452 0x188c0fd81b30fb6)) (q (w 0xcfc44589c3080a 0x209c001800515a6 0x430581eb0122 0x443cf8009028a) (w 0x52200dc017001a 0x207407282470452 0x6c0ab8815002a 0x2b4c305833f080e)))) (q (q (q (w 0x55421487bb014a 0x24400180050f7a 0x400c88210b56 0x51400b80110f3e) (w 0x49a00dc009001a 0x205440e82470516 0x17a43ec8157002a 0x20842d5801b12e2)) (q (w 0x10a400080a50032 0xc00287bd02aa 0x1e7c004800d028a 0x91a000c011002e) (w 0x2b0440a872706e6 0x1e7c1f185310026 0x152009c7db028a 0x20840b480b30b9a))) (q (q (w 0x209c00a881d0026 0x16642cd85910bde 0x1ef40aa8429014a 0x2c3ec821b0b52) (w 0x340a28003000a 0x4412879f0012 0x2052005c011002e 0x4c41086b3001e)) (q (w 0x10a40528015103a 0x1f6c2d487bd02aa 0x340a28003000a 0x4412879f0012) (w 0x2c2009c0170022 0x208427a853100be 0x2074359882d048e 0x209c007818f102a)))))) (q (w 0x1f6c00580131116 0x55400088250b52 0x1dd43de83e30852 0x1400b879f1022) (w 0x51400180a50022 0x25ba000c009001a 0x8143ed8007009e 0x2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h24 h27 h56 h64 h90 h92 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1959321 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u56 (R u24 Z1191 24) 56),(R u37 Z2291 37),Z3183⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4167,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,Z1557,Z2420,Z3446⟩,⟨Z663,Z1844,(R u56 Z2659 56),Z3750⟩,⟨(R u65 Z851 65),(R u121 Z2100 121),(R u57 Z2922 57),Z3921⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4073 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1279 121),Z2335,Z3247⟩,⟨(R u65 Z431 65),(R (R Z1602 u91 91) u96 96),Z2487,Z3524⟩,⟨Z704,(R u101 Z1891 101),(R u101 Z2738 101),Z3782⟩,⟨Z917,Z2145,(R u121 Z2943 121),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1468,Z2362,Z3324⟩,⟨(R Z488 u76 76),Z1724,Z2562,Z3613⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),Z2788,Z3841⟩,⟨Z1041,Z2193,(R u121 Z3039 121),Z3967⟩⟩,⟨⟨⟨Z287,Z4138,Z287,Z287⟩,Z1516,Z2382,Z3388⟩,⟨(R Z572 u28 28),Z1773,Z2618,Z3663⟩,⟨Z782,(R u101 (R u71 Z2000 71) 101),(R Z2855 u120 120),Z3884⟩,⟨Z1127,Z2234,(R u57 Z3123 57),(R Z3987 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 (R u24 Z1197 24) 56),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨(R u71 Z369 71),(R u27 Z1564 27),Z2435,Z3458⟩,⟨Z675,Z1852,(R u124 Z2675 124),Z3756⟩,⟨Z864,Z2112,(R u57 Z2926 57),Z3926⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 (R u90 Z1317 90) 92),Z2342,Z3261⟩,⟨Z444,(R u24 Z1614 24),(R u57 Z2497 57),Z3575⟩,⟨(R u7 Z720 7),(R u101 Z1901 101),Z2753,Z3787⟩,⟨(R u27 Z926 27),Z2152,(R u57 Z2952 57),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,Z1495,Z2368,Z3335⟩,⟨(R u27 Z503 27),Z1729,Z2566,Z3618⟩,⟨Z759,(R u101 Z1937 101),Z2799,Z3868⟩,⟨Z1054,Z2218,(R u124 (R u92 Z3096 92) 124),Z3971⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4142,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u90 Z1532 90),Z2389,Z3417⟩,⟨Z609,Z1799,Z2626,Z3707⟩,⟨(R (R Z807 u76 76) u96 96),Z2029,(R u56 (R u24 Z2866 24) 56),(R Z3896 u76 76)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z2250,(R u121 Z3138 121),(R Z3991 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4065 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 (R u24 Z1202 24) 56),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨(R u1 Z392 1),Z1569,(R Z2461 u64 64),Z3501⟩,⟨Z683,Z1868,(R (R Z2696 u84 84) u120 120),Z3761⟩,⟨Z880,Z2135,(R u121 Z2935 121),Z3935⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u90 Z1339 90) u122 122),Z2346,Z3293⟩,⟨(R Z461 u26 26),(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3589⟩,⟨Z728,(R u37 Z1907 37),(R u56 Z2764 56),Z3803⟩,⟨Z956,Z2161,(R u57 (R u27 Z3012 27) 57),(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,Z1500,Z2372,Z3351⟩,⟨(R (R Z540 u76 76) u91 91),Z1753,(R Z2588 u122 122),Z3645⟩,⟨Z769,(R u101 Z1941 101),(R u56 Z2807 56),Z3876⟩,⟨Z1076,Z2222,Z3105,Z3975⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1536,Z2401,Z3432⟩,⟨Z631,Z1818,Z2644,Z3713⟩,⟨(R u1 Z814 1),(R Z2058 u120 120),(R u57 Z2914 57),(R Z3900 u84 84)⟩,⟨(R u71 Z1167 71),(R u124 Z2257 124),(R u121 Z3149 121),(R Z3997 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4069 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2329,(R Z3233 u64 64)⟩,⟨(R u65 Z418 65),Z1594,Z2483,Z3509⟩,⟨Z699,(R u37 Z1879 37),(R u101 Z2729 101),Z3775⟩,⟨(R u90 Z907 90),Z2140,(R u121 Z2939 121),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u27 Z1364 27) u28 28),Z2356,Z3319⟩,⟨(R u90 Z483 90),(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3601⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),Z2770,Z3831⟩,⟨Z1023,(R Z2168 u122 122),(R u124 (R u121 Z3027 121) 124),Z3961⟩⟩,⟨⟨⟨Z247,Z4130,Z247,Z247⟩,Z1508,Z2376,Z3382⟩,⟨Z557,Z1760,(R Z2593 u122 122),Z3654⟩,⟨Z775,(R u37 (R u7 Z1974 7) 37),(R u56 Z2815 56),Z3880⟩,⟨Z1121,Z2227,(R u57 Z3112 57),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4156,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1546,Z2409,Z3437⟩,⟨(R Z647 u69 69),Z1839,Z2651,Z3719⟩,⟨(R u65 Z840 65),(R u57 Z2070 57),(R u57 Z2918 57),Z3914⟩,⟨(R u71 Z1174 71),(R u124 Z2266 124),(R Z3179 u64 64),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u24 Z1193 24),(R u37 Z2296 37),(R Z3184 u64 64)⟩,⟨(R u71 Z362 71),(R u27 Z1558 27),Z2430,Z3449⟩,⟨Z664,Z1847,(R u56 Z2660 56),Z3752⟩,⟨(R u65 Z853 65),(R u121 Z2102 121),(R u57 Z2923 57),Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4074 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),Z2339,Z3258⟩,⟨Z436,(R (R Z1604 u91 91) u96 96),Z2488,Z3525⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),(R u101 Z2742 101),Z3783⟩,⟨(R u27 Z919 27),Z2147,(R u121 Z2944 121),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1469,Z2365,Z3327⟩,⟨Z493,Z1726,Z2563,Z3614⟩,⟨(R u71 Z751 71),(R u101 Z1933 101),Z2796,Z3854⟩,⟨(R Z1046 u5 5),Z2194,(R u124 (R u92 Z3085 92) 124),Z3968⟩⟩,⟨⟨⟨Z290,Z4139,Z290,Z290⟩,(R Z1525 u26 26),Z2383,Z3390⟩,⟨Z599,Z1787,Z2619,Z3665⟩,⟨Z788,Z2011,(R Z2856 u120 120),Z3885⟩,⟨(R Z1128 u88 88),Z2236,(R u121 Z3132 121),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 Z1199 24),(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨(R Z386 u88 88),(R u27 Z1565 27),(R Z2456 u64 64),Z3467⟩,⟨Z676,Z1865,Z2676,Z3758⟩,⟨Z865,Z2117,(R u57 Z2927 57),Z3927⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R u90 Z1325 90) 92),Z2343,Z3262⟩,⟨Z451,(R (R Z1629 u28 28) u64 64),(R u57 Z2499 57),Z3577⟩,⟨(R u7 Z722 7),(R u101 (R Z1904 u69 69) 101),(R u56 Z2754 56),Z3789⟩,⟨(R u27 Z928 27),Z2154,(R u57 Z2954 57),(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z156,Z4108,Z156,Z156⟩,Z1496,Z2369,Z3337⟩,⟨(R u27 Z509 27),Z1732,Z2567,Z3619⟩,⟨Z764,(R u101 Z1938 101),(R Z2800 u120 120),Z3873⟩,⟨Z1056,Z2219,(R u124 (R u92 Z3097 92) 124),Z3972⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4145,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u90 Z1533 90),Z2392,Z3424⟩,⟨(R Z621 u5 5),Z1813,Z2632,Z3708⟩,⟨(R (R Z809 u76 76) u96 96),(R u56 Z2030 56),(R u56 (R u24 Z2869 24) 56),Z3897⟩,⟨(R u7 Z1141 7),Z2251,(R u121 Z3142 121),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,(R u101 Z2320 101),Z3211⟩,⟨(R u1 Z398 1),(R u27 Z1571 27),Z2464,Z3503⟩,⟨Z689,Z1869,(R u37 Z2710 37),Z3762⟩,⟨(R u90 Z895 90),Z2136,(R u121 Z2936 121),Z3936⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z1358 27),Z2347,(R u124 Z3296 124)⟩,⟨(R u90 Z472 90),(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3591⟩,⟨(R u71 Z733 71),(R u37 Z1908 37),(R u56 Z2765 56),Z3823⟩,⟨(R (R Z964 u84 84) u91 91),(R Z2164 u122 122),(R u57 (R u27 Z3014 27) 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z164,Z4120,Z164,Z164⟩,Z1502,Z2373,Z3353⟩,⟨(R (R Z543 u76 76) u91 91),Z1754,(R Z2589 u122 122),Z3651⟩,⟨Z770,(R u37 (R u7 Z1962 7) 37),(R u56 Z2808 56),Z3877⟩,⟨Z1108,Z2223,(R u57 Z3106 57),Z3978⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1543 90),Z2404,Z3433⟩,⟨Z632,Z1819,Z2646,Z3715⟩,⟨(R u1 Z823 1),(R Z2060 u120 120),(R u57 Z2915 57),Z3901⟩,⟨(R u71 Z1169 71),Z2260,(R u121 Z3150 121),(R Z3998 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4070 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2330,(R Z3234 u64 64)⟩,⟨(R u65 Z421 65),Z1595,Z2484,Z3510⟩,⟨Z701,(R u37 Z1880 37),(R u101 Z2732 101),Z3776⟩,⟨(R u90 Z908 90),Z2141,(R u121 Z2940 121),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u27 Z1365 27) u28 28),Z2358,Z3321⟩,⟨Z484,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),Z3602⟩,⟨(R u71 Z745 71),(R u37 Z1912 37),Z2771,Z3833⟩,⟨Z1025,(R Z2169 u122 122),(R u124 (R u121 Z3028 121) 124),Z3964⟩⟩,⟨⟨⟨Z261,Z4132,Z261,Z261⟩,Z1510,Z2377,Z3384⟩,⟨(R Z569 u28 28),Z1761,Z2594,Z3656⟩,⟨Z776,(R u101 (R u71 Z1988 71) 101),Z2817,Z3881⟩,⟨(R Z1123 u88 88),Z2228,(R u57 Z3116 57),(R (R Z3984 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u24 (R u7 Z340 7) 24),Z4157,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,Z1553,Z2411,Z3439⟩,⟨(R Z651 u69 69),Z1841,(R u56 Z2653 56),Z3721⟩,⟨(R u65 Z843 65),(R u57 Z2074 57),(R u57 Z2919 57),Z3916⟩,⟨(R u71 Z1175 71),(R Z2271 u76 76),(R Z3180 u64 64),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u56 (R u24 Z1195 24) 56),(R u101 Z2304 101),Z3200⟩,⟨(R u71 Z365 71),(R u27 Z1559 27),Z2432,Z3451⟩,⟨Z665,Z1848,Z2663,Z3754⟩,⟨(R u65 Z856 65),(R u121 Z2106 121),(R u57 Z2924 57),Z3924⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4077 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u90 Z1315 90) 92),Z2340,Z3259⟩,⟨Z440,(R u24 Z1608 24),(R u57 Z2490 57),Z3572⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),(R u101 Z2745 101),Z3784⟩,⟨(R u27 Z922 27),Z2148,(R (R u121 Z2945 121) u122 122),(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1470,Z2366,Z3328⟩,⟨(R u27 Z496 27),Z1727,Z2564,Z3615⟩,⟨Z754,(R u101 Z1934 101),Z2797,Z3861⟩,⟨Z1050,Z2195,(R u124 (R u92 Z3087 92) 124),Z3969⟩⟩,⟨⟨⟨Z293,Z4140,Z293,Z293⟩,(R Z1526 u26 26),Z2385,Z3403⟩,⟨Z602,Z1788,Z2621,Z3666⟩,⟨Z799,(R u56 Z2025 56),(R u56 Z2862 56),Z3886⟩,⟨(R u24 (R u7 Z1135 7) 24),Z2238,(R u121 Z3136 121),(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 (R u24 Z1200 24) 56),(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨Z387,(R u27 Z1566 27),(R Z2458 u64 64),Z3469⟩,⟨Z677,Z1866,(R u124 Z2681 124),Z3759⟩,⟨Z868,Z2124,(R u57 Z2928 57),Z3928⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 (R u90 Z1326 90) 92),Z2344,Z3263⟩,⟨Z453,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3578⟩,⟨(R u7 Z723 7),Z1905,(R u56 Z2755 56),Z3791⟩,⟨(R u27 Z935 27),Z2156,(R u57 Z3010 57),(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,Z1498,Z2370,Z3339⟩,⟨(R u27 Z512 27),Z1749,Z2568,Z3620⟩,⟨Z765,(R u101 Z1939 101),(R Z2802 u120 120),Z3874⟩,⟨Z1058,Z2220,(R u124 (R u92 Z3098 92) 124),Z3973⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4146,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1534,Z2394,Z3427⟩,⟨(R Z625 u5 5),Z1814,Z2641,Z3710⟩,⟨(R (R Z810 u76 76) u96 96),(R u56 Z2031 56),(R u56 (R u24 Z2875 24) 56),Z3898⟩,⟨(R u7 Z1148 7),(R u124 Z2252 124),(R u121 Z3143 121),(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4067 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2322 101),Z3225⟩,⟨Z410,(R u27 Z1572 27),Z2471,Z3505⟩,⟨Z691,Z1870,(R u37 Z2716 37),Z3763⟩,⟨Z897,Z2138,(R u121 Z2937 121),Z3937⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,(R (R u27 Z1362 27) u28 28),Z2348,(R u124 Z3302 124)⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3596⟩,⟨(R u71 Z736 71),(R u37 Z1909 37),(R u56 Z2767 56),Z3826⟩,⟨(R u24 Z971 24),(R Z2166 u122 122),(R u57 (R u27 Z3015 27) 57),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4128,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1503,Z2374,Z3373⟩,⟨(R (R Z544 u76 76) u91 91),Z1755,(R Z2591 u122 122),Z3652⟩,⟨Z771,(R u37 (R u7 Z1971 7) 37),(R u56 Z2811 56),Z3878⟩,⟨Z1109,Z2224,(R u57 Z3110 57),Z3979⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4152,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1544 90),Z2406,Z3434⟩,⟨Z635,Z1830,Z2647,Z3716⟩,⟨(R u1 Z827 1),Z2064,(R u57 Z2916 57),(R Z3909 u96 96)⟩,⟨(R u71 Z1171 71),(R u124 Z2261 124),Z3155,Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4071 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u90 Z1270 90) 121),Z2332,(R Z3235 u64 64)⟩,⟨(R u65 Z422 65),(R (R Z1600 u91 91) u96 96),Z2485,Z3512⟩,⟨Z702,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101),Z3778⟩,⟨(R u90 Z910 90),Z2142,(R u121 Z2941 121),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4094,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u27 Z1366 27) u28 28),Z2359,Z3322⟩,⟨(R u90 Z485 90),Z1712,Z2537,Z3604⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z2784,Z3835⟩,⟨Z1028,Z2170,(R u121 Z3036 121),(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z264,Z4133,Z264,Z264⟩,Z1514,Z2379,Z3385⟩,⟨(R Z570 u28 28),Z1763,Z2615,Z3658⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),Z2824,Z3882⟩,⟨(R Z1124 u88 88),Z2230,(R u57 Z3117 57),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u27 Z1554 27),Z2414,Z3443⟩,⟨Z652,Z1842,(R u56 Z2654 56),Z3722⟩,⟨(R u65 Z847 65),(R u121 Z2093 121),(R u57 Z2920 57),Z3919⟩,⟨(R u24 Z1187 24),(R u37 Z2278 37),(R Z3181 u64 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4012,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u24 Z1196 24),(R u101 Z2307 101),Z3204⟩,⟨(R u71 Z367 71),(R u27 Z1560 27),Z2434,Z3452⟩,⟨Z671,Z1850,(R u56 Z2666 56),Z3755⟩,⟨Z859,(R u121 Z2109 121),(R u57 Z2925 57),Z3925⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4078 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u90 Z1316 90) 92),Z2341,Z3260⟩,⟨Z441,Z1609,(R u57 Z2493 57),Z3574⟩,⟨(R u7 Z719 7),(R u101 Z1899 101),Z2748,Z3786⟩,⟨Z924,Z2150,(R u57 Z2951 57),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,Z1473,Z2367,Z3333⟩,⟨(R u27 Z499 27),Z1728,Z2565,Z3616⟩,⟨Z758,(R u101 Z1936 101),Z2798,Z3866⟩,⟨Z1051,Z2217,(R u124 (R u92 Z3088 92) 124),Z3970⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4141,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u90 Z1531 90),Z2388,Z3413⟩,⟨Z605,Z1791,Z2623,Z3670⟩,⟨(R (R Z805 u76 76) u96 96),(R u56 Z2028 56),(R u56 (R u24 Z2863 24) 56),(R Z3895 u76 76)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z2241,(R u121 Z3137 121),(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 (R u24 Z1201 24) 56),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨(R u1 Z389 1),Z1568,(R Z2460 u64 64),Z3479⟩,⟨Z678,Z1867,(R u124 Z2687 124),Z3760⟩,⟨Z877,Z2126,(R u57 Z2929 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4085,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u90 Z1328 90) 92),Z2345,(R u124 Z3291 124)⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u57 Z2506 57),Z3579⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z2758,Z3792⟩,⟨Z940,Z2158,(R u57 Z3011 57),(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z159,Z4116,Z159,Z159⟩,Z1499,Z2371,Z3341⟩,⟨Z515,Z1752,Z2579,Z3644⟩,⟨Z768,(R u101 Z1940 101),Z2806,Z3875⟩,⟨(R Z1072 u69 69),Z2221,(R u124 (R Z3099 u122 122) 124),Z3974⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4147,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1535,Z2395,Z3430⟩,⟨Z628,Z1817,Z2642,Z3712⟩,⟨Z811,Z2055,(R (R u56 Z2880 56) u64 64),(R Z3899 u84 84)⟩,⟨(R u7 Z1149 7),(R u124 Z2255 124),(R u121 Z3144 121),(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1250 27) 57),Z2325,(R Z3232 u64 64)⟩,⟨(R u65 Z415 65),Z1577,Z2482,Z3508⟩,⟨Z696,(R u37 Z1873 37),Z2722,Z3764⟩,⟨(R u90 Z899 90),Z2139,(R u121 Z2938 121),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u27 Z1363 27) u28 28),Z2349,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u90 Z476 90),(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3599⟩,⟨(R u71 Z739 71),(R u37 Z1910 37),(R u56 Z2768 56),Z3830⟩,⟨(R Z994 u28 28),(R Z2167 u122 122),(R u124 (R u121 Z3026 121) 124),(R Z3960 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4129,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1504,Z2375,Z3380⟩,⟨Z551,Z1758,(R Z2592 u122 122),Z3653⟩,⟨Z774,(R u37 (R u7 Z1973 7) 37),(R u56 Z2813 56),Z3879⟩,⟨Z1112,Z2225,(R u57 Z3111 57),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4153,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 Z1545 90),Z2408,Z3436⟩,⟨Z644,Z1831,(R u56 Z2648 56),Z3718⟩,⟨Z833,(R u57 Z2067 57),(R u57 Z2917 57),(R Z3910 u96 96)⟩,⟨(R u71 Z1172 71),(R u124 Z2263 124),Z3158,(R Z4002 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4072 u96 96),Z35,Z35⟩,(R u121 (R u90 Z1271 90) 121),Z2333,(R Z3236 u64 64)⟩,⟨(R u65 Z424 65),(R (R Z1601 u91 91) u96 96),Z2486,Z3515⟩,⟨Z703,(R u101 Z1890 101),(R u101 Z2736 101),Z3780⟩,⟨(R Z913 u84 84),Z2143,(R u121 Z2942 121),(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1447,Z2361,Z3323⟩,⟨(R u90 Z486 90),Z1723,Z2541,Z3610⟩,⟨(R u71 Z748 71),(R u37 Z1915 37),Z2786,Z3837⟩,⟨Z1032,Z2191,(R u121 Z3037 121),Z3966⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1515,Z2380,Z3386⟩,⟨(R Z571 u28 28),Z1765,Z2616,Z3660⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),Z2843,Z3883⟩,⟨(R Z1126 u88 88),Z2232,(R u57 Z3118 57),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4161,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1556,Z2415,Z3445⟩,⟨Z653,Z1843,Z2657,Z3724⟩,⟨(R u65 Z849 65),(R u121 Z2096 121),(R u57 Z2921 57),Z3920⟩,⟨(R u56 (R u24 Z1189 24) 56),(R u37 Z2281 37),(R Z3182 u64 64),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
