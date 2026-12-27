import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2484980 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 132505178579145) (lf 111225898279995991998988336)) (node (node (lf 2214731785) (lf 138548935098396) (lf 2214731785) (lf 2214731785)) (lf 132504104607889) (lf 136903762043093) (lf 1153060609606910140)) (node (node (lf 10330573015638421438472) (lf 12885549120) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 864795044787617948) (lf 15504023779) (lf 3383707)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 125908377182341) (lf 7449960491) (lf 3227973))) (node (node (node (lf 4630683653) (lf 14227767303) (lf 4630683653) (lf 4630683653)) (lf 26941055131685) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (lf 1581239) (lf 8265118743802991411352) (lf 9408965512754617893054)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705591) (lf 1062977070777794724) (lf 3293463)) (node (node (lf 1306066984232058915) (lf 139654083887216) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 99135164195684672269221896) (lf 62129722466349) (lf 3473751))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 12617996333166656798742) (lf 16712130775)) (node (node (lf 86321931657363) (lf 16912449588) (lf 86321931657363) (lf 86321931657363)) (lf 7010609527555859234970) (lf 105181121517887267174711324) (lf 70926620958785)) (node (node (lf 846764701413179532) (lf 136352864600136) (lf 846764701413179532) (lf 846764701413179532)) (lf 140200551833775) (lf 9076870068535266164902) (lf 3309863)) (node (lf 11611185315) (lf 1794255) (lf 130307497500845) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 10469408796) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622125) (lf 53332287348761) (lf 1153058410315186392)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (lf 35738221977629) (lf 140202699579551) (lf 141303956250849)) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (lf 141300197630113) (lf 132506789404873) (lf 3506487)) (node (lf 15503515811) (lf 663631) (lf 140203907735787) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 132505178546321) (lf 9445818464107210014928)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 12550824099) (lf 123709622509721) (lf 2089087)) (node (node (lf 14563942553) (lf 123158187999296) (lf 14563942553) (lf 14563942553)) (lf 1564735) (lf 15504007331) (lf 3162383)) (node (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 8412670172895966150788) (lf 15906726059) (lf 3490121))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 90673421238057828838834188) (lf 117112149942421) (lf 1024121)) (node (node (lf 10403111059) (lf 548916) (lf 10403111059) (lf 10403111059)) (lf 1581209) (lf 6376087579) (lf 70927023808625)) (node (node (lf 1286173) (lf 16644595832) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 61029808136231) (lf 3490073)) (node (lf 15235063971) (lf 114912455614661) (lf 132507057873069) (lf 3211615))) (node (node (node (lf 9740205138888510980100) (lf 10201194520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 91277957943850287122169894) (lf 9076798002144061571270) (lf 17114783927)) (node (node (lf 117108525703317) (lf 13087719478) (lf 117108525703317) (lf 117108525703317)) (lf 9224218816401005428890) (lf 69825498701911) (lf 141304359002337)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 1581121) (lf 57731273498697) (lf 3391789)) (node (lf 15369347237) (lf 1925339) (lf 9298240007368015970476) (lf 3539303))) (node (node (node (lf 918828891648401540) (lf 10469531676) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 53332287332425) (lf 16980598971)) (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311901) (lf 1843297) (lf 3162371)) (node (node (lf 35736342749213) (lf 131955623329876) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 136905372803301) (lf 3440955)) (node (lf 8486322024707295297670) (lf 1695943) (lf 8855513644349823500462) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 1105972) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 8855446076609906966672) (lf 9445818463007429755056)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 1387141674136010772) (lf 136904298930389) (lf 14093889002892771967038)) (node (node (lf 32437539397651) (lf 136352327729216) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956091) (lf 130307497681093) (lf 3293455)) (node (node (lf 123708011454621) (lf 138553766936676) (lf 123708011454621) (lf 123708011454621)) (lf 7896134315035445444742) (lf 1941613) (lf 3293515))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (lf 103915460010125) (lf 972894631594852500) (lf 1024101)) (node (node (lf 15944596496403) (lf 1695796) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 16846119067) (lf 70927023743041)) (node (node (lf 88521223397525) (lf 17047249022) (lf 88521223397525) (lf 88521223397525)) (lf 140200686117047) (lf 13208364209916567142438) (lf 3326235)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 139104396091621) (lf 3342687))) (node (node (node (lf 13490069641) (lf 123155503644696) (lf 13490069641) (lf 13490069641)) (lf 11745452199) (lf 9076798002144061472918) (lf 2039929)) (node (node (lf 954846693886673028) (lf 117659958689846) (lf 954846693886673028) (lf 954846693886673028)) (lf 35738222026797) (lf 69825364418591) (lf 141304358969537)) (node (node (lf 10805829787) (lf 15302516836) (lf 10805829787) (lf 10805829787)) (lf 96718788228421268288176160) (lf 62129454227529) (lf 3391797)) (node (lf 1368103) (lf 7315529805) (lf 62129856929839) (lf 3342703))) (node (node (node (lf 1433745) (lf 13892812828) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 48933972287513) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 126456320278586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3285391)) (node (node (lf 35736342732825) (lf 123159664394326) (lf 35736342732825) (lf 35736342732825)) (lf 97926681115943859833552900) (lf 16712016101) (lf 3350935)) (node (lf 1450149) (lf 53331750395977) (lf 1974385) (lf 3375485)))) (node (node (node (node (lf 1409359877) (lf 12886007872) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 14295916691) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 170428463505430) (lf 136903762026649) (lf 9445881521099734106302)) (node (node (lf 120407194837147) (lf 14227767363) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956079) (lf 1062977070778040516) (lf 3522835)) (node (node (lf 8265006124671624741008) (lf 138553901154406) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 44535120453641) (lf 68727060930661) (lf 3375445))) (node (node (node (lf 319495) (lf 85772107743256) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 52232641372183) (lf 827445)) (node (node (lf 46731190542357) (lf 15301640244) (lf 46731190542357) (lf 46731190542357)) (lf 105016045559963) (lf 53332555767885) (lf 70926889525313)) (node (node (lf 720662262378037388) (lf 123158724870216) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015911309471) (lf 9076870068535266394310) (lf 3178789)) (node (lf 55528894275619) (lf 1695949) (lf 139104396091565) (lf 3473761))) (node (node (node (lf 24740957921293) (lf 136349643374616) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 48934106603593) (lf 141303956185305)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 33539064504349) (lf 140202833862875) (lf 141304224751809)) (node (node (lf 10671579287) (lf 16644694136) (lf 10671579287) (lf 10671579287)) (lf 17248559295) (lf 136904835916005) (lf 3359031)) (node (lf 10846928735012479320070) (lf 15906480325) (lf 69826438324327) (lf 3482023))) (node (node (node (lf 1695919) (lf 125354795368476) (lf 1695919) (lf 1695919)) (lf 11879686289) (lf 66526963769369) (lf 141304224768189)) (node (node (lf 18143619768329) (lf 139650460008506) (lf 18143619768329) (lf 18143619768329)) (lf 139100906021021) (lf 1013431976446263456) (lf 3350935)) (node (node (lf 53330676293661) (lf 136353804124246) (lf 53330676293661) (lf 53330676293661)) (lf 117111478853765) (lf 16175145161) (lf 3473729)) (node (lf 1400875) (lf 53331750363153) (lf 62129722695729) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 132506252353741) (lf 111225898279995991730552880)) (node (node (lf 5435957257) (lf 139648446742556) (lf 5435957257) (lf 5435957257)) (lf 12550856883) (lf 119311441764505) (lf 140754468946108)) (node (node (lf 88520954929301) (lf 13893107776) (lf 88520954929301) (lf 88520954929301)) (lf 1135012671898730668) (lf 15772459235) (lf 3178761)) (node (node (lf 106113677910173) (lf 131956428636256) (lf 106113677910173) (lf 106113677910173)) (lf 7822338331541218279556) (lf 1630363545496281130) (lf 3375433))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (lf 59926403964965) (lf 1744981) (lf 1859763)) (node (node (lf 10403094675) (lf 12214255668) (lf 10403094675) (lf 10403094675)) (lf 12953510041) (lf 9150593986187843141784) (lf 2105473)) (node (node (lf 120409073868947) (lf 15302418532) (lf 120409073868947) (lf 120409073868947)) (lf 69823216705583) (lf 1892455) (lf 3375385)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (lf 99135754527523827993837576) (lf 110016824868412175078228012) (lf 3490135))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 119311441748167) (lf 16712130743)) (node (node (lf 117108257235091) (lf 17046683700) (lf 117108257235091) (lf 117108257235091)) (lf 9224227824150620029098) (lf 1826911) (lf 70926084087873)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 140200551833759) (lf 1908841) (lf 3326247)) (node (lf 15369281699) (lf 1925327) (lf 139104127393965) (lf 3424615))) (node (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688749) (lf 66526426882121) (lf 17114833147)) (node (node (lf 84023517438318590189256710) (lf 13087752250) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311925) (lf 8265145767599913156766) (lf 141303956250817)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 136904835915977) (lf 3522871)) (node (lf 12282355879) (lf 778319) (lf 140203907735783) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 12550824083) (lf 136903762043081) (lf 1720445434923434078)) (node (node (lf 7969714099905612644488) (lf 125357211287616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356244535) (lf 15772442787) (lf 3211535)) (node (node (lf 106113677893785) (lf 126459138850916) (lf 106113677893785) (lf 106113677893785)) (lf 1630279) (lf 16040943787) (lf 3195211))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (lf 130304007577771) (lf 119311307415701) (lf 991333)) (node (node (lf 12013756563) (lf 1597492) (lf 12013756563) (lf 12013756563)) (lf 2040001) (lf 16846151899) (lf 70927023808609)) (node (node (lf 18143888236565) (lf 16912449603) (lf 18143888236565) (lf 18143888236565)) (lf 106115691405495) (lf 1612349146718330950) (lf 3522841)) (node (lf 11476983971) (lf 119311039013061) (lf 139104127639781) (lf 3244383))) (node (node (node (lf 9731907717) (lf 13892780056) (lf 9731907717) (lf 9731907717)) (lf 11879702699) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (lf 9224227823600260169882) (lf 53332690001951) (lf 141304359002305)) (node (node (lf 6375596055) (lf 14362001487) (lf 6375596055) (lf 6375596055)) (lf 11806208975238779502624) (lf 66528037642343) (lf 3457327)) (node (lf 15369281669) (lf 1053962173398220994) (lf 1957999) (lf 3441003))) (node (node (node (lf 385041) (lf 13087506460) (lf 385041) (lf 385041)) (lf 62125695672337) (lf 66526963769429) (lf 17114816731)) (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (lf 33538661785629) (lf 53332690051153) (lf 3195139)) (node (node (lf 35736342749209) (lf 136353669906516) (lf 35736342749209) (lf 35736342749209)) (lf 1859779) (lf 132506789388489) (lf 3506491)) (node (lf 1368229) (lf 1827023) (lf 9372026984762365821102) (lf 3539321)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 8855446076609906933904) (lf 2056439)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 123709622493337) (lf 141304358887647)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 35738356211759) (lf 130307497681061) (lf 3326223)) (node (node (lf 123705863905425) (lf 139653278580836) (lf 123705863905425) (lf 123705863905425)) (lf 8486430125394151096454) (lf 68727060930667) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 16912539772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739076749) (lf 117112082825364) (lf 1024085)) (node (node (lf 29138736029715) (lf 14227767348) (lf 29138736029715) (lf 29138736029715)) (lf 1414164371881812010) (lf 1126021967331868826) (lf 70927023611969)) (node (node (lf 103914654638229) (lf 13893173320) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117039) (lf 1612349146650951718) (lf 3391773)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 132507057823949) (lf 3375457))) (node (node (node (lf 13490135177) (lf 125354526933016) (lf 13490135177) (lf 13490135177)) (lf 12819226795) (lf 9076798001593970114710) (lf 1693423836756508760)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 35738222026781) (lf 105785658228184424664121374) (lf 141304358772929)) (node (node (lf 10805829783) (lf 15436734566) (lf 10805829783) (lf 10805829783)) (lf 11806492703664705503264) (lf 66527500738633) (lf 3424565)) (node (lf 30239724199971) (lf 7315628109) (lf 69826572574823) (lf 3375473))) (node (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 66526426865689) (lf 2072701)) (node (node (lf 7896026205551489900678) (lf 131953878499386) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139101174472891) (lf 106390194929469984315408416) (lf 3293443)) (node (node (lf 53328528777241) (lf 125358687682646) (lf 53328528777241) (lf 53328528777241)) (lf 117111747322053) (lf 15638241481) (lf 3375425)) (node (lf 1351817) (lf 62127843418185) (lf 62129856946225) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 1597575) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430763) (lf 14698602707) (lf 2056419)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (lf 170427993604118) (lf 136904298930377) (lf 9445881521099733975230)) (node (node (lf 102814874558611) (lf 14228676692) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 1062977070778040484) (lf 3211543)) (node (node (lf 1335331) (lf 139653412798566) (lf 1335331) (lf 1335331)) (lf 44535120437257) (lf 62129722662957) (lf 3391829))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 8707709974640019669132) (lf 1540282755513507910) (lf 696373)) (node (node (lf 29138736029701) (lf 15435874356) (lf 29138736029701) (lf 29138736029701)) (lf 103916399648923) (lf 53332555767837) (lf 70926889394241)) (node (node (lf 846764701413228692) (lf 125357748158536) (lf 846764701413228692) (lf 846764701413228692)) (lf 140200551866551) (lf 9076870068535266394278) (lf 3211559)) (node (lf 29140078338053) (lf 1679555) (lf 132507057627309) (lf 3490145))) (node (node (node (lf 24740957888517) (lf 138548666662936) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 48934106603545) (lf 17249018089)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 140202833862871) (lf 141304224686305)) (node (node (lf 12819095707) (lf 16913129596) (lf 12819095707) (lf 12819095707)) (lf 141300197744801) (lf 128108608659657) (lf 3408183)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 927837191354318982) (lf 126454307012636) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 66526426767385) (lf 139105067180221)) (node (node (lf 10330573015638421454868) (lf 12885450816) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139101174472877) (lf 1153045214564909216) (lf 3375365)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 125907571875973) (lf 16712016073) (lf 3506497)) (node (lf 32438747504683) (lf 62127843385361) (lf 111225898279995991999184976) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 132505178579089) (lf 111225898279994892218925104)) (node (node (lf 3288604689) (lf 11543150636) (lf 3288604689) (lf 3288604689)) (lf 12282388643) (lf 123709622509769) (lf 139105000063164)) (node (node (lf 10268876937) (lf 116561118134336) (lf 10268876937) (lf 10268876937)) (lf 1135012671898730652) (lf 15369789603) (lf 3211529)) (node (node (lf 123705863954589) (lf 136354475212896) (lf 123705863954589) (lf 123705863954589)) (lf 8412634141899923931268) (lf 16040960235) (lf 3424585))) (node (node (node (lf 78582687194285503361908741) (lf 14362001415) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416805) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 12013707411) (lf 12482723892) (lf 12013707411) (lf 12013707411)) (lf 1499289) (lf 1794139) (lf 70927023841393)) (node (node (lf 837756402579759250) (lf 16107724912) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705567) (lf 61029942616103) (lf 3408153)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485877768) (lf 132507057873125) (lf 3539287))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 122610110881991) (lf 17114783975)) (node (node (lf 117108525670547) (lf 102266795671606) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150620029082) (lf 53332690034775) (lf 141304359002361)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 7084410014100092207262) (lf 62129454243941) (lf 3309867)) (node (lf 125905692565667) (lf 1794243) (lf 9298240007368016167116) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446959) (lf 48934106505241) (lf 16980599019)) (node (node (lf 84023517546408279781031942) (lf 109963645616186) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738221912093) (lf 9371954918371161129118) (lf 9482770506746634698944)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 16712016103) (lf 3359035)) (node (lf 15503581351) (lf 909391) (lf 140203907735727) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (lf 837769598262853778) (lf 136903762043033) (lf 1720445434923434046)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3244303)) (node (node (lf 123705863938201) (lf 131956697071716) (lf 123705863938201) (lf 123705863938201)) (lf 56630687899719) (lf 15772442795) (lf 3244363))) (node (node (node (lf 11074183301) (lf 16107233392) (lf 11074183301) (lf 11074183301)) (lf 103915460059301) (lf 118761551708356) (lf 991317)) (node (node (lf 7748434236364146507923) (lf 13422362676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2039961) (lf 14967070875) (lf 70927023808577)) (node (node (lf 15944730714125) (lf 16913031292) (lf 15944730714125) (lf 15944730714125)) (lf 106115691405487) (lf 1612349146718330918) (lf 3244315)) (node (lf 12013854883) (lf 8560262142083443769540) (lf 130307900350637) (lf 3277151))) (node (node (node (lf 10268778629) (lf 116558433779736) (lf 10268778629) (lf 10268778629)) (lf 12819243183) (lf 9076798002144061571222) (lf 16577781943)) (node (node (lf 117108525670533) (lf 13893025846) (lf 117108525670533) (lf 117108525670533)) (lf 1548349) (lf 69825498701855) (lf 141304358969585)) (node (node (lf 6375858207) (lf 14362992726) (lf 6375858207) (lf 6375858207)) (lf 11806492703664705601584) (lf 62129454243913) (lf 3178801)) (node (lf 125905692565637) (lf 5436448837) (lf 62129856929895) (lf 3309933))) (node (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446929) (lf 53332287332377) (lf 17114816699)) (node (node (lf 118209782210711) (lf 123157785346106) (lf 118209782210711) (lf 118209782210711)) (lf 68723570810909) (lf 106390194929471084095537184) (lf 3227907)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 16175145189) (lf 3522875)) (node (lf 1450151) (lf 1958095) (lf 9372026984762097385646) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 14430150867) (lf 2023651)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (lf 34638307581975) (lf 136903762026697) (lf 141304358756543)) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356211743) (lf 130307766132933) (lf 3457297)) (node (node (lf 123708011454617) (lf 131956831289446) (lf 123708011454617) (lf 123708011454617)) (lf 8486466157489704943750) (lf 62129722712109) (lf 3178833))) (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 118761551593620) (lf 1024053)) (node (node (lf 15944596496389) (lf 14362001460) (lf 15944596496389) (lf 15944596496389)) (lf 1414164371881811994) (lf 53332555817045) (lf 70926889590849)) (node (node (lf 103914386137229) (lf 116561655005256) (lf 103914386137229) (lf 103914386137229)) (lf 140200686117023) (lf 131407277777123) (lf 3522847)) (node (lf 1351717) (lf 8560262142083443753096) (lf 132507057823917) (lf 3408225))) (node (node (node (lf 7379382255801213173892) (lf 126454038577176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 1777753) (lf 17249018103)) (node (node (lf 30238247673875) (lf 125356540198966) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311931) (lf 105785658223678075989245982) (lf 141304224751857)) (node (node (lf 12819112095) (lf 16107823216) (lf 12819112095) (lf 12819112095)) (lf 11806492703664571285536) (lf 66528037642313) (lf 3506485)) (node (lf 56628540137507) (lf 14027432133) (lf 62129856897071) (lf 3441009))) (node (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (lf 16174686383) (lf 66526963769417) (lf 14020102025498287898684)) (node (node (lf 7896026205551422750854) (lf 136351925076026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399599773) (lf 141302345441489) (lf 3318163)) (node (node (lf 35736342732817) (lf 126458199326806) (lf 35736342732817) (lf 35736342732817)) (lf 125907840344261) (lf 136905372803273) (lf 3408193)) (node (lf 1908901) (lf 62128917192781) (lf 62129856913489) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (lf 1053944579064422562) (lf 14430134419) (lf 2056403)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 136904298930329) (lf 9445881521099197104318)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 34638576148527) (lf 1044961022799544484) (lf 3227927)) (node (node (lf 2885984291) (lf 136355548954736) (lf 2885984291) (lf 2885984291)) (lf 57729796874249) (lf 68727060930637) (lf 3359063))) (node (node (node (lf 1237127) (lf 10200973336) (lf 1237127) (lf 1237127)) (lf 8707709976289488437388) (lf 1540282755513507862) (lf 17114800375)) (node (node (lf 46732801155093) (lf 16107044916) (lf 46732801155093) (lf 46732801155093)) (lf 105015911211163) (lf 53332555702301) (lf 70926621089889)) (node (node (lf 846764701413228684) (lf 126457259802696) (lf 846764701413228684) (lf 846764701413228684)) (lf 140200551866543) (lf 8781695141208057757862) (lf 3227943)) (node (lf 55528894341157) (lf 1794253) (lf 139104127590605) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715651750) (lf 53332287348809) (lf 17249018073)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 33539064438813) (lf 140202699612375) (lf 141304224686273)) (node (node (lf 14966579355) (lf 17046683727) (lf 14966579355) (lf 14966579355)) (lf 17248559281) (lf 15638257893) (lf 3424567)) (node (lf 11745419427) (lf 15906480269) (lf 110621361578709332567638062) (lf 3539313))) (node (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 123709622509781) (lf 141304224653501)) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139101174472861) (lf 1153045214564843680) (lf 3449251)) (node (node (lf 53328528744465) (lf 139652339056726) (lf 53328528744465) (lf 53328528744465)) (lf 125908377247941) (lf 7449976939) (lf 3522881)) (node (lf 32438613270563) (lf 62128917192721) (lf 111225898279995991999184944) (lf 3383707))))) (node (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 82209907429036952849055752) (lf 100067101294636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282388627) (lf 136904298930391) (lf 140754468831420)) (node (node (lf 14563877013) (lf 117660629778496) (lf 14563877013) (lf 14563877013)) (lf 1135012671898615964) (lf 15772475619) (lf 3326217)) (node (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (lf 8412670170696942895236) (lf 15906726115) (lf 3457353))) (node (node (node (lf 13221568645) (lf 14362402902) (lf 13221568645) (lf 13221568645)) (lf 90673421238059478307651620) (lf 119311307530437) (lf 1126035161941164210)) (node (node (lf 14161191059) (lf 12885426228) (lf 14161191059) (lf 14161191059)) (lf 2039991) (lf 6376104027) (lf 70927023841345)) (node (node (lf 981886983952621714) (lf 16643981379) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672815) (lf 57731273252903) (lf 3424537)) (node (node (lf 12013838499) (lf 139654889193596) (lf 12013838499) (lf 12013838499)) (lf 99135754527527676485861384) (lf 139104396091627) (lf 3277149))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 122610110881943) (lf 17114783959)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 9224227824150619963546) (lf 69825498701915) (lf 141304359002353)) (node (node (lf 6375612447) (lf 14227767375) (lf 6375612447) (lf 6375612447)) (lf 9371810785588483047582) (lf 66527500755045) (lf 3375405)) (node (lf 11611185285) (lf 1925315) (lf 8855504637150434525356) (lf 3506535))) (node (node (node (lf 774704907479523460) (lf 105563585773596) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416605713) (lf 66526426882073) (lf 16980599003)) (node (node (lf 87421443301523) (lf 13893058618) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311917) (lf 9371954918370892693662) (lf 9482770504547611443392)) (node (node (lf 18144022470681) (lf 126458065109076) (lf 18144022470681) (lf 18144022470681)) (lf 1630403) (lf 15638257865) (lf 3391803)) (node (lf 15503646887) (lf 1712335) (lf 140203773485287) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 425991) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 8855378520966094717072) (lf 9445818464106941382832)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 3557072917) (lf 123709622493385) (lf 1720445434923302974)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244511) (lf 1876069) (lf 3260687)) (node (node (lf 106113677893777) (lf 136354743648356) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 9224444023324234498218) (lf 3260747))) (node (node (node (lf 13221666949) (lf 16643981319) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 118761551708308) (lf 991285)) (node (node (lf 1220629) (lf 647220) (lf 1220629) (lf 1220629)) (lf 136352328237208) (lf 14698569883) (lf 70927023743073)) (node (node (lf 85837127663781805736230924) (lf 17046683715) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405471) (lf 1612345848116068390) (lf 3277083)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 139104127639725) (lf 3318163))) (node (node (node (lf 10268844169) (lf 117657945423896) (lf 10268844169) (lf 10268844169)) (lf 16040468655) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 702645114753925252) (lf 116560447045686) (lf 702645114753925252) (lf 702645114753925252)) (lf 35738222026805) (lf 69825364451415) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 15034081376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806492703664705601568) (lf 66527500755017) (lf 3375413)) (node (lf 1026915284114751620) (lf 6241787981) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 1302673) (lf 10469629980) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 66526426865737) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 125356808634426) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 95509714816837451367415836) (lf 106390194929471084095471648) (lf 3252619)) (node (node (lf 18143888220177) (lf 139652204838996) (lf 18143888220177) (lf 18143888220177)) (lf 42336097181701) (lf 136904835899593) (lf 3195197)) (node (lf 1908903) (lf 1712209) (lf 9372022478413690945710) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 14698586323) (lf 2023635)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (lf 170428463505446) (lf 119311307448473) (lf 9445881521099734106334)) (node (node (lf 102815008792731) (lf 13423370312) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956087) (lf 130307497435301) (lf 3490065)) (node (node (lf 7084274890716363292816) (lf 136354877866086) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1646665) (lf 59930565189677) (lf 3342673))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (lf 8707655931444491223180) (lf 1761367) (lf 827477)) (node (node (lf 29139004497941) (lf 15033172020) (lf 29139004497941) (lf 29139004497941)) (lf 1414163272302936090) (lf 53332555816989) (lf 70926889525345)) (node (node (lf 6936696433977169445004) (lf 117661166649416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015911309487) (lf 127008828350631) (lf 3522851)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 139104396091597) (lf 3440993))) (node (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 53332287348821) (lf 16712130777)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 33539064504365) (lf 123710025195735) (lf 141304224751841)) (node (node (lf 14966595743) (lf 16643981391) (lf 14966595743) (lf 14966595743)) (lf 12953575613) (lf 132506789404901) (lf 3522869)) (node (lf 56628540203047) (lf 15906513101) (lf 69826572574767) (lf 3457393))) (node (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 53332287234073) (lf 141304224768237)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 139100906021037) (lf 1153045214564909264) (lf 3326211)) (node (node (lf 53328528777233) (lf 131955757547606) (lf 53328528777233) (lf 53328528777233)) (lf 125908377215173) (lf 16712081641) (lf 3440961)) (node (lf 1044931881714614408) (lf 62128917192777) (lf 62129856716849) (lf 3506557)))) (node (node (node (node (lf 4630618117) (lf 1695879) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 14698569875) (lf 2056371)) (node (node (lf 1234000593027235859) (lf 138550008840236) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 9076653868811560468630) (lf 136903761928345) (lf 9445881518900173848766)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148511) (lf 1062975421309026468) (lf 3277079)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 99135754527527676485877828) (lf 68727060930605) (lf 3424599))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 1540279456911376406) (lf 16712130791)) (node (node (lf 46732801187861) (lf 16643981364) (lf 46732801187861) (lf 46732801187861)) (lf 102816351084699) (lf 68725987057693) (lf 70926621089857)) (node (node (lf 846763051944411276) (lf 131954818023496) (lf 846763051944411276) (lf 846763051944411276)) (lf 140200551866527) (lf 9076843046387410583718) (lf 3260711)) (node (lf 10773348923200854310916) (lf 1925325) (lf 139104127590573) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 66526963769431) (lf 16712016089)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977645) (lf 140202699612319) (lf 141304224555201)) (node (node (lf 12819095703) (lf 17047347326) (lf 12819095703) (lf 12819095703)) (lf 17248559265) (lf 136905372803303) (lf 3473719)) (node (lf 12282290339) (lf 1062963875027648652) (lf 132507192090855) (lf 3252619))) (node (node (node (lf 3288473613) (lf 136349911810076) (lf 3288473613) (lf 3288473613)) (lf 16174686353) (lf 119311441764553) (lf 140754468946156)) (node (node (lf 10330573015638421454856) (lf 109964048269376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 139100905906333) (lf 1153045214162190496) (lf 3547567)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 117111747289221) (lf 7315742763) (lf 3547567)) (node (lf 58826892337187) (lf 101553901283135817486237712) (lf 111225344864161882050265136) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p2484980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230c48a830b01ba2c8c14c87590e021c8c3b980fb069e2a0c05786c304be10cc4d083d907aa18425aac47904d22cea5a9c63911852d461c6852a969f198c1568b4913492d3631789a496970594331895f12622cbc4b78ab51692269415682ab10ba24540bf898909222d125a4c663168f18bc4614b458c3a2d12083c61d085a041c2194b4589fe0f542164b4382ba049a4e0c70101ba27025a0c5630cc12cfe032823a939f1afc4e74b3d8496086a59dc6c102f2273a59cc62d13492cde2ab851a966b1b5c4c44b3387ee13ca598c2d316611e363c683b6966305c41a74b2f8cc62cb631d88c2965711b40bf80fa963b02a458e4b298af62512593c56f0cc12c962ae851a96470b3416b88a10b861a1a3c7c37d0a3d1bc61db86f10f1d2c86032823c963f09440d5821c963b056409347298f7a1ca258dc61b0cfd0dee1bd851c939b27343934b1985ee083411d4aff8a02157457f4713830e1c4a58bc47b0ca52b9e31f856315cd2c5601b80390535286616f8a1896270c5c358834c96231ff43ce4b0f812601ea584c61d16112c3620b8432961714041bb855b0a392c2621686650cce0df41e54b0783960e0428e45df8bbe141c29c4b0589ae106c2244b03862e0d32580c41708592bfe0e1851a84eb09d403d4afd8a4a1a3257dc5a50a06146257cc0cb08612bde28481e10a7d2bd630d86989517198c545428186e610b213bc28104ee01ea579c5d309921a42578c1d703aa272a577c7ef0dd52bb616284ad0d412bae0ad812495d316142f5825b04aa0b0a559c6870d06169c2db8ab295cf0e3c53f86210a7d2b960ae84ad09c90e8e1d18083073d2b8e190829886730cdc03d811706720b1219bc207066d2b861bb851895bf174c2fd4add956e21623c5c78b076d0cde19b82c295b71b143414ad985a223da541c2cf15052b5e19e833f00f52b5648585b1121d2b4e3648ad189b6191c34d4acf8c522302566c20905912b2e0648ac9882a10ba563c6690cda269a197c32d065d2b16264868e9587054454d4ac18c5e218254dc2c50592055454d4abf84e201ea3fdc7010ff61a3a55ec4970192042a55dc5750cc12ae6310842e956f18bc41e4ab58cca2ace33383ca95630bf43414aaf8c5e29f2556c2df059e2222555c63d0d8a1982554c2e310b52a9e4c78aa58c7222fa551c63b0c6a25b2550c2df05c6227a544ca89117d2a7e54288b3153b18dc45c4a9b84a601ea54cc5010a312a5e2df851a8e671fd43994a958b62146a549c27b0b7218420cbc4f709fe055c0cb4a9187b219fa547ca4906a92a36331867e9517178c34c4a898c7625aa543ca5907620ecc1ba8410950b18e431d896495070c2c1a54a818cda0b2a53fc38f0c96113a53ec62d116529ee31b898e94eb18fc320839494a729d45294a798c2a146a53bc3770a3929d61d983b106e61042539c63b114d29c600a8a6f86ca0d9c1d84a6d8c5622e2535c639131d0cbe197807a94d318bc4a04a678c5e2442532c24d02aa01ea531c6391215298631f853a94bf18ec4824a5d8c56296e31788b894b30f9c1f483b294af18e444b4a558b721a02390c417085d1bd637a872094a70ecc1d883d5071128e63108505147210c2528c6470899293e31c8852949b07240fb47498eea1fd43a44a4b8b7e1a02524c2910e9a1dd2523c6210a39291615488a69237246c00a4a43880e0eca520c2ad117d28fe15682a9122128f61bb85190c4210b251dc40709fd28e60618014946f106405648e391c6205c00a4a35917215ac45e473f8f9e1cfa4fcc9f9069928ce31f85590cc128c650487b2945f130c3b1c763087a1bfc3d24a2d86421a3a515c29901f628a63ac87fd0e45289e2ea85cd144b01b41db870b0fde1e2a511c621084e1472510c34f143f274c14c4a1d8ad2198250dc491085d286618b89d593aa0d3250bc4ed142b1dec3ddc7bd0f751fce3f987f50f69284e20a844e942328243e949f98d1a27a64f487fa8efb13243be89f90d1d1f0e3f287c2941f1bfc3b14a0d8ae2146a505c4bb02f213b2504c7fd0ff5281e3e187e5100128163348626939f0d544e7865294071f943f14a018a02157429d49ff82b202a407749fd8e021e7421e49fb82e20d524fcc6ff100d27b630d86650cce27b24fbc415089927d62df868493e70c5c06e868f053227c6400875d8fca1d724f6c67713da0f2a4f7c8010f3f1f943cf49ed86fa14624f5c4170c4d27a63fe877293cf119c49b47578dfe1d5a4f2c4150891278e30384fc8ea31d443fa872493c3030c20c842e8e27064c03d470380da012438487ed0e051be603686f90e25277e2b485b50a3527762bb8610834b08f411c81a50439276e3ba89d98fea1fca4ebc41f0c4d1f063fe87c093ab0a5c4e9c77313a31ff43ac49cf8fc627363f287769397000403686eb0fde1c2a377c0010ddb1bbc37649c98c7224ea4e3c63b1159271637f877c86630cc419d83008f371fd43cd49c380de01c41a2475380020edc37687df0f191bf637e87528def000437c86f693831d6414c49bf8c5e22b23a6c7f50ea109be036826f0e121fb43a643c7878e00524dec0dd08c210fa4ddc1d70baa14b24dcc0e1099610f24dbc3f5097a13ca4dac4b7098a13b24d9c45f08f2213a4d8c45508be11d449b8961135f0ddc21649ad91ea22744ce89ab85a20c2c4d4c2690699) (q (ReplayFast.packedGroup 6 0x244f3492d801224b2540c95915de2a025d1c4c7099a28923bfc0110efd2e8636c86c512292e7e45886870d06169c2db8667173b004c00880090f112e6e009801100121e2a5acc9f10d19294e4738a5296ab122c3304b198c361a5a529caef14a50006000874504052bce5a588b495df1a0c34386650cce170c0044ae58c7e2d02543c62108912a0634186870cca199c2e1892c94df004c00887ae94a71a0c34386650cce170c4f3c0130022238a4d8c01300221e12498c4c30d3524b600980110f4524a636c86d7121124960fd89ca8f331e643d9842509e60db41f783b481fb03f45148ae292471d8438c843e92432734080491f8c7e1b5448dc55f0cc103d60ac80a901e9245e17a805f046923f630e842e820b04140fb48c984ca164c51248ab8df21ec22e2c3810062171411e486b84122e5c00948458ce212ca416c6710246135c259482b9056279c423482b88c611ec4274829889611343258392904f140c313482385060cec540481f85160a241e2481d87b210ca40dc6710fda0b1240ac283067619b4161409980960262090c28b146d039e145841901ce0484056480d822e0b023fac28905911fbe31284328a7b14f430a85408fdb048c1e247e58c4a0a243efc36508651f665438a5286730bd419c407380e626c200ac82d00291f1641487c48f7b20cc3de47af90121eba3d1c8310f451e4640a87908f1720643c5478990221e223ebc82312351e1e41387868f0b20343c2477f90561dfa3b8c8370ee11dbe40e876e8f97199c57243cb903e0f2a1b3c04106cd0e0e1f48382872b0fa41ca439187d20e421c9c3e907250f2e40d83ca8027004c1e5400980120f2a008c0110795005649280148f8b248400a47bd925a00523d7c84500291e8e49480148f23232400a478b91fa00523c4c8ab00291e1e48f80148f0b21ac00a477f924600523b8c93100291dbe48b8014878b0f1400a436786ce00521b4c36900290eee1dd801486cb0d9400a436b86d600523a1c7710e851cc63b887308e0f1dc438343b78f5e0eda036c7af00d900063d780008e7b1f7c39e471d8fbe1c723b3c7ef0f151bae3f786ea8e971fbc3b746fb8fda1bea0d0c77f0341053e3bf814e813f1dfc04f47378fca1e1239ac7f50ecd1c263de87088e331ef43d147178f7a1e22124c7d90491021e3ec80868e2b1f643eb47118fb21f12386c7d90f0d160e3e58582876f1e441db42498e9609220d0c7370341053e39a814e813f1c6404f40878e2a021a384c717010d01b6388806c8df71c2403646f38e1a01b2012c6fb00490006379800094a729bc52947fb8a021fea576c03716b10ce6141833895d30b945aa4ab386ca2aca561c3ed15d128e63388aec936301dc561470386d628e201ac0350e0511ae23589b08ffb116c3fe4ae78d5e2bca572c417096529d62458ae68bdf16bc58c433785060cda0ecc03903b1076e01c81da8bbb0f942ee43ff87c20ffa2edc3e50bb513561f184d489a70f8c269437186c60dc2024c0350091039601b80e481c700dc071438386ce29d202ac365070500ee01d8054881f0f9c207441387ce104a206c3e7081910461f3841088170f9c20540f1807a03c207ac03d01e903be01e80ee81e700f407945e987da17a20f4c03f03d113961f584e488430da4210438586ca0e121c3c365070d17ae1f685ea8bdb0fb42f6450d86d61432271c3eb09c5139e1f584e6872b0d9c1ca439186ce0e422c5c3ed0bdd0e4e1b3839284ab09542c54abf87d62b924ffc03d13fd2996325838f0a711ff606e843c8e1f1c3c036471b80022bbc38d425d8b961a820f2c1e504b91bae37580008ff71934313476d8efe1db23b2c7fd0ec91ce60498a648dd309e455f41bf800206fc37487ed0e7109f626187fa8477164411d427384fa09cc03d4b9984120b0a5cbc66f05851cb613c807a8ddb045400086ed0e592e5650487e097270af411a4b91898611225c7c6210c3a163a268c2f509a12dde14184d18cde083416144cf89a2133c5124af58c9628023e7c1c90a4111462e586028897112c30b84508e1f1f3c38742c78bc62bd45bb42c1858e187c1604b8d91da23e426488ea826f017c09b438986ca0e2234fc5610bc6183a1a1c341068601ea34ec69f0c261a725c5c3f70c092e26069844c970f14045bb4b8581a6130c226458b8b1608625c1c1cb0a352e060e0820904692dfe10481b296fb131421d4b7b80be06240a047818fbe1e023f1c7e30fca1f525bcc49f0af6014c1da4b778c8a178c29c4b758c8a14243134b738a9a0e341cf843b16221e0a5b8c5b70cfd2dbe391879d8ffa1e7421f4b6d85c624523c9c793076d2dae0e8829a96d32d2c5b3c9d3069d2d9607f89cd06a92d8e2c8868496c3105423f842e96bf123c21a4b5d86160d2c5adc9d316952d6606c80d513952d5e06984c308a52d3e31a89a69697037414c4b498ae21472591c38d0a5d1c9e3f287269613198c4f68a8396a6264a4f6c7010cc6257c4988b2f12de27b4584865915691c06331895f12622cbc4b7870113122a0c4c98b0909222ad65a389a49507198c5a9472b8aca198237fc6ff0e55273e13489ce8e03198c46186631692269438085710eb318e44c9470b8e1601b2380c66316922694597896f0c261984240897d08aa2d3c42e8b4b12be24c455a866911f2187415382ab11be) (ReplayFast.packedGroup 6 0x205a63fc3f70a9a23b263ec1c700c208f411a8589043915062b285408a632e94503853098f715145a8c5d30a55205e2e98b508aeb15d440b4c7998aa110263bc0550b7a31d6342861b0a3531ce1fb84f098e3113c2248161014203ba637ca09174931b60e882691431302e605844098d728542784b4197722d0428c4c638b7e318a634c353186a1802633c317052d31961cf852b0f821e0a631c1c91771318618c826506a51d2e20a842c85df1c2c3a582ee98bb141c3134c4d8af60e4a623c37915f1162e2b4851907aa1844304824f0b152e362ba88ea96df11845fb89fd0ee52d5628d8a91168300c402a4adf8d2e1a64261830909e228541a9459b8b3617f2530c6670d05294e31f8495168123d6529888891e30d042f447c78a561f1c38c843a91db1abc56f48eb8c822d52473c381005a1482472c43d177a03ea40bc49b0cc11bf636b8c108347068c62388f48347068c2b88c4c834731340d180af055a0a9c15588a51082231447086350c7623dc47486fd0a0223c440b84550902124424a88eb11da239406e838d02fe238e5b780fa902f068c30a861b182a23cc28088f10a0a188440b8661135e10b436b88e507260db401788ed06d611dc050844f17191bf6452863b11d218d447b82ab11c20a9c46282ad1082068c05788e7160e31740da81c90386222455688e30522029c05280c50dfa2194180877702e2317c47c831714c20d3c47986a31565317e31e86630c4d3176452863b11d218d447b82ab11c20a9c46281a30a36147454a85bf085623cc4448aad14c22aac47c4a6184d20c5c3588a1913f207442e585d314c223c262dc17301f5068e0d188e90c76229262cca0915892ace2d886811566315e30d851898ab1c643e34c518dae1a0a0d1c1a3189b23bc31c88a48e5718fc3954a2f986a0d520d1cc4711ea205c452863511ee31441b68377070223940d184170cce286c21784550932120442088eb072228bc4788b8d11e6305636a8bf4971b23ac1c688ed07ee15345b9839f09862e343c1863d0d8a1f0460a8696945f229431a88f70cce205c31f85010ab214fc31381d1035a307414688c5015603744f3c4b3145e0a6a0d1cc5106ee23941be838106da229431a88f7188e23d44738817189a279c332850318aa185c20a841911d60e441b2867f0d8a1b5c36a8b8d11da23cc22e83f716e623c42ac8bb9034614fa62acc4711ea229431a88f711ce31441be89e70cca31342178c538cba19fa628c8a50c6a23dc62388f5161a313462785710a31313e3108432989b239c2d585bd13cd312e280853e9893034c2618828988f18bc4524c458c4a10ba621c70117e92cee23a8b3a988310cc28b8684952b15b454a4c3f892e10c261ec315187705b41a74c3985c60b54452435186a230de3028c358e2a1de2619c6410902279212cc25704b21a62200c40107bd248605d8a8f06aa006c49041ab84a206aa5ccc289173130c6145811b058909fe5a58c0b0ff906ae0d5821884eb09fc13a4c2f8dc219842af857507252fde3598bf6985b0c5c14c4c2b8c82121c26d84490896187420e8ad1054e057c0774c298ee61ddc3bc87c10e4e1c5429581010732180a613c4c302ca13ea612c15301dd1d7e388875e984710b42178c21805e0e1260fc21503653076142828706c9272e06d80d71395306e3b1829c98330ddc28e86210861305e3458a11942217ea60ac5cb0a55304e264868a982319042438660981f1b84203849b09fd3036491829a98171c643b04bfd81d6107453f4a278c0a17f41fe83f5144d158e1908ac513e22d2a18fc8ad0ac622ea18ec31f063a1bca0a1c30f069e050c15a40d981b22ff2242c4db09090b6e16a82db114d3026190868c980f20d44978a24980b11ec49a4813962a204a242c48509f5300e20d8626980306c411a4bff8a0a147a5fec31f05312fee4ad8013001200443de4bf989861a3a5fbc17f069d29be3338665109600245374bf58b6219fa5f9c6650cce2e6a3bfc77f0b6216f45f8c9550026002400880148eff26344a885b7002600243bf4bef917a16c445c4be38b722f8a5f6c89b0b62225a5f5c6650cce2e72537c84b0cca199c5374be985a62f9e0bc834e97cb12d427643e187c20f9430143cd879e0f342124be38b7e26325f0c36906d6189a5efc3e107c613c25eec6eb0e751c6e46186cb114d05ae0b5814b01f50c9638d80e4828f052c1924145828a051c3474bdb899a0c92191c3230bae1a325ecc5cb0a751cfe185834f0ee627443b28a0915c60a5c15982b517ae1a3c34680d501b209140cf84a9022a076c39f872e97af0c445d24bd589362c9a5e9c5d30d1517de27885f70d210c96192868e97a3256434386830b4e16dc333892c86eb0dd42ad8518979f043426184b2979b010c0804bcb8cca16ac3424bc986222cc25cdc903173526c600489b0978f18f432188de97772eec2274bc58b7a16ac5ce4bc386222b125cec8b117392f060bf817110ed2efe4668013001200443c84b2b88da2cac21e8bbd96221c8a5ddc0ed09ca11225dcc5010ab2146a5dbcac511a12ed629c853f04b217aa5d9c2fd02812ec63458baf93de10ea5d6c4b509721e4a5d5c311069a2ea64f48ba487e30fe41f88ba28e1b140438687150c0a180c2c885cb0a3214e41b68ba787160e7a5d2c5d30d192bbe2458b2693cf))) (q (q (ReplayFast.packedGroup 6 0x16ee0e88bd88b5316ec2d48bfa9a73047c09f4d2b8aee198268bc66f0b120b2a422c11f108933763108518999b00ec3304c2f8e0219fa5a0c63f1681162e2d9858a8b8b0dfc2e24383870630ba091c00b0245331e20a8cdc983f142c60f4c77807e010429e4c2987d20fb429e4b6f8a9a30a2513c6af17490f861f08a268e7f1ac439f45f78d5e17da2e7c4c916dd171601585c487e3119468b43e387c60fc21c3cc77070d0f961f285ce898b0f8c26249cb806e272a267c3e3099d2e8e1f18ba28fb329643ec4cb78c4234e263ec00718f9301e4ae8c069777193c5dd486b851221aa647c55d1999205e2a2881688b311646474c618d623182163c645058d30be0208c2e98571b3c61547e585161f92091c67102452cde2808b368aeb1b842ba45418c7e150260fc289183d0dd6280837497871acc5e14bd78d622f5a416c41d105901ce0378072993b193c6954bed8b6232da5f1cbe317d92bbe3208aee925b256449640e78186039a606c66f198d0e0e0208382872b01041ca439380820e4a5e3c95f0012355a01dc63d00762cb44b74b3d993a03ea52ac6d514a900ee31e8a830076072c01d83810c2a2d22176c6150ade29da10dc20d059100ee31e8a831ab2358c2f8857105da18f4320897d0c7e266c5e386190c2a032406288c310ba1dc406e81c314ee146c28e89450caa0f641c68465181a07440d9803b0b7e2d3a01dc5890c26172434182f9167a086c01d81f69ac70bb431e86151342356406288c30ee2070c54a8b4e9ab3195c30b842e85db2f1c31e88c311060bb46ac89890c8225f431f899b0c2a0ab442e80dd02e602dc4718d63128a06d42bd8a770eb1358e31e88c30c8225f45e382ad052221743aa87291ac11ade35b86749ac303742308c5a9abf0fdc2a6839e9abb0fdc1cf4b6796ce0a5a6adc9cd01f50bb631e88c3059a18f430982e105da269c5d086829ab318f454184910c7a220c41b83830c8225f431f899b178e18542b882ab122a0ab4461885d01ba02dc0b888e3128a0ddc53b81f30761238e1c6846511c5355e4af801300221dc26aac8ad0f8e22d2676c93b0f8e25ca40dc96b082a25e202ec05d006208bc1ef412382460a2c00780050792206c67682c88f3b0e343ce4d538c6a268a6a8c2870f45353e0f3864d1895353606687a29a9715cc28c4acf959e22fa6a4c0cd018a1e226a3c62d117d312e2ae8c4a9a8b167c4c84d438c7225ca6a0c1cb070214825a0c5010a722ed41df858516810e4602083909a7f18dc4594d3d819a1e2269dc7bb18e534e6216842f005e02841b54d37899231ca69ac28b034534ce31c88d48f8f15342e987c69a6314240f0853a9a5f18d44534d2d883210ca695c41d01d6114a694c3f9030213ca693c3f909e1349617a811b027d2c8e2a48b229a47034c51b4d21899210ea68fcabf08a5347635b86b91211160e2e682010b05346e331869b0d2e096c2f485850cfd0d46361817f07ee0d4268cc6391145345e1c680dd18f214aa68ac47707ee1adc3f94d1382360482627c381189d1fce0b984bf09e61fcc33a4c5598aa10fa688c7b718e5313e58380cd189d343e31d88bc875f0fbc02183ae81e32a8c45940a9815203c2686c63510b5342e527883c9a1318d441e441187ae1042683c7b7136d34164c386d51305340e4b686d512d134064838269112533fe67d8cfd84d22e844894cfb913e1b144504cf9920a09a44484cf7921609a444b46e399ee1b8c36c899e99ef243c36a891299eb18d446e4ce399c62372679c6350c6222e2678c9050db225b2677c321174933b6129821899d718ec4514ce98c62242a672cce519ce258c230896099cf11b422d897099cb21344288457109d338e31888d482b31acc56240f182b203c2670c0c9092e10d266fc0bb008a040266ec47d085d0e2626c866b0d35009e013838899b70a141b34cd98d761b0c4cf40bf817e02dc4264cd7930e335631a88b699a722e431888c099a30bb41708912999f18c44894ccd8a02072c0e183670a7d26c631d88b690e321c44d847c7871a117426487c69847105423e8c2297571ac45d54ccb92b216ac2de892c961f05445874cc992b216dc2d3892c998f19a43388bfa84af094c12b81b2980719ac3238c029983004c6604cc5883e028c2594cc3802200240674cc1802200241e5828d17c128ee2478a3a997f12dc26384ec997b120c5094cbb8e7a1bca120c241047e14b2545c6c70c8a2a2a549c6db152532e62dc8300996f155c54c4cb58b6e1a120c7c18f030601ea659c5010b6a072428d401d803a0dc25c3c557170d32c62f186450d2e058c34c4081810602042784119823212ca657c051075d32b63b98bf699571054240842e995305fc35d835496071a9c5814c4d890e1b3c6158ca70aca3132653c63d0d9e1982652c5eb007701c401d4ca38dfe03fa650c9e917ed2326136859d1191327e1c68440993b28a45a54c9b9622110264cc0dd08ca0e34606415f89b61124225861d083a03bc0af869a992f1bfc4034c958d1e28c42764c93882a12043208c9198e210ba647c0dd190932363708c10991702bc0804b598a7e14e40e885cb16b20a5a644c0c90869321e5048c12923718fc48d45318ba614c2262c4cb098a2892642c38d087d2aee24a8aba99070c6418d8a248baf2c4421d45cf8bae173c5124c818a9a) (ReplayFast.packedGroup 6 0x22c44a4849109ed0bc619c82f112a61084466894d08c2037415585c905e2254c21083e907da15040e8894d112e0e9e264876285e3253415589030b920bc41f483e70f8e24cc2bd83a7109605fc24f8461129212541d982a70086233406e831701fe325c573449f85e217241558903129a1f1c49983a71096127c15388cc893f132418b87fd13de2b9a1d3c57b093e0e9a4a6c95112990d461a8835292a30fa41f58c33129222c631d88b0912f23342e48c671205223e64387e08feb0bdc34245c984ae256c4af86630b911f6635f89aa8f1f0c2c1a6465b82fe273a32ac38d1abd123616f89a888970604136835488870e3421d442183ce1594614440b8cd21a121e1c41906d10d4661a860285e303444aa857706a2254406882f112aa0f9c1f686090daa18c44ad43519162255406883ed07ce0bc42b486090daa0d42068c0d112b10f061858be887730b845f341ef83de0a7a1dac1c70659057e323815e874f014c52c43518c6a256a19cc2ad10950bc61e083c305e21dfc31c88b085e3256c12bc635116106be02383a681a318bc458407788860bc403b80d10556240a068c2ab01a2275448a40d1854e0aac33482f9114e034412b8339035e2aa219cc6690512142c313841514bd095e1558689114e034433482f918a20a242f88007001e0e544838d830af606bc55483c90a1608543fa86270586045c2108347092a01c412b81f30fb106be34285bd14c501de1788443067201dc068c2f90cd2195434140778cd20be403b868480f3141450640778cd20be462880d112a6174c33482f911620f0403c807707860ee4358868906920a9c5df8347062e2e64447826905be27e20d4c1c30382171a068c0d1155208242d581a9054e196c3588349112e33dc45c898b11aa0b7c2e98d7c83530d240688aa90b56085417c87f5022e0a2433482c30a16189c1e482090d12001c34181a900d201c41538346835310541ca85f1035210442058051012a15ec24a878f076106a620a83950692001c1da83850f1e109c2bd83b3055a01440cc40d184121a2417c866905120ef434186d70d0a16442de83dd07b20f5c1da8627035e06a40d882c30592045c55f80d10cba10b2068c309069203441c9865b112e33dc45c898b12fe24ec22582df0a9a0d44224848d10a503460068007001e15ec5bc80d10282066439c8d568cb718e469f44e38c7222da1dac68906920a9c156865b0cba0ed420a8395075a112c27186391aaa22da225c98b19da25fa1dac289000e003c0688421028204fc0398199157e27fc047844b076a0e4a554c20905f219a41448007001e004c08f82c91aee06c44f58aa886730bc417c86690512001c007803b0b92082419c89d5132614140e185710a3616f42d5801313d62e04554c2ad01a1275633482f915b5172601d83ed07d6257c362869689c718e445d433985e20be43348adb16a50bc646085b312b60824460833905e2244c554803b158e269c44f8269051217c40038505038615c4313851b0a3a0f642e484e30d461b0c6668987084e126c02a44e385e2244c0e18c1f03be23740e882cd09c60c244ea44e39182070c28285710a3616141e482890c4e345c3508699022e1b3c27184150c7625b2554c89f04d217c43588639132214140e185710a3614741ec85c9183e07440ef8a1911b90ce646083390a0a16ce31c8990867323044ad8209113e0a242f88aa91322070c2b8851b0a3a0f642e482150b661fd460f830904ae045c0e881df11ba0aac489834704d20b7c344829713a20ab43b9834d067218ec351898712da361e2488ccc955318e44604a0d83862832221c5f10a1208cc31f81e10aca14ec29f82ab054e0ab4554889f1226230446e885b04d20b7c6c382890886189a6c3c5cb158e36163588d7c88870e2c2e584430cc21a8c6c28987194e35f44d34d8582fe0d543b98b11137a18ec4bd841512d9110e22183910c7612544b64aa98c7e1424144866905f2189c56d82f90cd20a245544b81877a2dfe08f8d7695532b0c5544acd8936121c1c84aa98c3a1a12435c9d105391f364e88a09185a1ba65c2868e8b470edc3e685a2846707845bf4209841200340038acd05ea08cc43582c100ca045c00686e91701245e33486828f1f10a40a0472d838a17043c74233801a08cc48b8739049a2aa40ad872c8673336419c835295530bd409e433982fe0d34554883c846708240068007159a0bd4144806500be004c1978ad70a161fd4337815b06720d1c12b825b0466163a48bc209001a001c56682f5051207045c0891700ca004c28587f504ae056c03d4d839212243c47f89150f8e24326c0c8bd174a22ea5dbcbb711a535fe05b8171151d35f618b89f89af71b1433186829af3237c36788d29aef04ec09f808b00d135d619082968ea31d441484d7385fe16fc3338684959b0bd408f8671103e2b326b8c495135d35be5978682875715a42908a790c2219841ea83ab081935b631788da9ad70e043f7460f8c1e0f5c3054d699ac623726b3c11f0279359631788a2865b018411e4213865a084c16147f58cde1fd26b1c63511452e5e10382348e3f19c408f82c48b6716245cb40e58e1e1c7c07245a58b6616945fd4a2994520a626acc30906161a6c33681a296ff0a2428481c116fd2f662bb8bd8992310546484d57811e07da5ecc6410cc1)) (q (ReplayFast.packedGroup 6 0x125c58a8deb0c5e255c6dd8941099237fc0708e2d1b7a032431c8ac5131e201c4028e1d1bda2714507876d0e32227417c834d0302319c21d81a3047e01b41c682b30e8207f40ed4e2d8d660c5c0ac4deb859a0b7c167862f113a37ac0d14d6d854a35b2715c50514ed38a655f82ca9c4f18cc4604a41855a2902712c2cd120a0be417f81a319f22eaa0acc3b90ee628240ac4387870e1482711c5030b56146a710c5d30d2105b6266816c9483386c4598e1b0c5a290270fc8851c2e218270ec1c90b7e0bfc63a86870ada1b9a70dc63b1c3318bc4b54de785f2379a5cbc271172d385e0bc82e5069d385629e864b0721384e31a89129c230a2c31346e993a228243748298929f034417a86250c3a105c20c83690586253c10680089c1f0f6c0344e0d87b2171a705c77314122eda3e6c3170f9938262848e049c0f15bc5704e0585122812701c17905d20d3a6f7c42f0d061a1420b8dee9893274450482991113312434742d5913e0b544444e018c6a370c4d14dff874e0a626fec3e50d1911a62348b329bf71b5450e4df99aea27c434749d78516275a6fbc8bb123e22f26fac2ff110937ce2d38b9c962b2c54412421b8516046c10d80109be319a417c89f4853b1b5414e45ef80c217ba22bc4c908ad37be66486e6830306041338352971318643128b8905310a762b48958807300dc01c829c9bdb36e45e5861d0cce31ac2194deb8cd2041a6f4c02b07092c5601b83a71629379e08f813a9bcb186c5ac4d1f8b7e1a02462c3170622231220ec41d1a3e02b26f1c63912fd354e6a988be9bc3014c6efc3770ae60ec26eecb8300aa14626edc0c9085d0ece2bc83b29bb3032c3d14c79955e2a22554c8fd1551115e22b8a0a96472c8c22e838d18f1375e17b88849b9703246e543b388120eca6eac1f9036536d606482ff1b9623f46da4dd38b961a426e8c8a5178622d26d8c2d31b61373e1bb856b075937365ca88a49b970bfc47e8684972b1acc22f8bc3172a194a6d1c2cd05ca1a0c3428da311092f962638be49b9330344a94b518a9a2d426e3c63b116937162b88a9e802b1f1c00a4dc38c5218bc4604dc18c5e22d25d7c8ad114a22d41c68baf17851f7e1b487de9b7f108c3168a888d0319a43404dbd90fe12644394dbb92f212644b04db98d0a1a0c2d886e69b6f21ec1c6886c9b6b368c34141378016046c09b807a9b6716fc5ff4db190ca22926d7c2e110bd36b631788a6825704ac15a4d2785fe2dd20bbc1771a4d36ae0b481750de536a617b89f49b4f0c6c61d4da59412056448e41079b4a1a0a031c0c9028219943338063020e31ac1ed83849b4b1a146d1c5b90dcd36660648d9895432a8446082e71109368655688a505a22212031c6670cca0024031814082db05b42764d9f98720b6c4604d9d97da16c402a8031166d2d062ac8b409b37030406387bc9b33030406387d698bb199462e4a4b85f6292a6c5c0090026362a1d4c6c70751365e1f7839e95f30e0457c469f88121a7a6cac66b09ba1a820e6c381039a147a6c9c697088a14e26c8c66b09ba1a5a6c7c1cb03861e8a54bc1c9152d36362418aca9b1700443d74d89862609941a64d838ad233326bec6cd0d9e260a340c2f70d01355e06380c10f45158630480970c150ea65c385b117da0e441d4856084bb09743004d55904e31aa6a8ca1506a935362b2857b072534fe332866718d526ae20a89aa9a77198c3648696980b11cc6024d17818a353267bc5af1259219667b82e1059e2192474c905059e23a267bc8e105b2219a676c5ab0a3d336e2ae8501160e189c0f38c97189533463358c6b0a392d5e5ab8c72998704ec09f815301160662660c2f905890a0620a847f0501325e1438cda990f11f4635874a8f8b004400480130f8931ae1c0837d18530f2c008801306c930862de8a8c98231b2c5584be98a0a189a2e0c37d0b8214825f3c6c90cc6136c20a847d198e294444b868309f6028409980ce8ac3178c2b0860897c70de421a4bd98cda0a0c3134bbf850a35425c0c2ff13e92de63638bf4808300f4020844e96eb1c043414b338d862cca5b6c5010392147259acb6d166a269a5b6c6c50d9e261a5a9c6630b7a317c00880ab09652c3e1348ad782fe1b0c1aa4ac782fe31ac1a74ab38b9631a2554c4351537145433f4a5989e6129c26a4a0d8b22146a4f7c37719ba35c24eac565182126ae17f8685112e10b42e18384841310542e440d181a208224d4c0d1161d257e0688cc292b70344660418f81a2063a4acc0d1156509d6068827480130344004401181a20042009c0d100251ce60688738868703441a1495581a22b5a139c0d104e509de06882768e270344389495381a22a6a197c0d1065d01ee068807a85b7068c16782db12252546336828916e9253e066837f08692536668888105c6219a4a4cb6d134d24ce280837d0c4e19bc338892c92070be448b48cd9a761d52458c0fb170a31ca44bc42d005e10ba425c42d085e2a4461047638a022f2c5da45c988fe26ba2a0c6650cce24b224fc41b108910862b48c8c87db0b3416782df0346227433489f487d71a8c3588bd9133d0fa65f1889f0b6a267a1e7c4ed079e13c212bc31104ad0f9e16682e3059e268c48b81a28673265c2bb899484af0b3c1a740d184ae0342178c5550ca5095e12b895b07ce0fac178894f0dae) (ReplayFast.packedGroup 6 0xefc2c5460d93e22b8a2fbc2b3033f067c0ed45bb959a2d022cdc0d1028204ec030811b0f11086e10d866f002105ee0bd804716c90fd636d83f4899f108c54f44b987e6133a25ac2690b35115e30986150db615b42d88b55084b1b6c2b685b11636146220fc57914850fd62d88b1b15290f9605182ca865b01d410c42ef93a228246ba85bb0d1902b608d8cc31a4a02b4032861d083e086a072c0d50dd9007e344834908460f5400f8e26806f00dc072416d9ab60d4a08ac6830cd223d2041c5b10ada183200fc70707aa22dc63c808305de0b340bf86b3022a218400f88bd02da080650a834e803f12ec05c817f08da17c41a787750eee1dec399879b0e4e1eec097801f08490456166817f02520be46fa81a3022a17dc45e4115834605fc23686b3115e22a440786d5069e0a9c3b9877b114627443b28a090f7603645718d7501aa1a346e88be5056a0acc1228b8d022a0804456872f0e622eb4694870e810731e41ea808305df0c5c1c3408387aa22dc3838c79010622f423686b305de218405c84bb02da1efc3da89c50f36387c212836d153e0c7e2b885bf0f9d05b625d80b902fe11b43598be508ae05b427983f5166622d41fe88ad091615ec5d78723179a1e62177c3d5116e1c1c63c8083117a05fc35988a9101e0bbc25c84b5063e1ecc3df8a09138a0d4c13683e4863f0f543838c79010623a44568a9f0af622dc45e817f08da1acc196831f110a09a41a987731622282434885d3117618fc5ca876291d30f5445b870718f2020c45e817f08da1acc6398a9f063f22dc26488b5098604a445e817f063e068c1968da10bef1cfc1c3c2a711450cb60e488e8863f127c54342ef825222f40bf846d0d6622bc40786730bee1ecc3df8a09138a0d4c12f826904da22141968397063e0ac417784cd19290cb654f83870b7e072419645f782fe11b435988a9101e2f940b684ed09e60fd459984c309920ff445688b50af6122c153864111462ebc3b983530bee09a440388850c6e283c14c88b901a633b25d7c6b31152203c5048dfc85df05fc3598bf706a6318413482ee950f19a4532cbc50d09020e14e8a9e803f007c04145f78d660d4c13685f6863f22b445e86b3034637441888ba50c82122c3468d810d1e0c7c2e5838f14ca130c5434b9587160e3c69088b48f2f19a40d1470787aa013441e43d587aa297a1e6c5c317350e6e2de8684810711b421284f30202020c1e6839b07fe0124383879691d315c42df8c748c1315c471143e58d1a0f9434743d587aa2a8a206c08101fd0f5670d804d0ce618ec426896302fe1acc4748d0312d22e540d1831104ae1dcc5048ac50d1a25842e58a850ad216c457786090c16025c20683d518ae2fd25cac66917ea2a7a474c63b009a386c4748963109a32d443986b307721dcc5048b95153e2e946318966972b1acc43983b90ee628244e882e102fe33e41538bae91d304a431d8963009a21340bf8e1b172a068c4748c889a4703746ff4b95972a37c45424ced889a188454b4b958c76386c5ca8cb5862e326e15388ce99130a9c39f88ce972b013431d884d11220b7c4b18b0f0ee628244e88cf90d6605fc70d8b95175f233c5a58b6712c207443208a9f13f22e942e58a0112cd2e561538e1a87eb12e41fa84f2969b1acc6fe45f78d660d4c6fe84cd0bed0f9626683e4962b140c28d4acb8b861a12026c04d11860ab456540e1987a03842658c9b0ee52bf6065870295ef159457b4acb809a2d323bec31713a2282457e8c66809b013445b82ad009a172631789848aa707040f081f6870f15c42df81c9070d055e2818cec809b01340ab88a68303157428e4157855a299c026c2ad009a2b3c0268e0082173804567404d855a0132031c15709c901361528a41009a018c58a86b3114622fc18b810b10c205e40c0834f116a1dcc3bb841513a228245018553115a18ac2e488b88aa7105418b86b308ea194c2a985550a9e22e445e88bb0d1e2fb4280837d0c96130c5f58b890c4d042e02682a5114622fc5208063162a03245658c891b6a042c45a888505f2117c4528dd1100e271431587d9117222f41bb877c962b0b340858b1510c1042e6ed810b0c3a105c3738685196a37ca031c04d14820a9424188a3116a018c0bc818100c601340948b159b6219a46d14063809a018c4308a41019201342418497054a115445188b5117e22b43be86e7117a042c2aa82f91b991df645688bf09920c5c1c886b30be21df417c88a51ba22ebc5ca8df9100e201445d85430aa607443b6871911722fbc625843d056a313c57f8619021a348c3c4477d9bda041a0c0c3170d661df41a74063809a21841668a41009a042c03186e68217032434186870c3a199c332881d1739018e520804d00c5041e53688be80c7032416684970212018c0838685196a36842d38de717390136156804c809f235c46c88d10f8e232a026c6b3148235b418b8181009a013c317897908ba25040ac887f19120ddc535404f830235b418b8b15148101366f581811ada0c5c3598a411b7618bc4bc8dff01a60564359887f019232246da88fd1bde0be40d18bc3100e27143b6834f056a0594086810b027201340278e0e9b770c5c58ac6b3082a2b2c317883110fe0ee43b989d1141230b406986390d1e263c26189af105106066b683170d66290421184550906)))) (q (q (ReplayFast.packedGroup 6 0x1a9c661471d89220a9c45183170d4e336c45e871d0dc222d44e08773069e059427d84c313e5336e18b86a7174a201c4e28cc396060d3c1348171110a23f643082f511f905b60b8816c996b2a8c5c94c8d854e320600f88ce9727007c4594b4599a6292652485b295fb1dcc1a74a93819a0502524c63519a526b61b6874a86330c644e588e2929f05c405b8a49069d222650489d111122b8a1d3c3a7169523f606888110922213c20c894f0f1203340e380610b3604fc39c8b92909f10bc2168897018a0d92396c8b5114622dc2e7c31701ba173a38ec8bd0aee3232389c491109d08de3208c90825711dc232897081c71a241a48743117e21640268cb50256038c4ce8cc30e5a263c11b81bd080e22742bc8a92846f124c47e820f01961b6c0da8831117e263c66d81bd0c3a1994333889d085a24b413d8b45046e081438945f783a2274414b423787b60e141ec8236841f030c6ec40e3825606d43a18859117e1a241a4804d196a124c41880e314d6051e1bb857314ee2bf460c40e38d621d0c42c88bf0d120d240268cb50926255c41789411a06330c1f6820f0346342418888db028e1ed42df89971b962f5c5d5887f100e200c13289c5141e1db4388834f02862b8c15a8dab02221c7464080e2828f1d0c65a88bf1a06330c1f688590d120d2402684931a16083c68488db03460c440cd86b10be204ac4178927113a26b40dd82690ee62eac4e887651412051c57183230bed083e3a18d0310b232d445f8689069201342498cc31a1614141f686b10be204ac0da8d21051222741348d29054a236c50c81d1183e06cc10785eb1aae265c2ae8e151a61355e58987730d6231ba694c74310b20c5c15288da9a1733044f087a28bef17dc06f8bdc8feb19a43fa412b8e8622fc5358743117e342446d831710b232d43448349009a330c24989e107da33043d181c307ea26743588d0b113a1ed42df8d21132e372c0d18bd710fe201c4e287570eda0d3c09582909a4319a46d44d0b8e86330c45f8689069221640268cb50926278466087a303860fd44ce86b107da342446d8317091a09a43ba8d850e9a174c1488997015e2bfc3908cca8e5b33b4334872c9a131d0c15288589a071d0c5534be381962f8a396c49313c233043d188fd172a33b406483010cca199c396892c99db1b6c5fa4cc18702330266dc6db109619fc20b8cc899871d0c6a94cc1819610d2499c933072532de0188364996b1d0c63c4cb38b0a2ee250ec6d71439325636b8bd50c2e35c2636c61d0cde19c45f2cc6b085928766598a1c909f1b8448d4743855a20f43a18d0910b60a9c41f83171a162f944278c6d10aa18fc48f87b51466215c41d86a30dae09a4246885114321dcc26481d11412374c5004c6d97ca213c153883f062e31b44288c9510ae1b546fd8cb38c262fd264ac6b3003e21343e38ae7108e201c1bb89c5063e123441d4c6d8ae20a9c41f83170dae1984306861310762fd442b86b1175212325f2c571003e2134153883f062e105432086611bf6324c351885704120e4c3da883b170b123437487728d232e143484a6f882a331c32086fd1a9a31c23a1c83d003e213434484910902125442883910d66342442d82a7107e0c5c31c88530ae21d0c42b86d517ea186c5378be5077d1d0e00f884d054e20fc24888510d66125424083910e86215431f87b5189631b441d4a1d8dc2287247ec7210db6332447e867e8e87120424a884f0f8e211a2edc9d10eca28246ba82b30d1a09142c085f70bb61d0c3e84c898c9a079c14f4c758c5a18ec00f88be836306c42864a29945216ea630cba5132d315e004801317c11bd6334871f07362f2c496441f9aae107a0a3cae3064617dc0a387410dea0ad404e80e28bef17dc6ba47b58aba1ed22c1c5950b052bde1a48af6838b07146d94c118cc63042623c3d70d0d2f963098de496a716ac5a94bd98c96364a2cdc2f50b352f361908df8826f0bd409b4baf8c9a336a5d6c2e11afd2e5636d8bd0971b1aec7014b6f8d66369a225c6c308950fae35383ea96db0bfc5654b5585f2359a0c0c50103012d0624b8c46876701441d94af7825236c210dc2f504352b363348cc08aaf155c65949ef8ade27ba543c64917b1290e2ae8b6c8e5b1414396403d807a32da503c63f15ed27c61a48d9e91eb1b2461048e98c8e3652438c6471b210fa628783e88b5316e42d445a58b6216921c1cacd07050f6e1ed8de88f6b140454b40ed807a03b403d417584da05d41aa45bb82e202e407d441f828201843d1401f803e133c20f85bb0be21f3c1fa863b0f6907c60f886108f6b22ec6fb863f159a07ac62545bb883e133c00f868908461f3c31d86d70f6a22ec1cb85ba8f9f18ec713441f8c76107a3cdc6b1091918362df8b1b152d107e29184cf0ae2143c00f8689084618342f886e108420e547138bef07ea109458d8b83077e015424d81f3083d18362678571003e389c36b86fd054e22d43cc845b117a228c358831701ba1e6c0d1860d17ad14c62a6838d0a61009e2bb86d7004d1ed636b88ad1176126c572479b9206162c430826902e202e40b640278936101c20f8575075a184c54880268b17375c2c545878b0e14323ccc2ad10791e5e2e98b6e8e632e9450388168e5f199433388708b7716ec5194707859e1e5c36b82cd0d05162e1588114877f) (q (ReplayFast.packedGroup 6 0x5b46848d030ae20e44344804f0c7e14045838b590f21013e0b68d030256013c1a88d231a4222520b6cd0307220d244bb88d11a42224c0b68d010c7e312c0e88a188953340c40b812b116a22f445b88a302fe27043d98cb286a31e6c3b9877b14121eec1a8817f09922b9c639893c86a331bc4c0416d869224dc4b8897712ea34040bf83f70a9a174c1a8409781ca15c4344839100aa28bc11b80e306921b5c2488a1d0e261834153866117ca185c628867f143610b42de851702da068c180813309f613fc261840f0122025c0fb81d10a621ac449f897711b2265423280dd18ce0e34605416d8dae0a9c50e890302da1ac449f8977117a2f3446c416d89222f9436b867f0b5615c43308617085a31ac50d80f70c2a2c1c48180cf198a130c0578c51059a0a9c306868907221c4c50e816d095227cc1a4897712ea34046ab44a9854e1c1c465416d920622b445a88bd1146162c430846501ba09a40b640e5945e08dc071873114aa068c153873f01ca1acc27140e58be204ac40b8c8d059e356c0948de302fe2fdc3b9877713a21d945048da50e4e204c15a8bb717b61a3c66f84a916ce176c57181d501c9323645a88b70ac6228a39fc12b1a06328451882cf1ab604a46f1817f17ee1cfc7054a31825622b445b817f1ba228c46594a55825619a464686d5054e240c52a8d5b99b6235c06e8d231ab621da52ac8610e5a0b941668a551109323609582a7102e32344bb8d099306348c46c4817902e232a646c2a71a06235c271817f099231cc3d98a0913822eda271c4e312fd205e09589371a4624e2398c055145e08dc07186d709220a9c395881703461cc42bb86610c2e184c636481789221b5c334881718da15dc30b86608e63124439886b1131a18e445e4731984e1cc44654c278dae309c62acb4b11ad309e4e8875d0ee620046c0868f184e095a46bc9730c7222d2398c8d911a2235439888d6902f124415386d709d219a44818c5118da0bdc30b86610aca336c40b86b118aa24fa40bc817115a24ec646893e902f205c62ac977117a2f3643e846501ba356a40bc45708ca037440b88b91ab621e240bc465102e22ec43d8cc31131205e1c68c55102d115e1588973116a2f34661887480ab08dc1a48055003e34a46e286fc80ab28bc11b80e30d120d241c8801f1a52258445986d7153e15c464d860d169622444e887730f36342422b84250b620fd40188b1b03d6015462583be9ab705c405b8a2a9a6f22243b94bf994122fe44144a9b89021b5c37e874b17ca2a6a2efc6d50ad218fc5f685df18d6199c5fa47c58daa186c3328667077e1f12650c8bd12ee260c1678bc297cb1874332866717c928762488a1c809f013c4694bc399422f0a694c68907aa22ca68cc3f709922b1a685c01f12c5342600f89689a071acc3588982996722d469b88b6991b21b4661888c945f08dc07180f70d120c4418b81a3196615c45178641191a10543708c93072614047048b07160b28141458366945f19a41c8801f070e326c15388cb0e0e234c60a83910ae21a240278501160e1e42383c6690d121b5c38389030cfe1c4c68f8bf510c6164446b888711b205c42a685d30d6209a451785fc8dc3105424086410cd20a0c502850107261b845824cdb9a322352661c269037a2eb2659c31718930e1c1538d3293571054020866913560be4427868518921d2a636c6d710953126702850b1c192f36449897105ee1b5c08a4237846e354a499c45313fe12ca27cc66f104d0fae23e84150e9624cc624423781c62d1427c823707d51c7600f896c87d715c44c386b302fe03dc344834907d6190415388dd003e0c5c4b68481082a324c33083930dca155c5508553869e10863e6877287d7250c4c3847712f60a9c5e688dc846f13e44198b4501c603dc344801f12da12442b882a711ba0c5c636841507d619042108237133e0e4c4608501160e1c740d189f111121dcc5e4848d1626220444f825f109e01e469885530b5a3292636c4f9168a007c4b680e30d120e444bd871318da2662389c5710c7e14043898c4b176a14e40f58cb298db0a9c4a1846511ba0c5c1c680dd12460a62624cc6d0dc113e65a280e3196a13e42b880f70d120d241538cc3090210543208c93008219841c986e50aae2a8466a86350d4e228c18b8bf718921dca661c2a70256335431a8c87914622d45e6c3171a452eee4568477116d12ae32184150082284c6198bbb01d612ac3a5889706ca30745f44b058c8610540208283072632ac5098bbb014219c43a588970c4e14141b2412b825624e40958461126d2c0e338862693bf19c463544f98c6a13e238ec3910e3a0a2c14483668f2318fc5038bb50f2219bc66d48fd8392277a11bc491046d1c7620a8c6d0c4d1b8620a8b05104e321a27cccb509221a9c5a280e30d1215c4153871d034630e4462881111461b8431f85010e2622f4177877316062f241a7825f04d221840b28885039217045218bb90b5a2ed46358391082e135c42784f90aa6024420746e189221a9c1c988fd13a21d743b98801069e360434781650dc2130c27d48fd95c62d2c06988b50c82284a298cbcd1196235c46c853111a11c7638e82e911fa2a8238ec4910ae20a9c451831718da1a9c38e88bb0c7e14043898b07117a330c3b98a090d1a172c698878919b710647084cc3862e) (ReplayFast.packedGroup 6 0x334c46086a7102200040718689069217c415388a3062e01546c08807141e0824579405586ee126c5858a430e26072c0e1830706ce1064427404f974a262a01ec643190100060718689069208dc01e8927105e255c4a088bf0002021c02a81a306220b3c027898502fe1acc23b8bf70ee61dd43bb877b0eca28243a687270f760ad41598bdb0d1a1a3c66f809d0b02090c26383e309e601640ce82910c7202bc6f6898e80b31bb437784bd0f19013e11b80870002016401e847d02b222740278be513e9056601e8237010e00045ca899d0d62016423e88bf00aa068c1678311082a20c43cd863904d21dcc4c78bab11122f940ac899680ab00f407180f7046e0164000808700aa19a434483491b72013a02ac669082a11f46638685085a225c1ec8c231996135c416849f019d0006071803d117e25044178927046e0d24166805503460c440bb898502fe1acc23b8bf70ee61ddc3b28a090e4e0ad41598bdb0d1a1a3c66f85810486131c04e81ab113a000417f819d129e21fa0d5c21f03fa0c0409486ec813b02cc04e80fa82ef01540d1831100b2021c20a823701c600f441880f708fa331c44b804f17ca33b44ce86b102ee227417f887f019e2f240508bf90ee505de01e8237009e021c02c847d17ca33b44ce86b100aa068c1888415059a22fc41882690f362eac3b98997111205665d788da80ab08dc04382cd01c600f445f8059128220c4344866905f221fc0b880b7009e05644c286b308ee05dc5fb894f0eee06d439380fb01a601544ce856d0b622a5453c8521166e188c282838107262f84509842b0839015601e894101c608dc17c887f02e222fc05b8159130a11dc166817717ee1ddc3938101008e1acc3bd87bb197e1dcc504882f124e1a2402a89b7099a2d320bbc03d02b2261402788bf01c608dc17c887f016e05c417b889d0cd201640438415059a25043448309062e236c3278283175e28144138997072614140bb899d0ada16c40d580eb1a821e8a0d5c2830c9e0a7c22981ab1c5105de23b86b3161e09a43cb4159809e038c01e823705f221fc0b882f7113a19a402c8087082a0b3441880f708fa331c6768897019e02844ce828b10521ac413483eb09860d54327864b0ee6236c4cb8a09062e388202cc03d1282255c493823701c625e40278059034622fc1678231130a05dc5ca899d18ea1ac40ac896b04fa227443f85bf150235cc5e589f5125a31ac5f2806509ea0f7a118c311178505de01e88bf00b2068c11b804f12f225044ab892701c605dc44e85bf05fe21fc13e86a30d622c6c4ce80870cfe1994333892d18d6100c28f823107bd09f605b8171059e0c44232894f16621dcc3bb876514121c9c159868d19be040407d8243033a011c4e54177809e00f411b808702b226746768d3f0849056602c81a3007a22fc1678311009e0e444bc80e30f3609a45d58773132e27046a788da810f00f463c4059809e00f43448237069219a413e8db9007a09f44c286b301c6013c4a089790722255c4938237059a0bdc17c88bf113a21fc71688db1a9e265c0ac84650d66132402c838d016e05fc1a88291037606dc18c405982fe011c13383f900b205dc04387b886a313242eb874e84fb00f411b8669009e22fc1f38b95133a31d4358896b07da3484342889d1996105c1a885310f3621fc3b9827d10890d4601e8237009e0f9c5ca899d18ea25ac33486851996105c690889d117e0fb435889791282255c49380e306120c5c46d82830dea21fc3fd8351132d0f9e01e82370cd2013c16682f910fe0f9c2548531807a22fc0718171009e0e444bc8237069e253c3b981b5141227041fa88db133a353c63043e7807a08dc334804f07ce12a635186b117ea26721f3c03d062e236c45f80e3046e0be443f82f7113a0b34334804f072225e44a08957124e353c4cb835119da26721a8c0b702e211941348bad06aa24840db877b0632011c1fd80590e1101564c283490be20fdc37383e7158d013e553803d846e19cc07180f7145e01540278641090210540208097054e324c1c98d4d123e1cac681803d0a021ed458380e5034636841a884a917ee1dcc504868d0d1e172c2618d3110520d9c294c0a1195512a63208d0511a62e1444a4351916e228c69b8bf681cb3824582403d81c603dc11b8055009e025c24082a719260e4c48f8d030716190420a8041145e00f40d180e5059e378c5fb816d8ee61f3469940e59a06105445c88ad117a2eec45b88a30aa20fdc4448783135a0e7a01ecd0313562f0401e8d33135605b417082df01ca217a0b6c4150aa500f64d58bc1082a38243348d03115a22f45dd88b71146218401e82e5110a039620a874b0fea225c1ec8384807b0fdc20a8041069e2b1c3b984c313a220a45c4803d0c4d025e24082a714dd013e02a8a2f046e038c1c880e5012e04ac02781a302da0a742ef82a7059a1cb4254893712e21acc1a844a9853a0b343448bc30daa1f145fa435192962474412897111a225d40bf8bf716ce1dcc3bb81d503ae2744504877d0e4e1cdc571868d0d1e337c2ec852907c62bb402383a482db013c09583911a06328451882cf054e205c0b68d1911a62d2c4e8875d0ee620043cd8bd7112a318c4c0416d859e25c4468816d02fe2d9c31f81d1189505b64b8897517ee27a45eb404f8cd23054153812b0952))) (q (q (ReplayFast.packedGroup 6 0x15ec6a6893702be24e21a8cc73008e0d421d3c57b11d509ce16281170586081c03d871f0b5209cc202805d164108c631d8230870f130c4fe43838d8a31e2118ce2704620b342118d7b18f10d4645584d48463108c1188c78863316dc5464231870e108c118863d18f108c62118c790462389c184830b114a0d4445b80dd18ea2cbc362869b09862cac05c831886a3037463a8b2f08b61b2434d84c30ffa1e9437f85bb0633240c430430396da095e1e5825685db1b246b74231884631e4118830b070d095e0088c56846318cc18482e704ae11cc2368231116a2b4c45b423192f6261c11889a284af095c31982e7084622d44528c79061218cc4608ad3116e1b0c32386c50d36130c6bd82f91bae21845878a151415095e45e83090c660b9c45a86471b7e1b3434d869909ba13842f285e10d9a23044088b9d00f616dc12b42e78cc619b447b42d58506322213ec71f0011095e202827513b9057e243815e84631b3c56841fd83fa0aca113c13f0276019402f8dc883e33494032821a83570b541738ad882ef18bc000413391760e3c45a40e398ea25943158000804f0a5c14c81d703aa2bb2000c027003e07c445f83ed0266007c0f881ab004e0004113889d117e0fb40718059130a0bdc0d1823102ed089e00f88bf05be04cc00081ab03e2082400f88bf05be038c0008027035607c402c89850d6605fc1bb8957105e0e5c4bc8461099208c40d182f910fe02dc2b98243133a16c429081b5175a0a444a7826704c21d5418d86fb0f76089a121c0b705be05fc1bb8269161e2eb43bb877b036a1c9c3dd8b0b020213c41ca83ae8267007c1a480e30002009c0d581f100b2261434482091b7225e4334813280b30ddc2478059135e105c6658d4a821b043426187ca844f1e5423084c909e20f3c1ff41f1803e2a9a0d5c01f151105de1048978812f0ddc4188573189e025c0e18d171a5a1f7a04bc377144629dc21985051a2d009e00f8027117d01662478621135d009e700801f8002009c00f82090002009c07180f70916007c1538177012e324c1c7838b0c820154339857b11d61a8c20a8041035607c41138059059e0b840d1804f0486095c43c42438ce6190420a8041048621ec12bc077109d090e18b8c7b0ba61f243e18a0f10021a446164059882a0162113c0e3000203dc0138641003e0a9c0bb809700aa324c1c5838f044e06aa0f8c0e3000203dc0138641003e0a9c0bb809700aa324c1c5838f1a6606ae45d88b9114622dc45e831718f61f0c4008a2682ef0004013801f04122d1202cc31708422fda00fc027000215ec1a48cb5003e1bf46944027800206ac31f8177004e2c2c0f5827d191d009e000817703e2009c02c80e318920c5c12b84e283e306ac0008177054e038c344824303e2335c5a287131616072c0e1836704fb10646b84243854e35a20d5c0010af6009c1ca8177092a06ac02c824306ee0a746ef83ad00a210444f7424398920c5c12180e304af07cc46b42438002009c0bb81ab00b222dc113c001004e01646f141f1862e07c44bd81f381ba11846ff41f18c6a22d42308c86835700040bb8495072a2d146ef83770af607cc5238d70832f18d445e4177854e007c07180f7119e258418b80dd196a05dc6858ce5074d05de000857b004e126c36b86610c261a0a0b6cad70e92089a02cc49b18a200f630e86650cce225c21683731851009e00080e301ee1a241a482cd004e016401e8641091615ec15388eb003e1a8c36a86790cfa34a44f78cab0e9610546498379071e138c0bf8177032e068c0b68256832f0be4067800f0516028c0508627089a14341e4858d09ca058c1654177914622ec45e831718de32b2043c08715dd015636a8aba807b016401382cd0002038c15380550e5a00f46f18d430b9e34ca01ec4950af6021c01e415985da07cc6ef41338462068a043c67d13dd016601382cd0002038c02c89870e3a1acc24a82a711ba0c5c2e78bf712f61dcc32084150f9901660008059010e08246794087854e038c01382cd0c6a1cb202cc02700ab0d2400f8d28807b294c1bb8661072a0ec40f982ec804f000400f80550dae00f4013856f192a25a420385b103e20fd2013c03d0002126c02a86d715ca016400f857b0dfa19841ca8617004e286c0438133181e013a043c00101c603dc1a4804f080e0ecc0cb404f8c722632013c49b0dae2b942bd86fd072a009c4b4403d8002126c02a86d715ca007c07183490d62013c2b78c9517aa2bbc4b3803d12c2389418b8873138218340b8877319f20d4a027c6b10be2000424d80550dae2b94071805901ee021c04b82a7009e068c4628c271a65013e35884e905f2336c22b831716961d744008639009d021e542805880ab000424d834902b206ac0bb824300aa021c4cf42438af60c0c0e48a77046f18846b840558d6205dc1a48689000205640d5883300aa266415388dd062e0b340718237110205c45d4834e846f0ddc2bd8c4f16be01dc6b880c506d106ae02c85b302ef18d402c415995460166000849b01c603dc1a48b9300b21b5c0ac88bd080e0e0c2ba8a3b0766185c0cb8133143505665c9800100b21b5c52988bb192a22e424d80e301ee17c435885d30a8a025c15388b511460c5c61389c103461f4c25a8dd680b32e4c000849b19a6016445e8087880e0e0c6e740599726) (ReplayFast.packedGroup 6 0x1b144598155030a096c31c896484b705fc36286890076198c05c83490ae22aac22a825b12d21b0c67c8a2101ba25841d3893507ee2b7c2e5867f065b1644634425b8d8a198c5fa41858616240c0d14155817222cc36286890076198c1a489630cfe240c0c283f502aa068c4b4896119f22d740b2863912ca23d412d84d9071213f44e1840e81e30d2407b82ae80f3198c5bc40199ad2006422c889e803303c46a98aa10032230403c85b3017225b45508689007605fc196897b01ba2d2c51087610d46336438c8abb12860e445c38999071a26f2196c57111822a84344803b0902105412e8ccd133e336422b8b6701a607442344079817225b407b83090616068c17385b30d1200ec2b88c4f08b60cb403b828900f214144cf89eb0b490cb63de8419018a0a2c08d8a3709f20b2c19680f288e30c2c17383090d1200ec3668abb1ab21a644a184c30bc611041c6899888b720cc240845a803300641d78cf30d7605fc1a7877313a21a2401d8635052e0a645a581d101a622d42b88481082a3334234c44f14a21a4c500820907250e764e088b480330ebc00c8cf284bb1a2401d86cd1a55006618581a30cda0c2435d8689007611a423680dd08c218d400c8399117a2c3c2cf82690ee61de433a8b110e2a09721ccc46101ba0c2c0d1866d06121a2401d817f0d9a2aec6ac8699115a130c2e585e3087a22ec3d28b1107e21bfc3d980ff073a13c200cc0dd062a0c4c344803b0ff200644e284c3161e356436688bc84bb10f426184eb04b9006623086bb02fe1fc43fc87f71622271437f87bb088232a407d80ff17be13c41338019073200d2236c635116911a6344803b01ee120420a804108b708243238415085e213c6388951072503c66a98689017203c4222c96d130e2cd422244598c6a2212078ccd50d9e1a2405c841d01e1115e50f848c888b23046c385710b65109631a827e883b361c2b88cf288371c6464241ab99ae06ac1d78689007603dc36784911b0e15c46a68c9119c60c2c1a7877313a231521fcc5711a650ed633683af19ae2a84344803b01ee1b3c6c3849107ea150c2b285711a9a32441da888d1132224c06e8a2107db0c246ac869907af130c2e583f0876b09a41aa87730ef2274438a8cd3076a172c34c83090c722d2c4b943b584d212d46a285fc875f02e40784341919e234c46c82ed8aee361a13fc8b3116e22f42488577194d02e663a80b91659046626f811883c719240f18341053d04c60988daf110904c617282df10c102e631680b8811704fc045813a81731f3c0988c75165e02e41668ada84eb0374515421b8b5e1a12098c0b9117e0b3c0d182df113a0b8443f8c750f9e2cbc5b681311ae629ea098c0d1106224b410d83c7038e17ba04cc0d1102230c4161871f058a1e24103820d173a045c030807b04f20ed41eb83d9013204c40f642318836137422642018ae229320f6c04b038e00ca05ccc7501722cb20afcc35069902e6176815f18ea36fc13f80b902e204a41188423069203dc10081ed0f9e26c459782751a1e1b0c1a787770c761c9c45a8d61114509d6362855f1236178c5458cb1094231dc13a869f0c161a0c4aa8cb883db08040af8c751b7e00ec13f8171046210dc3e78b2f0d8a0ebc1d381ed136212ec68786c3069e1dec31d87bb166622b20f6c6c50abe246c1fc85e303da21c45ec860f0c46141c12b4201846209fc0b880b902be0fb41008ce70c6631d46df803b088a12ec22b86c51a36130c21286c311b210744bb445782e223744bd8cd91ac227341a7444599ce234c20e897084030fb40af8dbf04fe1f3c36283a71362271c25d81710462343c361820108d1109650b834e87db18ec63a8dbf0d9a1f3c6218a9c82bf36fc1538dbf07da1154653845b08e203dc367857b1a9a057c49b43ed9b7e0a9c6df86cf04fe0fd41f689d50722371c63a803b19d608c406e84cf0b76312c39181d110d50fb607b8dbf07ea10943e786cf04fe0e4c0af8ceb02e208c41f6863b099e0d2c45e85710c1a09a4442442598ea1f3c5978dbf0d9e00ec211857516e2133c2d885691636377220ec23108390ae63248683151a310c2d38cc908361374259869b05722bac00782870a1a300a210c62f1179107606e8a28880725041f3c3e7020109fe31d827e870705fc361834e84b723d42d5895a830b2a3448183190b4e100c4ad818509b20e241a285e51a7505563238ad309b60e0c0aa8d3b04b60d12202c62f1339100e54689030632169c4ad84d913c634ea1c1c64715a6136c24289c31a7613f4303840284ff1f3c211838304fe0bb621182ec84ff09fc45b846d02fe218463a87cf165e08c431688bf00761014361834f0ef21c5436188a302fe1a0c54689031bea1644452826916ba22d41d388ad07ee101e30085cb15bd10163e78c75117a108c6218a9e87ff106c26e893284ff108c13f82ed854e31e213fc7cf10c2240c5468c7505da37d459783ff0be209a46a388a5114620441188c75069203dc01d8c4d07ea22d413f8b5d0986059434d84fd1386100e1eb840e87ff2a3431b8bee87f31b3448d855f0bc614f429d844516310fd624d857b194d0fb63b98b110c7622b445d845911690fae317887e87cf011c022802687c71dcc1a54231846231d459643b38b862a321d8ca910b7a2a621d7c6c501ee115423684711556)) (q (ReplayFast.packedGroup 6 0x74c22a849503fe1b0c58783510ef622b43dd83f718e62b7c26185cb0cfe356419641d3955615ec0e941ff82e21a2401d8455092222dc05b812c83a709a40b886c50d1200ec3318aab0e56150c2b881d3016e04b423289c883a722b445d83ed073a0f8a0b5c03b116a20944a5891d016e074c361816b198624dc4b98495164d074e4b88d430ae2361a0a7c0ff02e21b14344803b017203dc4678961116602dc096846519ca0fd449a412d81ba0bb207fc6c50d1202e407b83a7049224d44a388211232224446788b3016e05ac4b186fd1a9a30aa040c043035603c436286890076006405c80f710e621bc42f8863068209a40bf86c3049221d406e8461026221845878b65144224843bd8313062a35643dd84c318e6020401a4043835603c436286890076006405c81d30086221444888871136097422a848106a2224a021c04311b2228c03c8d3280871b14344803b03fe0ce413f83871556115402188bd06a225da021c6c505ca0e1c55584950722115418c81710d1200ec33188d701ba0d4440788af115222b445c83990e461d1c3b98d6101fe02d40588043008e0ea41a5825f04c204b445d85e30a7a1a5c0e884c3183504b605880b501ba15241c68c9903a207540fb86f70dde06d43e886f3099611041f887a50bba053c2cb8581025a08a21d4c8a9115e203c1848313062a3564545870b098622ec37581d516450e6645680dd16220e741848d591516130c64f88ba870f13a4344803b0aee15ec45e897702560d4218cc6c50d1200ec2b88aab08aa0c6403c88bd06a302dc06e817105d90c6603c897684ff1b1419c81710d1202e413f80b706a20c646c38de286a31b1434485711556361c24a8983035a24e41d480dd11c6260219cc1710d1200ec05c89691166258412e80b701ba1154176c27501f635641c3872283ff03dc0ff824989022aac6a68c9283ff02e44b48079153d074e43e886100f20ce20b5c2e5161e1ddc3938d610ef61eec3bc86c302e211dc59989b7096e1b0c23b8c7304d2040407d816b06a2011406a84d506261eac3d486ef0ece074c0ff85d10491096e2b9855d1282238c4cb41ab80321a2405c8d530076096c0d5817f0d860bb41cc896d113e23741728b0f0eee1dec39387bb1182330c05b89911ac225ec2408415076a08244a143b588ee22c21ccc2e9097e11642cf8b0f13b61ada176c2ed110106ae34480b90682111434480b90d7206ac467888711a635e46c3857111aa330c45141ab8d7205c41da81ab03450d06344887310ee1b3c6c3857110c20ce631c887884b7354c00c80b904b605fc19c896d11ba22044cf825d1182115424080b712f609d406e8d61177a11c219ccd5304b60ce46b18cf3032e0ba435d817f0d121b346c183af090211b431a8399069e0e743b9433980320bb631a886084b71a2405c8d7d04b625b44cf82ed130d0c663448d7d068203dc2bb857b1a9a15944b4893f19260ce44bb827f01ba02dc471425b817210920d6c963090225c20b6c69907ae1a6a027c61b19a1006602782a7003101661fb8269161e153461b404f803222746a988bf14d602e44b588bf05be198c339892712ae04a403c899d009e2614587877b0f7601642c885950b4205b44a080970ae628f20b6c6c302fe02e423b8c731666129c37887a7098101664c280b912d622fc16f8b0f0ef21c543bb87270d8605fc13480f700b225e423081ad1242096c0b68a8f03f202bc21784351572189420c83810f46077c0e181b284b725e423081b5036e0a3c07d810104b215cc4d7862114ed09664bc892712ae25041c883f7008e353c30089cb0baa265a0d6c0970945016620a8209175e25044cb83f70a9a1812027c0790cc61924364867f009e016466585ab072213641c48d4f11e234ea027c649082a11f426d8209175e0e4c4f240198032198c07886c5009e221c4428903155a19fc0d1830b14ae02e444886c50ce61a242b883e91556361c2408895112604360bf86c316d1013e00c80f10d8a1a24086804f114634cc0aac6630d8a19fc2c880b9119e1a2401d80790ae223645558d8704d2115424a88d315ae232c0bf86c30ef20fdc38a8406821b0b345ba404f803203c436281551206068c086825b06161b1433181ad08ae05fc12c88d716ba09a402742598616115c0bf84e90cc61b140d6867f12061a2401d83490aee2aec18c85a70256256c20b81191a8603745a58b5d04ea1d8412f80af0e522c3407f83850086096222bc6630d8a06b46a180dd16961d8438c863912fe12441fa872b1276262c2328c8484b7198c3628903021a0c2c33f868900760d240c288b702fe06b445a80dd08c22d2c5ae876104be09a439488bd01f603fc2bb8abb0632169c057804312b62c3420b838502320966002800700620a340fb8c5f04b214341a28a8a835b120420a83a71095061636280f709220fd45f3872b115a22d445d80dd169611941c68922821b198c362867f0d1200ec61085ab12b604340bf86c51842198c344803b0cfe16ac4ad84171ae201e418585910ae22aac22a8481030a03745a58b5d04ea1d8412f80af0e521c6458680ff0a22145c02189eb03ee06b41468b53098610f20c2c93712ee0fdc13486c315662b7a086c57106161b143448aab1b0e1154240897101ba2d2c3ad87610e6a1c6415a810d0879055605c801901e2) (ReplayFast.packedGroup 6 0x120420a804b0d2a113429480ee80ff00a41d7801900fe015e0d18c3900ae046607f88a3116e22d4185817f0d762da207fc68901db1b3c20e405798721a2401d80f70902012c12e86a30d9e03b45e08349114622dc1828861061612fc59887730eea33cc3b2873313b20724159812f0cea07e402b823a81db32ac20a848101ee033463880c5114622f445b8d4d06ce0c2c0bf81c1069e1ddc3bd87270f7618c41da88b91c5622b203fc029075e006410f866d1146203c45788a9015222d4035886102e20ba404c88b70d7611846b084bf0e461c943938b110e6627643bb87b7137204bc33a8b8d06aa26d403f8313119209ba04cc8a30d1200ec3678d8709220fd43958543115a05b445d406b9022034417a8c3100d602643ef859b038e01845cb813f057e26a411a40a9902219b4240841501520b341748b99109e2182054c0a91955010e45c8043115902a6240825d117a03dc4088c4d116e10543368689007631c46a6806b0152225c06740a98cda01ac430841509021a2401d800f05160284051809d0c4e08c4162822d041a095c2e088b90a1a166429b8a751a2a22b204ec28b07c901ae06882f5186234f2025c481074e1cac1c98c928053006405c834901ee20c44b5806b0d46354c33186c9130a05fc45f8029009602bc05b887f05fe1a140b5841702321c8458684a306f202743248bbf0c4e02a402f8279011604743d181c1180102a60cc807b027602a40f1409d92f202e44b5883101ee236c07980dd013a068c16780eb8616288204ec0d1023e04841e2404b80d6354c3648985003200a44bc8461117e05fc363899d124e20bc10f80f70096236c075809d03460b3c1c187730eea1ddc3b2874d0e4e0a4408080fb0c72006c06b82b3033a06fa04ec33b013903ae00c806b1aa6198c36489850d8e267445f802912f2012c46d8649061222fc351898512f2012c46d817f017225ac076867d14d626144bc8461106203dc3da81c9132e03ac54b852101fe14141b683770702250425183c5071a1c846af8cc50e6e130c68840eb92f203dc2b980eb0946189444b8bbe81ff072454b85c10a0624b2075c25b01a607ba04ec6490cc60bdc141833716ee0b1405487f505aa05ac2f48a38809711840bf8275061607640d14029917e1b2405c896b0cc60d2407b841503a6012c01480af016e21fc17f8b6d159210cc4fa868508fe0f6c0b58385028204640d84029917e02e44b581d30096068c16782930c8e10dc364898502fe1b1c4ce86a3124e20bc01483830ee61dd43bb877b0eca1d3439387bb052218e415a82b3131e06740a7845508fe040407d809d128201140a48324805302e436386c9117e074c4b5804b045204a418484150cc608ac33e8029079213740aa88e901d610bc23f8639131e1ed41c985e9193a01d409240eb879204a46628aa5024a263c03a87b50bd100a605c88bf12d610543238663005210cc31c898f01fe3552014c0b912d60c24552898f0392191c33187b5041208bc21581c502ae148428f892d0c4607bc07584470f461a8401485e907be01c4209422f882a1d2c44b8bbf1aa908ae33180ec8453198c43f82ff01db27d4535404b882a198c41882f705060cec19b8815150e0b145bb8b991a421fd4286816b045e08ac0f382d511d21fb40768535009607da0e9c0b912d6105432386c7133a1b244c286a301ee236c0ec81a3059e0c2c1c187770e6e08a405780b710fe0bfc0e9422986160b3c1c1877b0f761ddc393877313a205fc05c896b124e255c31c898f0f6a053c4cb845508fe100a0eccd2114d5074e33189f50d0a10bc219898f02d6115423f836d07fe25041c585511ab906c60cc807104f231f20d5c461167905ae2e18cf682ab13743e540ff87022efa035c0191aa622fc31c898f0b7e2a32024c5b91519010e2cc8d148033006415380428033010c1498019017220bc4ab892712d6227443f82e502e203fc4bc8d5302aa1a8c36486c7130a26742308269161e1dcc3bb87790ef61f0439387150f7626d44db88bf016e330c4908bad01f604044c781b5036e035c3a986eb0b2a1c1439d8259072e15cc58582430092265c21c806b0b9a076429941558cc625e443f8171113a0b9405c896b124e255c4178649069222fc05b8155130a11840b5899d04d21b0c5878bad198624843bb87790ef606dc4c787270e2a1eec07d8101136a26dc06b87530b2a1a0c12c83310ae624c4121416b8cc61924344868306620c0434d8699151617845468c431992105c2568a870362208a0aac8bf0cc6192433f868306620e24098cccb14d503fe00c887f02e2227417280b912d6010c32484151aa6198c07f86a30d921b1c4c2899d161e1ddc3bd87270f7622fc05b8cc3131e2ebc0a7845508fe03ec4a0839316ad03fe00c80431aa6198c05c896b082a21fc0b8889d05ca192407b8131133a09a445f8be7016e26143618b0f19861ddc3bc877b131e1c9c38a87bb175e265c0a7847f1282153407f414f882a0ed44d789408263198c344868306622a2c15c40ff8d860fdc23b845115bd020606e8b11138211042618d58808700640d580f1008602040a7813101fe221c451816b0922234c3618cc302aa23520b5c3f9155503fe07f81710d8a1a2401d816b1126221405b812d08aa1194555857b111905ae0b886c50d1200ec331826902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x140458589af160e070c1e1412b8eda283c14b82b303a23752090c1110ddd012e153804a82331734295410d82f20b941aa40ff81a201ac066878a81df186c30e8bf30b7a10cc053851e81db00044b780b910b902d660a861b0cc6199433383bf1735029e45380b5005a1e2c06280bf014e244c18381c919d1029e0778dad122202fc016878b018a029c0e783010cd230544878d710cd202bc05f82cd114e06d414887550f761ca43ab80c510ce030c42180a5014e028447f80ff0cfe1a8c5d089290d8a02a407689070dc2231a07fc5170a2610b43138481092200ec48380a9121102fe4538a63017e243c453862f12220a7470940bf8176070c05d80bf11fe229c016878b014e18bc6b8891081df072405d40bf914e299c05f80e19a5e244a05fc0bb114e00b405781b50ae20ab415381c90386210c463888b0f16028405380c510ce0bac14887550e521eec05f80ed121224a407040ed872e20640b984771ac231cc48384c3090220a205fc8c710861a8c05f891301c224246b0804b120d038662884910c26198205fc6a31a3a1a946c340bb94c6229a05ac1c314c502ce1de83c90b8d02b630b842c8153118426487a5087a024606e82a7118d01ce06680c50f1501ae06280ac80af19a4333812680a301c410e404f8c0618142be85a28087052c14c402f87e60fec6fe402980520a9c014802f0d8a010c546404983921822021c049005200bc00c80430d121b14693805101ee09241a4804f10ca01cc02b81a3007616fc6a1809108c20d44699405791a6015c0354091978221dc43186c300ff037407540738d8a198c344803b09220ecc33f83f50b7e16bc636841712b50146021804f03460a9c34486c51a4e218407b8249114622d41858b4b13a21dcc59886c3030a22da027c6c50cc60142024c02f003200a402782a70d121b140218d27007603dc124804911b221f44bb827f02e202dc230812c80931b14024405185ee1a0a027c019005200bc36280491179010e153804f0172198c362804300a201cc0d1807f12c622cc07b8873017e0b4c22a81711232251c344803b119e0c2c0968639070625844b287730eee0e9c63189d10e4e24d41f3896680ff02e445980f710e602fc22a81710d8a1a2401d848712c204b464d40738d8a347c54f40519b8a2aaa027c0b90d8a01244b4404385fe1a0a01fc42719b900be01482a700860d24017803f03460b6c027805119ea0c2c31a899f130e04344bd4051809e010c01480190d9a0244524404f808600a41d7849100e500fe0178043075e1a24014803b003219b40278051092a0e440548cf500fe00fc52440a9875e00a4028849100321b340488a490085024613d8577039223f42da85570a0a18441d5809100e207a4100407f80520ebc24a849100ae3364054405789221a2405c887700ae07fc0d640518086013c336802f00520ebc00c868904ba01fc0398051149101ae43b80b701d901461a4894d007607242b88c19199a0e443518057007e02a443188dd11b2232c05b8d1500a2283201fc571039201ac52185010a7e31ac4f5803f0702207a054c12b17820d244a680b5016e02ec0598869101621bc43a887d1b6e21b443d80dd01c232640548af080ff00a41d7825d0086013c336802f0d1200ec00c80f7015e01fc52481c90ae21704028806b12be2c1c4f5828b019d03b65e086890076015c4698971199a04b42bd812a80a32f040e485710a020e5402880b519e901461bb8ddf0a420eb40288410816b18d44bd89431332026606e88e280ff010c0148073994e15c4524404f8cda010c1d7802900320d2407b80d105ea0264248807f015a013c00181c700c22e5c69c80730012083411a827912aa203403d407385ea071c0308b9700060dfc0f687ef028201cc03d40ad85ea0a2c05640a984da05ea04cc3af0086006404c802880670bd403080330b8a083411a407f819a01fa04cca4901a219b4344803b039215c42e08c4f00d601fc21786250103105c12b407f818a013e31a87bc805f010c01483af0d1200ec00c834901ee120402586a3005e068c16d805702fe29240e485710b8201ac027895b0462034c0758cf480d716b458a402f80520ebc021802f149210546b8402f8052010c07b83af003200bc52440418f760ed2017c66d0d121054240803b195631c40178233072500be0208c710726290c280802f0c4e0a2c1b240578c6a2cd2021c029054e0ebc0148057015e010c0d18cab118227c408c404380ae02bc01483af003203dc33688a3118201fc45a806b10c202d4021830901fe020445b4043916a228c0148099116e010c040cb5b1719010e25f88b508c21aec0b880290d1200ec00c8313008612544568391015222f436685770d360b1c26188bb09da0e3404087b280870c5418984610d760ba40b880dd115e00a400c825d117a010c05488ad01da166445c81c9183103b625f87f30d6e0ff43fc8035194502a617484bf08c21aec0b888a9101e345459985910b3a16642c987bf117227140e48bb906aa112c45d85f30bf213141f840438af615c4021406b902219b406882f500d60cfc4aa80f304f2017c0548235038e344c3c440a985ea0af4045407f918203dc07780a880af00a41d78019118201fc02b830900521a2407b88a301de22d409080ed116d048606e817f035503be19f86890076) (q (ReplayFast.packedGroup 6 0x288c21944258486189a00cc019116d0d2e2d8834a883b0b944e741fd88fe0c6200cc0190b91043e0fe810e837f125c0df44138dba2dc21a2c305068903566ba8ae303b603545ee4345853a0a14313434385f21a12001c497000505a61878169069d093634c86970c1615840b183e5049a0d0c1a244098b562a3200cc65108120062208c0dd15c510362d585031c0d102600082ab121100664c3865113120ab44288019081200a4484440985f635ea00cc989055a214432882ab00322422203c02d019d087632882ab055a243c42b800100522682096c12d11e6243c10e8403884226720cbc41505d2189a096c197133d000e001812c83a7000c0e941b1800606c21ffc003196d06fe00181be84e7000c13942278006089a1fec003109d051e001814687f3000c3ef418f8006063a1fac0030fd90fce001881e86cb000c1b2436b80060daa1e2c00307890fc60018a7086d3000c1b443bb80060eea1f6c00310510f9e00187388687000c1a143e58006255213bc00304ed0f8e0018952865f000c19743df80061c0a03dc00300f5043e16e810e87af090c181851c84f7078413d43d585f22dfa1e6c47f08910f2e05b8c5a878f000c21187851b321f7a11fc0030692002c3d78689009a0eec1e283c7079608fa005c00307760f141e383cd0ca2002a1e6c1eb12590f2e2498100878715e42048cae83d718bc3c4412d825a07aa0d0c5230341078e0f181ea87630ec40f540e581ca07aa1dfcaf503d50ece2ef81ea85df0bbc0f543af8a46161a1d6cd4f03d50eae3da81ea830306040f543a99c1207aa1d3ca0703d50e766ce81ea873328040f54395975e07aa1c9c76303d50e3e2918d808713312c0f54387991e07aa1c1cb5903d50dd65da81ea86a32a640f5434b966e07aa1a0ca5303d50cee5f681ea867332c40f5433797fa07aa198c37503d50cb638681ea83cb07940f5432b95fe07aa192cb0b03d50c6653f81ea862b28cc0f541e183c207aa189c38f03d50c1e2f381ea860b14240f541e783ce07aa181c55903d50bb632281ea85d3192c0f542d58c7e07aa163c55d03d50b062b281ea8573159c0f5429d8c9a07aa13fc55b03d509ee29e81ea84df14ec0f5425d8a7207aa12dc5e303d5096629185ec848714040f5414f8a460e52006c5230725002e00080290ee1000e0a78003106e000412188188007053c418800d0006002c121878b00520ab44044243829e0aac418417d82fa103211fcc750fad08ee31a8ace846f028c0ec423386560a0c16142318d863544599422f85fe1a1210dc2ff04360c0a116c4971bc108ae17d89f484530bcc48b421d8cd20bcc36c868284031054241842e83d707ac48682ab117618bc4cb41eb8402265c000899b055a07aa100c62f1175067e3638a8c828715ac570408586162714507876d0f1e0d3c14b82b3028608fc0428cbb033d07fe0308a9283f30ddc67041ef8db21b5c6bd804c83db2f2c1c08b0d001106e60648bb282af10b45ff8157082e06e20f5c651005221520f4c37319c1078e2808b2483b312b45a1410f856a0acc08781111249074e08f813f044e018440f41cf8ada2a5a081c103014230920dfc1470ae6378458381c306cd06e62de8100835b18e4317898e826304c445f41ab82d6222a0bdc2690d7e194c3f18604829f18bc408412f8c56242a080c3cb00260024008836506d210b2025c0b901ee00a44b7897d0096269207cc61d0cce1994219881d00120e1201fc4e90d12055424a88ff016a05ec48387c7121a18fc1c886af108617c440c86590dca18e44858501176a16ac01f8a9918ba0e042158c1d0fca052c47040ad8ae2040447f8aab016a0a9c46380f9121a06842a6812f15361b5c15680af120e1984421838d01ba11943ce88e3015a1e0c0b2836d1b2e13fa080c23706ee29dc053843481f30a9c4638aab016a17c440c82ad1466210c49486d7029e04b4280863f11fe11dc05a83f7122a1abc2f88819160e229c0d5838b07221054080862701ca238419081b10e461e0c0d6875d05322e242618c7301f21d2c1b683a08357140431f8c4b176a07ac30441a191fe013448a8909016a24341c987c71926241a080c64105261a24274804d19260e4c45380b50be2120439586e51a9a210c47f84770d5e105440c890111f61ecc3df8a0903621d5c37f81ab11c2219c0b980b701f6337c08080d3008e113455f86e906120c9c14a8aed03720a4416682c103f206820dcc1b9036e242c631888a83630c8444441ad816a1abc24084150c821edc40081ab10ce05cc05b83b4835719cc05a8819109e01dc69888e10b9630220c2c4ab1925053e5f286e4816b053c05a417b8902121c0aa40b5921e15dc45380b502f623fc24a8a5e82f7229c70988a714c606144838651147e210c453817b122a243c2bb80b5054e231c31d89050922242426480dd072e0e4422a85df121a0e3422087a5141e2b8c470866917e906164878577016a12040c2419d816e35820bdc90f00f2298a0b5c5af079902d60a780b502d6198430b863d114e10bc0aa416b829e02d43308617114e286c52f40b5829e243c0bd890b030a05ac51980b501c105ae053842b02d603820c2ca73120905ee31c88a682d7243c4858ad50ad214820aac3d51229053e69786e28297158c46341498cde277a097c6d71436185c5548660825b) (ReplayFast.packedGroup 6 0x13f400c419389f600620c8c4f7003106360c98018830f061c00c418589ae00620b5c1950031056623e801882ab122400c414b89b2006208ac4db003103fe0c6801881df124c00c40eb893a006206dc6db003102fe364801881531b4c00c409189220062035c1910031018e36b801880ab1b7c00c4053891e0062003c6c70db6001a026c5ab15c101262de833080070ae40014041808218bc4ab4041855a212432882ab12020004014895c807f125c02940078c6a00fc31780070002269402680ed10ba269c020834100920e4402a89a107661d6202ac701007617c431c89930606090c025c3750b5619fa024c001086e012a020c62f000e00044d38049007e0134076801910ba015444180b700c6105458480410eb200044d280ed09022c2420a8243032e01ac44b877080d700044d280ed014a32aa031c00110ba05fc31c899313da090c000897d0d46269401d80ed10ba018c054800b0832024431340558c5e001c00089a7134a012401f803b009a03b442e801900aa32ac035875901531b54027830304860e041c8807784ba0dd42c2835080d7000407689a5134e32ac584897d0daa1a8c01d885d02fe01ac0058419086610bc24a8659072201dc0488d550eb10246000828b050e068c03f88de80ef0ef41e4838500e7090c1ba406b9956269c3ac8063809e0e441d340558002269c4d286d513421a8c01d817f015e2c2406680c50ee20c140208625082e10a410d88a119fe2a3c0da81bd1692264a020c001134a1b544d086a3007605fc1d483450346237c03f830b01d625f41a780d309020c643bb877b128a1c9c02040498c5e013400380ed0002269416682e305be0b3c170894900aa018a01fc62f009a001c0768001134a00fc02482cd05c60b7c16782e11292015667d81a3110619a41a18b6d01a201ac2d78bc70ee203340e940498c5e001c00089a50092251402680ed007601cc4d08055169d01ce31780070002269402680ed0092251401f85f10dca1d64027c495081a27bc2de8d71082e0402024c03f0d460064003804d0c5e000442e817f01da108c4d2892f106a25741cb8477001a18d44d386d513420fdc2a6804904d22c3c11889210eee1de43bd87370e2a1eec31c86050c0631cc2d085950baa130c253878d18661e044be8371071a0e8c2624049800226944d386d51342153400c83f710ba11dc351817f125e257467d804904620d543bc877b0e2a1eec3028c7307a6129c31c804e80930e5c0068019000221740bf89a501da09b41328639132627b42df8049063e08bc1b68c6b11061294039897d09020612039c0b70a9a0fdc23b838d11c6357c63280db0e6e17346838c06807f18bc0038001009a03b400c885d007e251431c899300c62d3c02cc0010e0201644418c43134201cc45085bf0cfd01ce00089a5161e1ddc0258727054e067446f40598e02349c4508c430cfe26842c886c300b1018e1668b75129100fe00089a5072e12545948ccc800f18bc02680191222210c48a8155016a17c400386e5007e242c153857100c606845778495029e05643304063854e231c16a831506821204483839101ba02a41c48a0f16d500fe667800782aa001c01f8a6280af0c84177403f8cce199463580ee800f006448a862f122201340aa8007034600fc240837e807f210c05a86af120e0a9c0a54007809a0064317891102aa245442180070c4a0a2414188c7007e219c05b80730902241c05486ff1ac100fe481803f07f9001e339862f122202d4026801902aa24540318007120600fc03b83fc800f024403182b102aa18bc4888915009a00644338057111606ac17b85bf0b86045401f8721112e10b400380cf07ea0e1466282c50592094c19b4057809a210c05b8057003218bc48880b502aa24540398495090223fc48387c701520b543ab8a050522090c1bd40918c5e244448a804d003201cc01f867e80e718bc488837f02a9018e00c89150c5e2444026815510861054483806310ce02dc0b984c91086118404888e480c7006448a8155082a241c264804d1086118420c86170c4219cc3178911016a17c448182f9081600fc561807700e61e2c21a837906da018a02bc6730c5e244405a85f1009a00640aa891510860b3402b82d705d6068c433866912061a1401f807700e60ff455c8cab086a189430b8419120e0db4561878b08c213241bc806391fe0e441fb8b730582097202bc2cd11160b6402b8d7314c5015e317804d02aa244405a888b01fe068c00c89150d5e210c0d5822f0d0e187c30e86130cca2fcc01f8065085e10b405f80c506e62c8459f824b163e015c031813d163a07640ad83ed02d5018e00c8915016a1abc03183e702a611340b5c29f0296241a02bc05700f6024c09e40ff8ce603fc20581d302d50b6644582cd02aa18bc4888915009a0064433886505b219a41ef85bf0b8605ac20b8115007e225c390842d07e6033c0038385198a028c16482c5040e0cde0b1834709ce190c19b83af14090f7e317891102aa006402689150d0200fc1bfc0ad14c50dee0de890a84f3033430e8c0d06fe10ca007c377092e0f7a003c00f000e033a138c27904e201ea116c2e9062631c2045c08b07c604ea00cc019116d051e2b9837a80a70ddc0298147045a070c0e5814f07e210540618430803318d400c436b8a0a0daa213c3771832))) (q (q (ReplayFast.packedGroup 6 0x2240c1818f8c9e0f9a0c1c591182207dc0f0840507ee15340d1862f134a236c190839282bb0e5c1af80f8824f07b45e58b0d08660d9c009836881670f641ee881d086a06e42224005872e03e436e80b30db2171c0028433086a105415481bc800b16142c4839701f219dc36c8c1107b60e140a0813f037200140c1818f06b60d840ae8127042608cc30c8625188a27fc0de8453001a079207cc3990d0e03e4558433f87360aac06280cd067e0e6c05d863906ba115c342868303460a24317898f19960d6438f44578cd20054477435d819a0324608862f07a6263c4d2885906ba0a6c4ce80150a0a0fdc3428591079a236c19081f3072625e40f082e9058e0efc02b85cb0fa617ea1aec543072e0f4c4c789a510b226741cc8bcb0a9a0f340f081c311b60c840f9835d12f207dc65283be88a30f3446d439b914e298c1cc8a670cba02b20ecc39b17962e6a05dc1d901761a0c0318dad1221111e1fd86048177005405d41d980aa01ac09689170c3a199433381d900260044080800901221e8c1fc862f1a9107663438c47103a0f7400c80c503b204f2222c415037910ee19082b5179e28b20b6c16d110908ee02a823a887310540ac842e86e7014c1b9442d8f8226ea1bdc5d9063105760ae837a85831cf4160442b817e3082213c5050512189a207c9ff07d9043e2c885150a22043c2fd440d85da09721f8c00705610fae00a842487cf0a145f443df82b21d2a1eac505074505b6317889d05560f540b6888a87ab20ec156889c82db00040b643d3800e2f42136c26d09650f361528859079a0a8448843cd800200a44d2433f8c5e1e8a194c8bf1b1e29aa193c8bd0ada22e217ac20f12d50a6e14d86bd0d5e269214dc99d0d5626820cdc573084d064620c836882fb087c180413781de0edc2078190818319b417a80c118620f9419e833f031204da096c0550d0501b607789e08073370c001c003064e0ca419083170992117c3558651007218bc0d18669025a229c179880f14ba31e412183cd01ba10f43d28b110f3e1bfc50787b30fc220040be829b0ca6304c03681d10a8615542e585f50e8209bc45684f103b6185c1928173033631046a48ac0879b194463c8a5d0c5e000c19081a3062e1aac01c812d114e0bcc33484c9086e20f43428a651a42164420b8123076e0e44456855507ee305c2e5827b84860b1c583827b07890ede24b89ae825b229c11486dd0259051e0e58146807300e406e84c908be1aac21e87a516221e7c50787e110020a6c329852518250ebe36e89588073000c18b8038810b00545fa40398c5e291441e40038d5607cc1d787e10c5a117c314862b0c5e2b144038a0f052e194c26488050e3210ec29388c10ee600e445c88b3107a000c00a88ad0766155445e4039941e00e4317862b0d5618b43288085158222e4459883d00060eac45688850aaa385c45e88a70dba0ac2042c2cd0c5e0bf417c81a3010a229a1d9c5b10d090ebe3558c5887532e845ba43a38ae629da011c85d017224541558b388043008c010829087330054341407d80fa009a1c9c5d314222e921bfc11102260cc2168c2d10cb50c3e1878c3a85630ac45fa42b9853a0ae2045c671023e022a1bdc4ad03410dce20b89ae86cf00545e5839b0021092e174841504950d1e3c082d2868b1b0c5c543418ca2000435186c30122333219bc00104d205b601488a0803f005445380b5003e16f42d58b9b14e6241405684550cae024424c8481092a197432f8843120e23fc15388c701ba0cdc2a687c7122a106c3b08b4b061205b219bc0ad0902241c24c884301ba115424a8391002a105c1d3824307122c1c4f581d10f1602ac4f3410f8b96097200fc01514be314c056401593da00541588651003e0aac52f81f480830104087408580820212198c0410ea5009e0208026863f01046414037808200da18ec04106390c660208a24862b01041db431380821d9a182c0410f250bbe02086f885b3010438742d780821c2a036c04100d90b4e020878c858301043794035808200d215cc1e707310ac600a8c7883eb229c15588be814f18740168432802b0054053857303ea22b211fcb9b0022004c004823e83eb005416080a7802a19943338c6b0c36146428e8b070b7a16c40d4801117ca1dbc5e2849505710056332866718d627b433186130c3a186c0fa85190a3a2c1c2de867b0b6206a4008843306ce2f1411f8393014e005415840cf8252033a0fac6650cce31ac4f6861d0c360b1c2b681f50a3e16f40088013001210cc00a823f0f162f14158c0cf02520ac200ac6650cce31ac4f6861d17ca10cc0778483018600543c342b18cca199c635861b05621cbc2de85190ae20faa158c6650cce31ac30d82d30be2187421982b10a3214742de81a905560b5a158c6650cce31ac30e84330c3615c416c82b10a3d0b660e182d78c5e345a169c6650cce31ac30e84330c36143c3bf851f0a3200b42b681c310fa2fc406283ba858315c42b98a688573199c158c62f199509b625784b10c4d09962ea82630c05094e13f824315c1092e18983cc80830104457423b807a1a0a087c2dd021d08c61de83d4812f125404b416985a605a20dcc18b037100f6029803c845f125c5f140078dba001a10dc673047506662748198837b13a425141ab89d21b9a0d0c4e909c9065627484e68033) (ReplayFast.packedGroup 6 0xa4000888280170fcc16240078ca217c415580b50002002c0f286350c72269c12680071885002e15681c90026002a0e4c5f1055602d436686890ca2310c0fa8029149d01e642d80b912d9004e2f882ab039202d2004c01300110046285820b0b1d002e03c885a80130044004800b0f5d072632880288117022c0f8416d839205b20dcc21f0371007e10f801e800b087c002403d807a05b214dc21f066d0306060816c851b2b2c0b641cd839a05b20f8c1f102d909c6138816c850313440b641ff83fe05b20e9c1d302d909ce139816c806700cc0b6427f972e05b2113c22702d909be690816c84b7107c0b642498fea05b2123c3ab02d909165b6816c847b087c6d041c5838a05b2068c0d102d9017602e816c8247087c091423b96f605b202fc05f02d90816102816c841b08340b6420b841605b211cc5af02d908d610f85c680c301840b6422b85fe05b210cc21f043106960d2816c844708e40b6406580ca05b210ec5c302d9084611e816c840f16e40b641dd8b7e05b20e7c2f702d9071e0e3816c838307040b64155843a100a088c30900fa0cba058c1550325027e08880b1013e1e9421f41c9802a292a0d9c50b03ba08440d9419f8906067a0d4c20702d9067e20a874b13c2225c1b2414d848a091c14b4043829a010a01fc573007d065611a816c82c708c441e415f85ba088c2d0837f056d003e3108b41001d053e52c84f0828f2adc1538858828708ac0b64081826a210a031c06315b901de135844680c7018c1558843026a1c0442e8077109a024433f8ccd010210ac20485151602362a040c08110a501de2118076826b2adc00040ad93ea05b204ec415083206441c8838707a9020631c879880f318d43cc407784762132034c2930ae219440348001061600ec156884d10ba092403c86c51556215c24a80910682211c040839102da01dc246854d0ee617dc1c440818b7e30ba03bc6510002217403c88570d8a05b4134815e80d3210c48284990159019e1348b0f021a20e2026c6130c32185416a819712f1000e13f80690a86079445f88c30c52230452e8c7900ce22f42aa854b115a090c129804900ee051c0268bc501020dcc00188a280cf079445f8a5d002a16c403380db0cfd019e0f288bf14ba16c400a8c7911861ab42a1834900ce22b42a782430696073c5c181c30f1206441ca88a300060c5c45a82e904de065c14588a51b42015c57e40678b6200542a1837702862bec66e85210a0a07240e5878900ce2e7458683b3041235246628195060201d40b182190139019e1bb85b104a6005420083b3041210cc09a814f0786019a034c1e5117e18a446080690a96151c45e8bef033d01a60f288bf0c52230463c854303ca22fc3158a5d00d2090c2f88555115a051c1298377064a01240268bc5161a06a420b8789014a096a13fc1e5117e194c35186b50d7e230445e827785622972034c663117a2fbc363806884df079463c817f02f220f46c6886084b70bb43318424803b0e9400e839e84ab0294146424d932600044854241833a02dc3a8423b8c760792099c1c902d901de1bb88b502660ba403b423386420aca118c1e5117e119c239847b116a22cc456820914b908be32782e911460c5c637421783ca2b3a03bc24300ed07de2e581f68427037420d41f9871a046412084c5088507de1218303081907d63cc8651055600a4453415f8d862a346bd8591059a057c1a241e58ca20aac453800103ca230a0f6c68102d907a66c4842d0ee5079632880290f31076619e82c28373095410b825104dd062e17d816c83070d8c1a3837082bb19fc3328667047e1c02097c15913c9049e27984a709e103d63608c3c81130e345be406986720bb412d860b04ee093201ec015170100be0178604803f007c01e82fd1b5900f600f8005137e007c034803d0d060e6434386650b8e18bc5cf403d803e0574044823b025e00f411d837303b1022604488a70c5e007a044c069003e05740448a5d06ee049c066820903f226cc5e586dd1822359407a8081802a0a7413f824306ea325c0408424812f070c1ea408982ba007c14980890412025a044ca5d003d01a600f815d1b5a07a4140823b136601a436e808901eb1a8c31788b5117a1c6c2a585d3111e194a04bc62f116a1c6c01c88a28113012452e40698732297200fc15d000a07d400f891100d2025c42c4069803e244417e8005128205746c680c90372062c0f4822f054601a4044813b01ea2af204bc2fd07a630444d2894104760a6c04b81a30c72263c10489790ac6114204bc6690686250431c898f06ee332c04b8b00803f07d4155801e800b00140aec15d1c3222ca0aec90505fa19cc67888b30c720e644b240bb914600e445a4005800a0bf44538a67011b229c00fc639003e242a002c0bb07360014155808d1b1a304446188bf023b22d401c8107854a228a046c39b000a023460880bb053603e408380150d0a164445f88c314ca22f41fb85550ca61f843f389d10e2a31fc2fd82430b960ae416388a3189e00e445a83bf032e07441f98d75114903e623b847510b102ce21984450869023636e8b9e800b0e6c05d8397067e03e400286850c3a005421983db06be0502002c2a9072e03e436c80b3000a07b46bb8bcb024e31ac08e83f90e4208c420b85170a2a19dc36e86a3037a05740a08069011a)) (q (ReplayFast.packedGroup 6 0x8a0bbc6cb0045057e368802282970bb401141478cd6008a0a1c647004504e63368022823711fc4fb41178b2a057a06bc6a918dd027e06b809e822b11e416840e782e21072071c08b13f1034600a81388183005453240bf80562d9a053c08b1791025633889d6812700c40534091802a050a047c00707e1022e356800080ff0764482407981b60552034c00f037d00ee156803a80cf274c246403b80ba343401d863b022900ee02e87430046198c01d82ad005100ee02e8743004600ec03c84230d8a001c015834902aa09a4361807f082e30bc0c58d710b2212642408847028e20fc1c883f700d2210448180670ef21c540d7834480ff01743a180230d8a30842048d8b0932040203cc6c50cc6018c0f88091031604e2037c14b004500a63178029026a008c31788590d8a19fc0ee8a4e80bb18bc014403388ba2cca014c0010052008a015c02b02ee008a015c02b00660b8400982e3059e0b7c16682e70d0a08e410e80091af601740d180d103a6031406683c480bb076405c81db10b100ae01982e100260b3c16f82cd005601bc02f81a300ba083411c82710445017617080130056062416f805f00660b3c0d18b550cd20d2402e82df059e0b8400980330056068c060818901a20b346bd862f04b500ae167802b034500f605f8022805700cc16f82cd005608e4205402b85c2004c01580330cd20b7c1668349007a047c08b807b032a01760118245047d00f61708013005600cc33482df01a20b3456682c907c60f940d48023007a01ec07180e703fe0f1a019c2e100260b8c16f82cd06920b6c06880331b3600ac02e822701a2046c08b87bd00f601840d480c880bb03446cd823a80670b7c170801306920b6c06882e3059a01e40fb808b0f7a01840ff813f02a201fc04780950126032406881f701161ef413c80611a72083415f82bd17f607bc02e803280ff034403c81f701161ef4030813f03fe054403f807a81170a2c04541f7819a03143de41ef84e60a0413e4153834e108c17a815283cf0c2c14b41db8c5a076608a8c78838f0b040ed41af8c0215340fb4115822a008c3288029055a21320cac1a903b104565578000817b04540114005816e02f400280128307105c077842e82f71c7c00941418282004a0a9c1a71a2e0294203414d85062c0a09cc67f0b7a16ac0634127830a103c2594113830a3312081c0f70c5e058a07fc47902fe0d3c3bb862f1406000a027c2b3056a080c089804e8163061405840f382a6040c21c80f281b703fc00380db05622a9a084c63900b103fe06d80ed800e09da075c61f0cfd031e077810080b3079445f402b85160a2401587890c4a01643d1863b06ca1f5c6cc849908610166145828903d600ae02c80c714821fbc0158141057604e2064c271038e0652043c3f702f501fe0e3827e80b30ab402c8c7880e7000448840598c4a0a2408483fc809f0c543a2404b81fe004a021c0c90025008e4618b4f0086150c5a389a50ce6012c59a8ccd049a03ac011896e80972d1c4d2803b0086150c00389a1009e0e5c2a8854d1326090c15682ab002a24540768059090219741c8804a80b32d1c4d280430a86230c00389a1009e0aac48a854d0aa2264c12382ad10ba0a6c0bf82df048603b458386c3072e016454780af159210bc1c883a7032101664618b47134a010c00389a1009e15444c9803b0a860ab4155891501da153412382df10ba0a6c0bf84770d860d541fb877b0f7613c426187770e4e090c1cb81b5051e0f5c30480fb06ea31ac0698391082e1132027c237122a230c3ac8b47134a25141568b47134a013c0764043968e269400389a103ce230c49788350c7618d431c896f134e264c151807f010e01643518ba10db233f4039867d03de21740278043128901ce03f8b47134a001c4d088c30c6a269c02c86d919fa2e843518087054618e44c9863b12de079c497883513de251402182ad10b9010e1fb8477161e05fc49087730eee1de43bd89d10e6e1c543dd83450c0613c409385a10b2a05340218183035e0c6202cc8c30c6a269c31c8993002a19fc4618635134e18ec4b786391326021c5a389a50076001c2de85ab178e105c6b8894503161264240885d072201642b880728317198428a8b00810f230c31a89a70c72264c00a863b12de2d1c4d2803b01222cd4330867f0b7a16ac28a8b01178d01fe4618635134e18e44c98015168e26940ee807f166a19fa03fc8c30c6a269c153818b122a079c0e788f9061618e44c9863b12de00f400982a3168e269400389a100761b0c0bc83b90eee1dec39387bb057202dc03f897d0902105404383b512890ae64618635134e073c47c818b0c72264c31d8b47134a01a40f342a7918618e44c98635015a269a151c8c30c72264c31a89a70c762d1c4d282cd003e00f41d482e1002501665a389a511860aac1cc8915059a0162019c0cd006509365a389a50076024459a86610ae22a0a11bcb470556269200fc2df003d06fe1bb81bf0186106461f401f85d6007c00941e791be0a9c55a409d875a0b1c0f38243053a0e54583809c803308dc00c40ad802a02b210fc45d0ca901ae0358012821f0db43f387150fd21c5c5d3810e8417015433f41fd832230fa0fac7e10f822d420f8c0bf0cfd072620a81fc8027004c560887e816b15b41d740138ca20ab4155883910ce) (ReplayFast.packedGroup 6 0x17a09fc56d00bd04e62d8805e82370ddc02f41098ae6017a07fc14700de105c13640eb833a0684391407980f2230203ac00100e9031606280ea81ef041c45a831700a103ce0be84488017047c005406b9aea0c8c0e3401380aa083403580ff0d06245c2a08c4707ba004a078c143028e06540fb40eb819a1e8a03ec0c301961e2203dc30900fa01ea073c15f02ee268a06fc5830f860462013c31d004d03266d68074818f034c65e40339282031c019814312f1031e361800d12820fdc599803309de115440d8b9112f1008e1fb8c73004617ea00cc0291079004e0a080190025017e02f80bd8c56042205cc147082e1c846628125096502c606980dd023625e2049c159017a046c079819280cb2c2401e867f043a08e404980c700de01943e540a181be0754198406581de01b403240938272073c341408b80c6216a03ac08d1221017e52e805e80cb064c0c3812480bf017c48588b900ba214c156898e80c305ac058405f94b60aac4c7405180b2014402f8dc280a301640b1846300a222b202fc05900be036c0aa86a90ba61a344008a0310061c442a580a100062abc00a88a70a56082c1c68bc506e622b202fc05908be1aac56288011406000c07388a680a3016452e81e5007e31e201ac2d70b4216541894017832a06f2004c05d00b205840d780090c3e19fc0ee8a5c8013017407581a500b20d2403284210d7e229411880030fd627140048b310126228c1438789002e0c344078af702ea05a417787b102c2029c01e81710fd21eec37f80b900fe189407b889700a20e5c1bc803519161fba028c1e5115a06f41fb8437029d0026075805d069206bc0d28161017201fc30f80f7045602b4146868500ea08e401e800900be1e240668061011604fc0a8819900a2032202fc6250c3e0294055813f096604ec02f81bf033103ae02e828501e101960d7805d034a22940b0823100061fac4e28349017201fc07b80db040e03ac0c480a700c903ae0b081af040e03aa0d7c05d034a22940b0823100061fac4e28059069202e403f823d035e108406d817f0d820d3c0498311114606241438285173e07ac09480cd1ad629b20d7c1a5047a017445281610462000c3f589c500b20d2405c807f0c4a187c30c85f10d7e1f641348b0f11460d340d68287050a0c2418881eb007a03340f8867f1ad6161440e8234835b017411880030fd6271417289fa834b017414180f082c3017410b413585160a243c440f183ca03c2051c90700ba22d2049c05d06162292045c0cd028101d652e80008063038409a806500e22fdc18888a50cd200c2038c2cd081608f2032c0010ca20d2411581610d0a22945f5831100ca08ac3428349000219440b0808b026a05fc1a9825f034a088c108807100ea081404981990776004c051814082c3073c1248161035906963428665034906b6334828d03da298411c823e83530b9470b834d01b609a40aa4161840e06aa0a6c0db1b8504be05e8143025d0526602846f108d01ee0d781a900f500260048b9a828b030c58641238cce19fa076c47f02c1001e00380590dba03b2003c6dd010a001c0d640ff841a1a1a073c0590d56028407388bd0a96194a073c6dd0109028652e8058805f0004456802f14b900c61138684805f028412183bd0cd200041cb802f117a036c1a5833b073a00c420b83f301ce065c05d402f8142090c25286691152203c0008c7503b2105c07388a301fe000c3f38715005d03fe121845502c6118c66088b507e6065a017c31700021554134808b0fc21fac50489c516260d4c166814516c600ba073c29d0299028625286691152203c000808b014222b4006854f01ce174c13480ff0c0617f41fd83d10b2a2d8c18f82cd01c503fe63a81d90002022c3e987d51412280c001847508c62f4c45a84c3045e04ba073c001014222b42a7850f0cd222a4407808b117a036c0ed847500060ecc3f087eb0fd2089c50489c50f76385c18b88a3064e0a9441e81490246072c07340a18a1e0f2433480010116077c45e8bef146a036c0ed8417076e0ddc5708209076620f458686150c46141445a82cd11ce00e407f83c507ea228c18480a105960a7c128821883bf000432883490be231d42a581d9082e0edc1b9883d03562ba4113891681cf143c20b8381112e1484586845517de033406580e71079048e000854f094a022c1e283f502461f2c16682270986077c0aa80db167611d45b78179079e0984133837b0d15077e0458bd2839309bc6e18000831f08c4314826901ce23042fe82270cd22d8a0a4c0010172076404b88ad0462000c0e181df183e1414287851d0a3631ac0a48417031e22d41c681f517de370a08dc41502b2050c05e811b07d903860218200811b023407041a19622037426484610879058620a81c9049608b40b087210341008e2e584c3004505f62278161034104f62e581ee825304a40be412582520492009c13d002504fe09f8012827704ec009422b8456004a02fc05f002501860308012819b0334009422785f2004a106c2fd00250316062801280cb0194009411f823e004a0d5c6890355068634481a084071a2412c41ff8d1217aa011c697004507de34d802283e31a6401141ef8d3a008a054c0a90045074e1838022837f137c01141af866a008a0d4c3330045065626e802283171a4c01141898d8e)))) (q (q (ReplayFast.packedGroup 6 0x214104891103a21b0c185806703cd0136024808500e501260238048802f005400b40498216000410e8049029602ac077804b807a0344026806f00d6061c05c804a815b032c12340ab810a012408580410036108406c83910296027400a8001043a088c0e5820904ba07840e98191047602ac0f68219033203544ad40ab8092052c085821d0446072c06c8041072208240f0819104760974042801b084200041e28141028a02ac3e5818b015a36b431786bd115a093400140d98002042c070821d0092052c04980410036120c20a81ef002a065c042809d0842035409480d881cb074c2c7821d0446085c0dc40d98e96076c0f640d588460a2409a828b0ede0f1c3c5801f0aaa09a459d4093882a120c0ca806b01c2278406c87ca809302140858093009203941c8800101de07d406d806d043a088c05280d503c6085c1ff8168814b088c00080ef07921c841e2823103c206fc05240e58002042c03680ef013a005410e82e9082a065c070819f051204a434280d5030a12cc06cc44d01d2049206ac199038e08fa049c22f0216024c000848303d61054042809d002a088c06a808f0356084406c823f038e19fa06cca610252038206ac6ab114e228c45288ad036211d43f08002819b013406840ad8216005433f40a583fe093c08240938002087424182e9082a01ac0f78092813b05b40854095845602b2049c001043a120c17480e501e50216154800080d7105c04a824b03de0f12026c06f0325011e1528000808301a4000c00100730aac04640178332071c12b40018002005c085402d802a08343424017802a0272005c171019a02ca000c21b0002249c4958017001600f40248093072218bc01640178002249c10d80391255000610d821d0002052c02389a3002a013412980e700ae088c0e58063185e005c11d813100de0fcc0204057802a083434140178002052c023821b1346015c026825301ce087411181cb00c608ec617813114c2083400b80cf0e4206f41ab80f0802f02ac05287cb002e1c82031c21d0446072c20b81910262085a02bc11b0472081c0988417161a054c11d404d80b2011e000814b043a370c00a800b00c600f402486830cfe024c0cc81c7072200b402e8dad045208344ad806f01fe01060fb87cb02b60962016c015007a19fc0a5821d0446072c10481d903c201bc07f83c501561f2a005c62f029600b402086bd02da08b445683f70aaa194c3f3814b043a088c0e5800b037e073c0c8878904d208ec38d80a5185e043c58681d8805b081c11c811b03b2105c586823b005a069c09a82548083055400dc1890109004e0bb80bc8017088c10e81c28003042c00a816d03ca236c417800100e621640058049041604b4009894102620bcc02c8005024e068c4bc832101ba11945a5827501fa1d6c0b780450e6a0102005c1e5021601cc003899d0d5e216400088db02da0054211821d00b2007c0768941000a088c00581b506520a443a781a112f201340cb80571a69002e000800508ee01cc003899d07ee108c00f86af105e005410e82230302078c0e5836d0262006c4bc81a101ba07cc2b1872307960c240d182270015006e20b821d05d2065c1f981a30642015c1c1874f0f060e2c14883a1003606dc023806b046610ec0fd8807141e0352035c7690e6a1d743ff80d900d503b60b6842300b2007c42c88db023608e410380ed026206d44bc8b0d034202bc3a7829083cb042c01cc0390092096c0318d650092036c0f28154809308e411b8053009204060e3810084b7018c00a821d032e0f7c093800903da071c1058dac83cb1aa408189bf0aaa194c3f089d11b82270420883170c5e005445288a705e604b2093c41702b2049a01cc22d0216079412d8ab71aca1aac01c862f037e087411181cb002a22b43c488b505d2065c1458009114a229c02b80070fc20bc40aa425b81da08be6b280391b8107960858181044608740b0822f02aa081c116862f0d56228c45680390aaa0fdc45a865305d2043a09fc13f02a90236046803b8076079212cc0ab0249094e42c805d122108b622a89b304a210541168b6084a3040c07c8846849b0fdc2aa810e8387078c08781c2849719c411e405f86d6017a0e4c1c900bd0346068805e848f35ac02f403b8076017a087c10f00bd027604e805e80d301a402f40b5816a017a099c13300bd003e007805e83bb077402f416d848e017a05ec16d00bd007605e801c839b073402f424984de017a048c09100bd02b6056805e848b0e6402f408f811e017a121c3e700bd08f6213805e812f025c02f423b87d6017a11cc25300bd005600a805e846f0dcc02f42358746017a118c27b00bd066e0cd805e826f04dc02f403f807e017a024c04900bd08be1a5805e84470b1c02f41e383c6017a10ec24300bd08661a8805e842f0cac02f42118762017a104c38900bd081e192805e8303060402f415782ae017a102cd5500bd07d6660805e8183030402f40838106017a0e2c1c500bd07be57c805e83db31ac02f41eb8412017a0efc3e900bd076e5e5805e810b021402f41d9978a017a0e7c32d00bd072e583805e838f16ac02f41c38a3a017a0dfc1c300bd06be0e5805e834b15ac02f41998b7a017a0bec37d00bd05c61c0805e82d3146402f41618a36017a0afc52100bd0546282805e828f140c02f414188d6) (q (ReplayFast.packedGroup 6 0x9a42a586c100ba002423c817f00061fac4e28115161e0d4c45282cd061205ec060400b800a001c0058045002600f402581dd02b9002e01b8025008a004c00a81dd005200640248051001604cc02040518002009401786c102c605e400187e90f7626dc2a587eb138a1f843e08b11101e22a400383f704922bdc4528175069e0d54187830d05b21eb40fc814e8083046c0204049805e001c023c01b08410116012803b04350106084815e806f00bc018c0951b85004e009885a805f0014012803b04a60162012c0050191001e002800701020094017800500ea1084354804104d206b2017c00702aa00140008081008201d402e816300061f845048bd7114a09246e14025800a000403a800702aa152c35485d3004a0204020805d02c6194c3f087e714121c545eb818f1149009600280951b8601d2003c005000e01fc002862d00e9001e002808100ea001c00980db08f2010402e80030fd21eec3f589c50fc228240bf86ab027200942f8813f008a00bc05184c909e20fbc038835504be1a2c2e58082805f0014040807508f2017400187eb138a011437f800902fe1aac00a82930ca210dc0f5864f082a00c412180a7035a06a4452826104ce0c6c017820502be06bc0598789015e026c01b80fa808b017404a81c9014e2292020c0051b5a01d2012c00500ea19441574023800a36b2009c00511820174489400b800a22b402e88fe800f00143148074800b0aac154800b079a002c54480010016016442c8041016e236c0298941000e15340118927105e0014006812f016225e41c684651932075c0ea801311c6059c0b782ef05ae1ec410d89a3002a015c10581a30262027c06f84a50dd60c1426981bb008a016c1b7844116220092009c0131c0101060058005008e354a011c2a900160f34000800b10b2014c4a0800511b6086c4d1801501b60154122899d05e6174c2a681a3064231e41058131024e25e41c68b4b0ebe14aa005c62f000a002c011821b02d602a44608c79005b03bc0664023854218bc00088a3000a086c460801500a622b4020854b0116002c01180a9001a31e4097820b116a07641c680dd00de10fc3d287a1141e1c445a5852b004f0c2409e402380020034415812f004d002e002800b0046086c152862f000223044518049114a0c840284023801600140118041043618bc00086a90a96174c0298437105622a440788ad118200b41c6801500921f4c45280df04162ec42c885fd0bf601dc13184b880830554002814c805b00040298437105622b441e879d01ba0a84451400b8c5e002a013c10302922132005c005116a002c0138dc300aa01840688a7c804f22d40028dc318f200540ac820b082a225c21781d90226033a011c0050082370a005c0471b8500161548001000e014c011894107ee153402c8927105e002c006834910b203e4016801502ee004c04b800505d605cc22880570346018c4bc814318f2105403387610ed61f6c3aa8291037606dc03d811703e2172c2ff826b0442009c09082b680cf050c00a87290796034c2298195026219fa031c0990001015e0bb8228805b354c011c2a10c5e002c6e18177000e014c45680570552000423a88a3002a152c35e883d162e05cc3f487e70f76084c38a867f116a16440a18022800f0554003810a801736fc150800a803f05440e0816080170aa4000810b00a6002c0318067105e249c42c894111b611dc05b8173005a174c35783f70a9a024400f806b11da180c13285a10b2a09ac1128ba3119a0a42035c0010fa61f743e08a090dfe14b434682950795019e085862f00c7000400a805300b2228c45681630d56153c32987e10fce282438a802d00d631fc45282f316c500b6003815480170004085801500a60d2410680930d5e018c493885900b225044b588db0a9a0fdc04a802d0016007c0028591026223b43e987dd13a228243ab806b0522068c0dd83f3023e0232031c0010d5e042c106805304a2152c32987e70e2a18bc0008015115a2d8c63f401d871a0072029c2ab00a5003e08d8497160204c400781cd038a0212029cc79000200fc0318c7900e601540258015046e014c080820a80c731e40398063012e004c0bb801500ce216402c81eb12f2114423080b705d605cc06e819d048209d439181b506122c4421e8235098618540fb4067956e0a84000809d08f201cc031809700ce055435e854b0ca61fac37f862f11463584057804c813b07ac6e0409782ee015a049c0b502a9018e0318c78811b04441624067823601cc0d2806680c7046c039810900ce05540f58063000226cc2a586af0ba6194c3f08a090c5e304c45a406392f2216402c845101d6018a033c0150dba04e420981690246019a042c20f03f901ce155810a80d733bc00040678c2a186c311814704ad013604b811b0099018e04b80c50236066c2198419065101360cd8433035e0642000c001011a0aac000404b802a066433f404980aa08a2023c05500ad010602a80bc800331e400082ad008e042c000821d009a03bc020814b00950106000810b009a03bc0fa804900820164047806d00e60154068806107220292026c04d00ce012408581310296027400a821d0446018c0f1821904760ca40f6828b01c9019e024804d0296042c20b823b000202b41f981a300820874049839100b2023c4ce88db013a) (ReplayFast.packedGroup 4 0x47c098400f800a001c00080090072000c10d89a3001e25041fb854d122202540bc86c300b200ac4938075084611440f4824903460c2c1e080bf0ee61de43bd81d50eca1c543dd82b3006612f402785cd0afe17ea004c0050072086c00189a300ea006c4ce40038002001c00480130a96008c001826905ca2cec31780691159000e31780070002370c004802300261af400c803f115a11d400187eb049227141e088a4802718bc00380010842370c004801300461b0400c803f115a153c23a86530fd6271470b83170035004e31780071b86108401c821b03be0a9409f801f00fa080405d801a8013000400380430046004c2a580311b860054070804d00120b340158b63115a11d40434009801218bc00cc107000d002631788ad001211d4001400980021f9c38a87eb138a1f84588854b0d8207a4454880f115a22d400484750111004e2108dc3000e0384047811d0035002e00083f70039002600082690a961b0407a844b006a0f82003c025007631e4012803b04360004004800b005e0094003808b0026017400a803d048a058c00180790cfe0b343f587e70a9609a435f859103b2271438a834d0bfa01bc0134009801600bc01286c1008a004c0048ab7005e009400381ad04d2011a004c04500260094017800b000e006c2108ab70002))) (q (q (ReplayFast.packedGroup 3 0x6cc1528203171e004410a8269118a038a001c0070002001401c80031222004c0bc8009001e09a4361821b134600544938075084600fc4a0810d0a9a0fdc3bb87790ef61cdc38a87bb0c060d1401985cd0b22168425b868505a604a43c0801b08ba002a00dc005000e01d401c842312f2206c0cf81430479004e01c800308a200140038001001200e4001821b008601344a0854d134603844bc838d08ba244400782690d8601640158927105e004c3b987750eee1de458887c10e9a1cdc38a8b7d0232087c1a2852f087e00842d080a0802700140038043007224441348015005612341aa830b02ca068c11386850276) (ReplayFast.packedGroup 2 0xc5c06b87730352092457b800a801b001c00180db007a0344016806f031a04da005c001000e00fc00681bf054a000c06d824900ca231445280f7071e201c507812b0532186406340099b8600040038003030603bc21a81ed03b60b3406d842101a200f42e9842f0c2e311400b806d03ea0fe400a8023037e)) (q (ReplayFast.packedGroup 1 0xe40008d52801300f4068804b082e0032000c62f000e000401180031b86036c21086bf0012030c065805f008603bc00c8789037e055c0be8429001a) (ReplayFast.packedGroup 0 0x3918f2002c0028007000201d400180088017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484980 : (runProg 6 (evenMask 217) (s2484980,get4 s2484980 0) p2484980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  intro h58 h84 h90 h92 h110
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484980 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z2049,Z2883⟩,⟨⟨(R u7 Z339 7),Z3978,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1228,Z2252,(R Z3206 u122 122)⟩,⟨⟨(R Z572 u28 28),Z4068,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1547 u90 90),(R u121 Z2516 121),Z3341⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1758,(R u37 Z2716 37),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1077,Z2112,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),Z4016,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u84 Z1425 84) 92),Z2271,Z3263⟩,⟨⟨Z637,Z4090,Z637,Z637⟩,Z1566,(R Z2593 u122 122),Z3428⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4164,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1840,Z2769,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),(R Z2195 u59 59),(R u121 Z3028 121)⟩,⟨⟨Z467,(R Z4032 u90 90),Z467,Z467⟩,Z1494,Z2354,Z3283⟩,⟨⟨(R Z704 u110 110),Z4111,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1597,Z2645,Z3505⟩,⟨(R u84 Z891 84),(R u101 Z1895 101),Z2798,Z3784⟩⟩,⟨⟨⟨Z290,(R Z3962 u90 90),Z290,Z290⟩,Z1184,Z2230,(R Z3099 u122 122)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,Z1512,Z2427,Z3307⟩,⟨⟨(R u71 Z749 71),Z4132,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1652,Z2679,Z3578⟩,⟨(R u84 Z947 84),(R u37 (R u7 Z1962 7) 37),Z2834,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,Z2056,Z2906⟩,⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1279 121),Z2256,Z3211⟩,⟨⟨(R u92 Z591 92),Z4072,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1553,(R u121 Z2529 121),Z3382⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,Z1763,(R u101 Z2736 101),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1101,Z2152,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z424 65),(R Z4020 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R u84 Z1437 84) 92),(R u37 Z2291 37),Z3269⟩,⟨⟨Z652,Z4098,Z652,Z652⟩,Z1572,Z2613,Z3437⟩,⟨(R u65 Z847 65),Z1845,Z2783,Z3752⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3949,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1151,Z2217,(R u121 Z3038 121)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,Z1498,Z2388,Z3293⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1606,Z2650,Z3528⟩,⟨(R u84 Z903 84),(R u101 Z1901 101),Z2803,Z3792⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3966,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,Z2234,(R u121 Z3138 121)⟩,⟨⟨Z526,Z4056,Z526,Z526⟩,Z1516,Z2435,Z3317⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,(R u101 (R u65 Z1703 65) 101),Z2684,Z3593⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),Z2855,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3904 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1062,Z2061,Z2911⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1309 u25 25) u28 28),Z2261,(R Z3236 u59 59)⟩,⟨⟨Z605,Z4076,Z605,Z605⟩,Z1557,Z2573,Z3388⟩,⟨⟨Z800,Z4156,Z800,Z800⟩,Z1813,Z2753,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1119,(R Z2167 u122 122),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z441,(R Z4024 u90 90),Z441,Z441⟩,Z1447,(R u101 Z2322 101),Z3273⟩,⟨⟨Z679,Z4102,Z679,Z679⟩,Z1586,(R Z2619 u59 59),Z3449⟩,⟨(R u65 Z856 65),Z1868,Z2790,Z3757⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3953,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1167 71),Z2221,Z3052⟩,⟨⟨(R Z490 u90 90),Z4042,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1502,Z2401,Z3297⟩,⟨⟨(R u71 Z733 71),Z4121,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1630,Z2659,Z3564⟩,⟨Z917,(R u37 Z1908 37),Z2810,Z3825⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3970,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1209 84),Z2238,(R u121 Z3150 121)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1529,Z2460,Z3324⟩,⟨⟨Z770,Z4140,Z770,Z770⟩,Z1737,(R u84 Z2688 84),Z3613⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2022,Z2859,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3910,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨⟨Z386,Z4012,Z386,Z386⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2265,Z3259⟩,⟨⟨Z629,Z4085,Z629,Z629⟩,Z1562,(R Z2588 u122 122),Z3410⟩,⟨⟨Z809,Z4160,Z809,Z809⟩,Z1825,Z2764,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3939,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,Z2188,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z453,(R Z4028 u90 90),Z453,Z453⟩,Z1476,Z2340,Z3279⟩,⟨⟨(R Z700 u110 110),Z4107,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1591,Z2641,Z3488⟩,⟨Z873,(R u101 Z1889 101),Z2794,Z3761⟩⟩,⟨⟨⟨Z261,Z3957,Z261,Z261⟩,(R u71 Z1174 71),Z2225,Z3095⟩,⟨⟨Z499,Z4046,Z499,Z499⟩,Z1506,Z2411,Z3303⟩,⟨⟨(R u71 Z742 71),Z4127,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1639 92),Z2675,Z3572⟩,⟨(R Z938 u20 20),(R u101 Z1937 101),Z2817,Z3830⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3974,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1220 84),Z2242,Z3188⟩,⟨⟨Z551,Z4064,Z551,Z551⟩,Z1536,(R Z2483 u110 110),Z3328⟩,⟨⟨Z774,Z4144,Z774,Z774⟩,Z1753,(R u84 Z2692 84),Z3617⟩,⟨Z1023,Z2029,Z2872,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),Z2051,Z2884⟩,⟨⟨(R u7 Z341 7),Z3979,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1274 121),Z2253,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z573,Z4069,Z573,Z573⟩,(R Z1548 u90 90),(R u121 Z2519 121),Z3351⟩,⟨⟨Z787,Z4149,Z787,Z787⟩,Z1760,(R (R Z2722 u49 49) u61 61),Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1083,Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),(R Z4017 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1426 92),Z2274,Z3264⟩,⟨⟨Z644,Z4092,Z644,Z644⟩,Z1568,Z2594,Z3432⟩,⟨⟨(R u65 Z840 65),Z4165,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1842,Z2778,Z3722⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u7 Z1145 7),Z2198,(R u121 Z3029 121)⟩,⟨⟨Z470,(R Z4033 u90 90),Z470,Z470⟩,Z1495,Z2382,Z3284⟩,⟨⟨(R u7 Z707 7),Z4112,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1598,Z2647,Z3506⟩,⟨(R u84 Z894 84),(R u101 Z1896 101),Z2799,Z3787⟩⟩,⟨⟨⟨Z291,Z3963,Z291,Z291⟩,Z1186,Z2231,(R u121 Z3132 121)⟩,⟨⟨Z515,Z4052,Z515,Z515⟩,Z1513,Z2430,Z3308⟩,⟨⟨(R u71 Z751 71),Z4133,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2681,Z3579⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),Z2837,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1056,Z2058,Z2907⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1280 121),Z2257,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z594,Z4073,Z594,Z594⟩,Z1554,(R u121 Z2532 121),Z3384⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,Z1765,(R u101 Z2742 101),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1106,Z2158,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z430 65),(R Z4021 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 (R u84 Z1438 84) 92),(R u101 Z2316 101),Z3270⟩,⟨⟨Z653,Z4099,Z653,Z653⟩,Z1580,(R (R Z2615 u49 49) u59 59),Z3439⟩,⟨(R u65 Z849 65),Z1855,Z2784,Z3753⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3950,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1158 71),Z2218,(R u121 Z3039 121)⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,Z1499,Z2389,Z3294⟩,⟨⟨(R u7 Z723 7),Z4116,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1627 u28 28),Z2652,Z3540⟩,⟨(R u84 Z906 84),(R u101 (R Z1904 u69 69) 101),Z2806,Z3805⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3967,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1198,Z2235,(R u121 Z3143 121)⟩,⟨⟨Z535,Z4057,Z535,Z535⟩,Z1517,Z2437,Z3319⟩,⟨⟨Z764,Z4137,Z764,Z764⟩,(R u101 (R u65 Z1704 65) 101),Z2685,Z3595⟩,⟨(R u92 (R u84 Z998 84) 92),(R u101 (R u71 Z1999 71) 101),Z2856,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1064,Z2062,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z368 71),Z4009,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,Z2262,Z3245⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,Z1558,Z2574,Z3390⟩,⟨⟨Z802,Z4157,Z802,Z802⟩,Z1814,Z2755,Z3670⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,Z1121,(R (R Z2168 u110 110) u122 122),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z443,(R Z4025 u90 90),Z443,Z443⟩,(R (R Z1469 u25 25) u61 61),(R Z2325 u110 110),Z3274⟩,⟨⟨Z690,Z4104,Z690,Z690⟩,Z1588,(R (R Z2620 u49 49) u59 59),Z3452⟩,⟨Z859,Z1869,Z2791,Z3758⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3954,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1169 71),Z2222,(R (R Z3077 u28 28) u59 59)⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,Z1503,Z2406,Z3300⟩,⟨⟨(R u71 Z736 71),Z4123,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1631 u28 28),Z2661,Z3566⟩,⟨Z928,(R u37 Z1913 37),Z2811,Z3826⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3971,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,Z2239,Z3158⟩,⟨⟨Z544,Z4061,Z544,Z544⟩,Z1530,Z2461,Z3325⟩,⟨⟨Z771,Z4141,Z771,Z771⟩,Z1749,(R u84 Z2689 84),Z3614⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2023,Z2863,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1073 u69 69),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z387,Z4013,Z387,Z387⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2266,Z3260⟩,⟨⟨Z631,Z4086,Z631,Z631⟩,Z1563,(R Z2589 u122 122),Z3424⟩,⟨⟨Z811,Z4161,Z811,Z811⟩,Z1831,Z2766,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1127,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z454,(R Z4029 u90 90),Z454,Z454⟩,Z1479,Z2342,Z3280⟩,⟨⟨(R Z701 u110 110),Z4108,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1592,Z2642,Z3500⟩,⟨Z881,(R u101 Z1890 101),Z2795,Z3762⟩⟩,⟨⟨⟨Z264,Z3958,Z264,Z264⟩,(R u71 Z1175 71),Z2227,(R u92 Z3096 92)⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,Z1507,Z2414,Z3304⟩,⟨⟨(R u71 Z745 71),Z4129,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1642,Z2676,Z3574⟩,⟨(R Z940 u20 20),(R u101 Z1938 101),Z2829,Z3831⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3975,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),Z2243,Z3193⟩,⟨⟨(R Z569 u28 28),Z4065,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1541,(R Z2484 u110 110),Z3329⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,Z1754,(R u84 Z2693 84),Z3618⟩,⟨Z1025,Z2030,Z2880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1050,Z2053,Z2885⟩,⟨⟨(R u7 Z342 7),(R Z3999 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1276 121),Z2254,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u92 Z586 92),Z4070,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1549 u90 90),(R u121 Z2523 121),Z3352⟩,⟨⟨Z788,Z4150,Z788,Z788⟩,Z1761,(R u101 Z2729 101),Z3654⟩⟩,⟨⟨⟨Z61,Z3923,Z61,Z61⟩,Z1089,(R Z2139 u41 41),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),(R Z4018 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2276,Z3266⟩,⟨⟨(R Z646 u69 69),Z4096,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1569,Z2601,Z3433⟩,⟨⟨(R u65 Z843 65),Z4166,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1843,Z2780,Z3724⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,(R u7 Z1148 7),Z2201,(R u121 Z3036 121)⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,Z1496,Z2383,Z3291⟩,⟨⟨(R u7 Z713 7),Z4113,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1600,Z2648,Z3524⟩,⟨Z897,(R u101 Z1898 101),Z2800,Z3789⟩⟩,⟨⟨⟨Z293,Z3964,Z293,Z293⟩,Z1191,Z2232,(R u121 Z3136 121)⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,Z1514,Z2432,Z3314⟩,⟨⟨Z758,Z4134,Z758,Z758⟩,(R u101 (R u65 Z1692 65) 101),(R u84 Z2682 84),Z3589⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),Z2841,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2059,Z2908⟩,⟨⟨(R u71 Z363 71),Z4005,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1282 u90 90),Z2259,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,Z1555,Z2537,Z3385⟩,⟨⟨Z797,Z4154,Z797,Z797⟩,Z1773,(R u101 Z2745 101),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1107,(R (R Z2164 u110 110) u122 122),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z436,(R Z4022 u90 90),Z436,Z436⟩,(R u92 (R u84 Z1440 84) 92),(R u101 Z2317 101),Z3271⟩,⟨⟨Z657,Z4100,Z657,Z657⟩,Z1581,(R (R Z2616 u49 49) u59 59),Z3445⟩,⟨(R u65 Z851 65),Z1865,Z2786,Z3754⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3951,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1163 71),Z2219,(R u121 Z3040 121)⟩,⟨⟨Z484,Z4040,Z484,Z484⟩,Z1500,Z2392,Z3295⟩,⟨⟨(R u7 Z725 7),Z4117,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1628 u28 28),Z2653,Z3545⟩,⟨Z909,(R u37 Z1906 37),Z2807,Z3816⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1202,Z2236,(R u121 Z3144 121)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,Z1519,Z2458,Z3321⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,Z1712,(R u84 Z2686 84),Z3596⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 (R u71 Z2000 71) 101),Z2857,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1067,(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z369 71),Z4010,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1358,Z2263,Z3247⟩,⟨⟨(R Z621 u5 5),Z4078,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1559,Z2579,Z3395⟩,⟨⟨Z803,Z4158,Z803,Z803⟩,Z1817,Z2757,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,(R (R Z2169 u110 110) u122 122),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z451,(R Z4026 u90 90),Z451,Z451⟩,(R (R Z1470 u25 25) u61 61),Z2330,Z3277⟩,⟨⟨Z695,Z4105,Z695,Z695⟩,Z1589,Z2621,Z3467⟩,⟨Z864,Z1870,Z2792,Z3759⟩⟩,⟨⟨⟨Z189,Z3955,Z189,Z189⟩,(R u71 Z1171 71),Z2223,(R u92 Z3085 92)⟩,⟨⟨Z496,Z4044,Z496,Z496⟩,Z1504,Z2408,Z3301⟩,⟨⟨(R u71 Z739 71),Z4125,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1632 u28 28),Z2664,Z3569⟩,⟨Z932,(R u101 Z1932 101),Z2813,Z3828⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3972,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1215 84),Z2240,(R Z3182 u61 61)⟩,⟨⟨Z545,Z4062,Z545,Z545⟩,Z1534,Z2478,Z3326⟩,⟨⟨Z772,Z4142,Z772,Z772⟩,Z1750,Z2690,Z3615⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2025,Z2865,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z398 1),Z4014,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1366 u28 28) u59 59),Z2268,Z3261⟩,⟨⟨Z632,Z4087,Z632,Z632⟩,Z1564,(R Z2591 u122 122),Z3425⟩,⟨⟨(R u1 Z817 1),Z4162,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1837,Z2767,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3942 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1128,(R (R Z2193 u41 41) u59 59),(R u121 Z3026 121)⟩,⟨⟨Z456,(R Z4030 u90 90),Z456,Z456⟩,Z1487,Z2344,Z3281⟩,⟨⟨(R Z702 u110 110),Z4109,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1594,Z2643,Z3501⟩,⟨Z882,(R u101 Z1891 101),Z2796,Z3763⟩⟩,⟨⟨⟨Z285,Z3959,Z285,Z285⟩,Z1177,Z2228,(R u92 Z3097 92)⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,Z1508,Z2420,Z3305⟩,⟨⟨(R u71 Z746 71),Z4130,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1650 92),(R u84 Z2677 84),Z3575⟩,⟨(R u84 Z944 84),(R u101 Z1941 101),Z2830,Z3832⟩⟩,⟨⟨⟨Z334,Z3976,Z334,Z334⟩,Z1224,Z2250,Z3199⟩,⟨⟨(R Z570 u28 28),Z4066,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1542,(R Z2485 u110 110),Z3333⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,Z1755,(R u37 Z2703 37),Z3619⟩,⟨Z1028,Z2031,Z2881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,Z2054,Z2888⟩,⟨⟨Z360,Z4000,Z360,Z360⟩,(R u121 Z1277 121),Z2255,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u92 Z588 92),Z4071,(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1552 u90 90),(R u121 Z2525 121),Z3359⟩,⟨⟨Z791,Z4151,Z791,Z791⟩,Z1762,(R u101 Z2732 101),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3924,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1098,Z2145,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z422 65),(R Z4019 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 (R u84 Z1429 84) 92),(R u37 Z2278 37),Z3268⟩,⟨⟨(R Z651 u69 69),Z4097,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1571,Z2604,Z3434⟩,⟨⟨(R u65 Z845 65),Z4167,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1844,Z2781,Z3746⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,(R u7 Z1149 7),Z2203,(R u121 Z3037 121)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1497,Z2385,Z3292⟩,⟨⟨(R u7 Z714 7),Z4114,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1604,Z2649,Z3527⟩,⟨(R u84 Z902 84),(R u101 Z1899 101),Z2802,Z3791⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3965,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1196,Z2233,(R u121 Z3137 121)⟩,⟨⟨Z520,Z4055,Z520,Z520⟩,Z1515,Z2433,Z3315⟩,⟨⟨Z759,Z4135,Z759,Z759⟩,(R u101 (R u65 Z1698 65) 101),(R u84 Z2683 84),Z3591⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),Z2843,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3903 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,Z2060,Z2910⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u58 Z1308 58),Z2260,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z602,Z4075,Z602,Z602⟩,Z1556,Z2541,Z3386⟩,⟨⟨Z798,Z4155,Z798,Z798⟩,Z1799,Z2748,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3933,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1109,(R (R Z2166 u110 110) u122 122),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z440,(R Z4023 u90 90),Z440,Z440⟩,(R u92 (R Z1443 u90 90) 92),(R u101 Z2320 101),Z3272⟩,⟨⟨Z678,Z4101,Z678,Z678⟩,Z1582,(R (R Z2618 u49 49) u59 59),Z3446⟩,⟨(R u65 Z853 65),Z1867,Z2788,Z3756⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3952,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1165 71),Z2220,(R u121 Z3041 121)⟩,⟨⟨(R Z487 u90 90),Z4041,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1501,Z2394,Z3296⟩,⟨⟨Z728,Z4119,Z728,Z728⟩,(R Z1629 u28 28),Z2655,Z3563⟩,⟨(R Z915 u90 90),(R u37 Z1907 37),Z2808,Z3823⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3969,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u20 20),Z2237,(R u121 Z3149 121)⟩,⟨⟨Z540,Z4059,Z540,Z540⟩,Z1525,Z2459,Z3322⟩,⟨⟨Z769,Z4139,Z769,Z769⟩,Z1725,Z2687,Z3599⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2011,Z2858,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,(R Z1070 u69 69),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z370 71),Z4011,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2264,Z3258⟩,⟨⟨Z628,Z4080,Z628,Z628⟩,Z1560,Z2586,Z3397⟩,⟨⟨Z805,Z4159,Z805,Z805⟩,Z1818,Z2760,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1125,Z2170,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z452,(R Z4027 u90 90),Z452,Z452⟩,(R (R Z1472 u25 25) u61 61),Z2333,Z3278⟩,⟨⟨Z699,Z4106,Z699,Z699⟩,Z1590,Z2636,Z3486⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),Z2793,Z3760⟩⟩,⟨⟨⟨Z247,Z3956,Z247,Z247⟩,(R u71 Z1172 71),Z2224,(R u92 Z3088 92)⟩,⟨⟨Z497,Z4045,Z497,Z497⟩,Z1505,Z2409,Z3302⟩,⟨⟨(R u71 Z740 71),Z4126,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1633 92),Z2674,Z3570⟩,⟨Z935,(R u101 Z1934 101),Z2815,Z3829⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3973,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1217,Z2241,Z3186⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,Z1535,(R Z2482 u110 110),Z3327⟩,⟨⟨Z773,Z4143,Z773,Z773⟩,Z1752,(R u84 Z2691 84),Z3616⟩,⟨(R u84 Z1019 84),Z2028,Z2869,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3920,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4015,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1393,Z2269,Z3262⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,Z1565,(R Z2592 u122 122),Z3427⟩,⟨⟨(R u1 Z823 1),Z4163,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1839,Z2768,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R (R Z2194 u41 41) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z459,(R Z4031 u90 90),Z459,Z459⟩,Z1490,Z2345,Z3282⟩,⟨⟨(R Z703 u110 110),Z4110,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1595,Z2644,Z3503⟩,⟨(R Z887 u20 20),(R u101 Z1892 101),Z2797,Z3764⟩⟩,⟨⟨⟨Z287,Z3961,Z287,Z287⟩,Z1182,Z2229,(R u92 Z3098 92)⟩,⟨⟨Z509,Z4049,Z509,Z509⟩,Z1511,Z2424,Z3306⟩,⟨⟨(R u71 Z748 71),Z4131,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u92 Z1651 92),Z2678,Z3577⟩,⟨(R u84 Z945 84),(R Z1957 u110 110),Z2833,Z3854⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3977,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1227 84),Z2251,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z571 u28 28),Z4067,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1546,(R Z2487 u110 110),Z3339⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1756,(R u37 Z2710 37),Z3620⟩,⟨Z1030,Z2034,Z2882,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484980 ok2484980)
