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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3391821) (lf 548899) (lf 548899)) (node (lf 1053944578930204834) (lf 15436734566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1053962173398220994) (lf 139104396091627)) (node (node (lf 1302663) (lf 3539327) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 122610110882003) (lf 2023635)) (node (node (lf 6715326495144419672198) (lf 123155772080156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810909) (lf 16980386005) (lf 140203773386943)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 12953575601) (lf 127008828350631) (lf 3260687))) (node (node (node (lf 4630585349) (lf 3293535) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 139652204838996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 647239) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 14228185172) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170427993604118) (lf 66526426882121) (lf 827477)) (node (node (lf 102814874558611) (lf 117659287601196) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 105784551419033653416149022) (lf 70926889590849)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 125907571875973) (lf 66528037642313) (lf 3490079))) (node (node (node (lf 1368199) (lf 3178857) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (lf 114912724066449) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 1581209) (lf 119311441764505) (lf 16712130777)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 34638576148527) (lf 15101272273) (lf 141304358904001)) (node (node (lf 125906229436549) (lf 15301640259) (lf 125906229436549) (lf 125906229436549)) (lf 44535120437257) (lf 16712016101) (lf 3424565))) (node (node (node (lf 95117487743109) (lf 3473785) (lf 95117487743109) (lf 95117487743109)) (lf 11216124826914795126800) (lf 14564368595) (lf 111225898279995991999184944)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (lf 1548349) (lf 1794139) (lf 16980599021)) (node (node (lf 35736342749213) (lf 116560447045686) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866543) (lf 1062977070778040516) (lf 3252619)) (node (node (lf 1908901) (lf 123158724870216) (lf 1908901) (lf 1908901)) (lf 8560262142083443769480) (lf 16040943787) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 16644694136) (lf 59926403964965) (lf 59926403964965)) (lf 5436448781) (lf 139104127639725)) (node (node (lf 1695919) (lf 11543830572) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 136349911810076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472891) (lf 16980287693) (lf 9445881521099197104318)) (node (node (lf 1306066984232058915) (lf 131953878499386) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1630403) (lf 9076843046387410583718) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 131955757547606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1695943) (lf 62129856897071)) (node (node (lf 7674638256168252833928) (lf 15033491552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499317) (lf 66526963769429) (lf 16712130791)) (node (node (lf 981871590655615122) (lf 131952938975276) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401632412) (lf 140202699579551) (lf 70926621089889)) (node (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (lf 8412634141899923931268) (lf 128108608659657) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (lf 8855446076609906966728) (lf 9372026984762366017742)) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (lf 1531963) (lf 136903762043081) (lf 17114833147)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 15504023779) (lf 141304224686305)) (node (node (lf 10846928735012479320070) (lf 16107044931) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 99135754527527676485861384) (lf 16175145161) (lf 3408183))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 12953460909) (lf 117112149942421) (lf 111225898279994892218925104)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311931) (lf 1794259) (lf 16980484285)) (node (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 7084410014100092207262) (lf 1062977070777794724) (lf 3350935)) (node (node (lf 1044931881714614408) (lf 136352864600136) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 745551) (lf 68727060930667) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 17047347326) (lf 59927477755949) (lf 59927477755949)) (lf 1712333) (lf 139104396091597)) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (lf 99517816152213) (lf 9076798001593970114710) (lf 1126035161941164210)) (node (node (lf 7969714099905612644488) (lf 100067101294636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399599773) (lf 1008926177527169180) (lf 70927023841377)) (node (node (lf 11476983971) (lf 12885450816) (lf 11476983971) (lf 11476983971)) (lf 46734412161093) (lf 66527500755045) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 1499289) (lf 66526426865689) (lf 17114783959)) (node (node (lf 15944730714125) (lf 100067638165556) (lf 15944730714125) (lf 15944730714125)) (lf 35738356244527) (lf 12987084341976450662480) (lf 141304359002361)) (node (node (lf 11611185285) (lf 1597519) (lf 11611185285) (lf 11611185285)) (lf 98531217785703672605851654) (lf 16175145191) (lf 3326247))) (node (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622125) (lf 138554572243056) (lf 35737416622125) (lf 35737416622125)) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 109961363914776) (lf 46732801155093) (lf 46732801155093)) (lf 1414164371814563866) (lf 119311307448473) (lf 17114816747)) (node (node (lf 12819112095) (lf 139650057355316) (lf 12819112095) (lf 12819112095)) (lf 106115691405471) (lf 15504007331) (lf 141303956250817)) (node (node (lf 15503646887) (lf 16912449603) (lf 15503646887) (lf 15503646887)) (lf 128107132035271) (lf 7315742763) (lf 3359035))) (node (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (lf 16174686353) (lf 14295802005) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 105563585773596) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860077) (lf 14967070875) (lf 1720445434923434046)) (node (node (lf 35736342700049) (lf 139650191573046) (lf 35736342700049) (lf 35736342700049)) (lf 35738356260897) (lf 61029808136231) (lf 3178761)) (node (node (lf 10994736874783114616866) (lf 14228774996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1679555) (lf 68727060930661) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 126458065109076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 13758931085) (lf 130307497500845)) (node (node (lf 5435957257) (lf 1597575) (lf 5435957257) (lf 5435957257)) (lf 1499191) (lf 48934106603545) (lf 991285)) (node (node (lf 50031738724379) (lf 109962706092076) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472877) (lf 69825498701915) (lf 70927023808577)) (node (node (lf 29140078338083) (lf 13893107776) (lf 29140078338083) (lf 29140078338083)) (lf 55531042086981) (lf 66527500755017) (lf 3277083))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 53331750363153) (lf 140203907735787)) (node (node (lf 10403111059) (lf 16912449543) (lf 10403111059) (lf 10403111059)) (lf 16711688373) (lf 66526426767385) (lf 16577650871)) (node (node (lf 10805813403) (lf 13087703092) (lf 10805813403) (lf 10805813403)) (lf 35738356211743) (lf 106390194929471083827036192) (lf 141304358969585)) (node (node (lf 15369281669) (lf 14362001475) (lf 15369281669) (lf 15369281669)) (lf 8486466157489704943750) (lf 136905372803301) (lf 3178801))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (lf 14698569875) (lf 62129722695761)) (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150620029082) (lf 8265118743802991411352) (lf 16846119099)) (node (node (lf 12819095703) (lf 13087719478) (lf 12819095703) (lf 12819095703)) (lf 140200686117023) (lf 13134568226422339960868) (lf 9482770504547611443392)) (node (node (lf 1450151) (lf 13422420040) (lf 1450151) (lf 1450151)) (lf 114912455598217) (lf 15906726115) (lf 3195197))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (lf 12148170915) (lf 1540282755513507910) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 10469629980) (lf 47832447000599) (lf 47832447000599)) (lf 35738221912093) (lf 16980336853) (lf 141304358953151)) (node (node (lf 87045020344130017658339344) (lf 109963645616186) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806492703664705601568) (lf 1612349146650951718) (lf 3195149)) (node (node (lf 129205167038635) (lf 15034081376) (lf 129205167038635) (lf 129205167038635)) (lf 1925327) (lf 62129722466349) (lf 3490121))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457357) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1053944579064422562) (lf 16107044943) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1679437) (lf 132507057873069)) (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 119311441748167) (lf 2023603)) (node (node (lf 7896026205551489900678) (lf 125354795368476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723570745373) (lf 15101239453) (lf 9445881521099734106334)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 565315) (lf 9076870068535266394310) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 778319) (lf 62129856929895)) (node (node (lf 11879456909) (lf 14362001415) (lf 11879456909) (lf 11879456909)) (lf 1396149973036613654) (lf 48934106505241) (lf 827445)) (node (node (lf 120409073885339) (lf 123156845821996) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 105785658223678075989245982) (lf 70926889525345)) (node (node (lf 11611185315) (lf 126456722931776) (lf 11611185315) (lf 11611185315)) (lf 125908377247941) (lf 13282160193960349040712) (lf 3522847))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 29138736029715) (lf 94568200896536) (lf 29138736029715) (lf 29138736029715)) (lf 2040001) (lf 123709622509769) (lf 17249018089)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 17248821465) (lf 141304224751857)) (node (node (lf 1368103) (lf 15302418532) (lf 1368103) (lf 1368103)) (lf 57729796874249) (lf 15638241481) (lf 3506485))) (node (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 119311307530437) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 136349643374616) (lf 117108525670533) (lf 117108525670533)) (lf 35738222026805) (lf 6376087579) (lf 16980598973)) (node (node (lf 35736342749209) (lf 117659958689846) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 1062977070778040484) (lf 3285391)) (node (node (lf 1450121) (lf 125357748158536) (lf 1450121) (lf 1450121)) (lf 8560262142083443753096) (lf 15772442795) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 16912449615) (lf 33538393350181) (lf 33538393350181)) (lf 5167947789) (lf 139104396091621)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674136010772) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 10330573015638421454868) (lf 138548935098396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103916399665325) (lf 14295867549) (lf 9445881518900173848766)) (node (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 9076870068535266164902) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 136353804124246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1827023) (lf 69826572574767)) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (lf 12282405017) (lf 53332287332377) (lf 16712130775)) (node (node (lf 981886983818403986) (lf 136350985551916) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808193998979228) (lf 8265145767599913156766) (lf 70926621089857)) (node (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (lf 1630279) (lf 15638257893) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 8265082710607389065360) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (lf 1414164371881812010) (lf 123709622493385) (lf 16980599019)) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (lf 69823216672815) (lf 15772459235) (lf 141304224686273)) (node (node (lf 10847144907794593103878) (lf 16107724912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912455614661) (lf 16712016073) (lf 3424567))) (node (node (node (lf 918820095555379332) (lf 3375485) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879686289) (lf 14564368581) (lf 132507192107241)) (node (node (lf 7822122132367603810436) (lf 98966515908636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33539064504349) (lf 2056411) (lf 1153060609606910140)) (node (node (lf 35736342732817) (lf 131953610063926) (lf 35736342732817) (lf 35736342732817)) (lf 9371810785588483047582) (lf 1892455) (lf 3449251)) (node (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 876623) (lf 62129722712109) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 117661971955796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 5435957261) (lf 12483354682) (lf 5435957261) (lf 5435957261)) (lf 12685058213) (lf 1777753) (lf 1024121)) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (lf 139100906021037) (lf 1135030266031079580) (lf 70927023841345)) (node (node (lf 15235113123) (lf 13087801408) (lf 15235113123) (lf 15235113123)) (lf 55530505183301) (lf 57731273498697) (lf 3522841))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (lf 2039991) (lf 66526963769417) (lf 17114783927)) (node (node (lf 10478020867438799962132) (lf 102266661453876) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738356244511) (lf 12986944728738332016672) (lf 141304359002353)) (node (node (lf 15369347237) (lf 1695939) (lf 15369347237) (lf 15369347237)) (lf 127008023060679) (lf 136904835915977) (lf 3309867))) (node (node (node (lf 13490069641) (lf 3506545) (lf 13490069641) (lf 13490069641)) (node (lf 62125695688749) (lf 139654083887216) (lf 62125695688749) (lf 62125695688749)) (lf 14295916691) (lf 1974385)) (node (node (lf 46732801187861) (lf 10201194520) (lf 46732801187861) (lf 46732801187861)) (lf 105016045559979) (lf 136903762026649) (lf 17114816731)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 140200686117051) (lf 15772442787) (lf 141303419248833)) (node (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128107668906183) (lf 7449960491) (lf 3391803))) (node (node (node (lf 647199) (lf 3539325) (lf 647199) (lf 647199)) (lf 132504104607889) (lf 972894631594852500) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 10469531676) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977645) (lf 14698569883) (lf 1720445434923302974)) (node (node (lf 53328528744465) (lf 105565599039546) (lf 53328528744465) (lf 53328528744465)) (lf 70922862583869) (lf 1612349146718330950) (lf 3211529)) (node (node (lf 102816082665643) (lf 14362001487) (lf 102816082665643) (lf 102816082665643)) (lf 1794253) (lf 62129722662957) (lf 3375433)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 131955623329876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1941709) (lf 139104127393965)) (node (node (lf 3288604689) (lf 13422878792) (lf 3288604689) (lf 3288604689)) (lf 34638307581975) (lf 53332287348809) (lf 1024101)) (node (node (lf 10404368998033204142098) (lf 11543371820) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 69825498701911) (lf 70927023743073)) (node (node (lf 55528357404707) (lf 116561118134336) (lf 55528357404707) (lf 55528357404707)) (lf 125907840344261) (lf 66528037642341) (lf 3391773))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (lf 62128917192721) (lf 132507192090799)) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (lf 1482905) (lf 123709622509781) (lf 2039929)) (node (node (lf 10537361557) (lf 109963242962996) (lf 10537361557) (lf 10537361557)) (lf 69823350956087) (lf 12987084341976047943712) (lf 141304358969569)) (node (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 1646665) (lf 132506789388489) (lf 3309873))) (node (node (node (lf 24740957888517) (lf 3408249) (lf 24740957888517) (lf 24740957888517)) (lf 62125695672337) (lf 8043744303020015894674) (lf 62129722695729)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 9224227824150619963546) (lf 9150593986187843240088) (lf 2072701)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 130307497681093) (lf 9482761497348356702400)) (node (node (lf 1908903) (lf 13893173320) (lf 1908903) (lf 1908903)) (lf 8560262142083443769540) (lf 16846266603) (lf 3350935))) (node (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 1540282755513507862) (lf 9445818463007429755056)) (node (node (lf 47832447049751) (lf 13892812828) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311917) (lf 14698586269) (lf 141304358887647)) (node (node (lf 8265006124671624773784) (lf 12482895930) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 96718788228421268288176160) (lf 131407277777123) (lf 3162383)) (node (node (lf 129205167022243) (lf 15301640271) (lf 129205167022243) (lf 129205167022243)) (lf 1794243) (lf 68726792429613) (lf 3195211))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 16107823216) (lf 1417261) (lf 1417261)) (lf 5436448837) (lf 139104127639781)) (node (node (lf 1433759) (lf 10469212167) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 122610110881991) (lf 2056419)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 95509714816837451367415836) (lf 16980385997) (lf 9445881521099734106302)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (lf 581699) (lf 9076870068535266394278) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 909391) (lf 69826572574827)) (node (node (lf 14026940553) (lf 14362402902) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 66526426882073) (lf 696373)) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (lf 7084401006900703232156) (lf 140202833862871) (lf 70926889525313)) (node (node (lf 12148056227) (lf 131954281152576) (lf 12148056227) (lf 12148056227)) (lf 125908377182341) (lf 132506789404901) (lf 3326241))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 132505178579089) (lf 131407411994799)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 2039961) (lf 136904298930391) (lf 17249018073)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 17248821457) (lf 141304224751841)) (node (node (lf 56628540137507) (lf 15435874371) (lf 56628540137507) (lf 56628540137507)) (lf 99135754527527676485877828) (lf 136905372803273) (lf 3522869))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (lf 16174686383) (lf 14295916741) (lf 111225898279995991998988336)) (node (node (lf 117110136348821) (lf 138548666662936) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026797) (lf 190221820583962) (lf 17249050861)) (node (node (lf 53330676293663) (lf 123157516910646) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833775) (lf 1044961022799544484) (lf 3293443)) (node (node (lf 1908913) (lf 126457259802696) (lf 1908913) (lf 1908913)) (lf 647245) (lf 9224444023324234498218) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 16913129596) (lf 59926672416805) (lf 59926672416805)) (lf 12249124497688531337228) (lf 132507057823949)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 12148170917) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 10330573015638421454856) (lf 139648446742556) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916399665309) (lf 16980287645) (lf 9408965512754617893054)) (node (node (lf 12013838499) (lf 138550948364346) (lf 12013838499) (lf 12013838499)) (lf 1859779) (lf 1908841) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 1958095) (lf 69826438324327)) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (lf 16711606453) (lf 66526426865737) (lf 16712130743)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 9371954918371161129118) (lf 70926620958785)) (node (node (lf 125906229436579) (lf 13422362691) (lf 125906229436579) (lf 125906229436579)) (lf 56630687899719) (lf 136905372803303) (lf 3260711))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 139653412798566) (lf 16040583343) (lf 16040583343)) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 29138736029701) (lf 10201096216) (lf 29138736029701) (lf 29138736029701)) (lf 1414164371881811994) (lf 136904298930389) (lf 16980599003)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 69823216672799) (lf 15369789603) (lf 141304224555201)) (node (node (lf 12282290339) (lf 16643981379) (lf 12282290339) (lf 12282290339)) (lf 119310502125765) (lf 1925227) (lf 3506487))) (node (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (lf 16174686381) (lf 14564368533) (lf 141303419363565)) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570860085) (lf 1794203) (lf 2089087)) (node (node (lf 53328528777233) (lf 136351656640566) (lf 53328528777233) (lf 53328528777233)) (lf 1581121) (lf 61029942616103) (lf 3547567)) (node (node (lf 32438613270563) (lf 139651399532616) (lf 32438613270563) (lf 32438613270563)) (lf 12175328519692063703106) (lf 59930565189677) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 123159530176596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1679557) (lf 139104127590605)) (node (node (lf 2214731785) (lf 12886007872) (lf 2214731785) (lf 2214731785)) (lf 12148056213) (lf 53332287348821) (lf 991333)) (node (node (lf 32437673631771) (lf 105564659515436) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 1826911) (lf 70927023808625)) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042054213) (lf 66528037642343) (lf 3195163))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 131956428636256) (lf 7449485359) (lf 7449485359)) (lf 53331750395921) (lf 110621361578709332567638062)) (node (node (lf 12013707411) (lf 16643981319) (lf 12013707411) (lf 12013707411)) (lf 1581237) (lf 53332287234073) (lf 16577781975)) (node (node (lf 10478020867438799962124) (lf 105565196386356) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 69823350956091) (lf 12987084341976450662432) (lf 141304359002337)) (node (node (lf 12148056197) (lf 14227767363) (lf 12148056197) (lf 12148056197)) (lf 7896134315035445444742) (lf 16712016103) (lf 3375405))) (node (node (node (lf 13490135177) (lf 3539313) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446959) (lf 138555109113976) (lf 62126769446959) (lf 62126769446959)) (lf 14698602707) (lf 62129856946225)) (node (node (lf 117108257235091) (lf 13892780056) (lf 117108257235091) (lf 117108257235091)) (lf 7010609527555859234970) (lf 136904298930377) (lf 17114816699)) (node (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (lf 140200686117047) (lf 8634112179769926238370) (lf 9482770506747171569856)) (node (node (lf 1368229) (lf 17046683715) (lf 1368229) (lf 1368229)) (lf 119310502125705) (lf 1630363545496281130) (lf 3506491))) (node (node (node (lf 647215) (lf 3359103) (lf 647215) (lf 647215)) (lf 12282405043) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 13087506460) (lf 30238650343447) (lf 30238650343447)) (lf 35738221977629) (lf 15101288661) (lf 14093889002892771967038)) (node (node (lf 53330676293657) (lf 12482797626) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779502624) (lf 1612349146718330918) (lf 3227913)) (node (node (lf 102815948431523) (lf 14362992726) (lf 102815948431523) (lf 102815948431523)) (lf 1925325) (lf 68727060930637) (lf 3424585)))) (node (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 136353669906516) (lf 103915460059301) (lf 103915460059301)) (lf 1679501) (lf 8855504637150434525356)) (node (node (lf 5436088337) (lf 1105999) (lf 5436088337) (lf 5436088337)) (lf 170428463505446) (lf 66526963769431) (lf 1024085)) (node (node (lf 10404369013426501148690) (lf 13892943916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996946589) (lf 53332690001951) (lf 70927023743041)) (node (node (lf 55528894275619) (lf 117660629778496) (lf 55528894275619) (lf 55528894275619)) (lf 125908377215173) (lf 62129454227529) (lf 3440925))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (lf 101553901283135817486237712) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 17046683655) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2039989) (lf 119311441764553) (lf 1693423836756508760)) (node (node (lf 10537361549) (lf 12080242740) (lf 10537361549) (lf 10537361549)) (lf 69823350956079) (lf 15101321425) (lf 141304358969537)) (node (node (lf 125906229502117) (lf 15033172035) (lf 125906229502117) (lf 125906229502117)) (lf 57729796874311) (lf 16175145189) (lf 3375413))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446929) (lf 1744981) (lf 62129722499121)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (lf 9224218816401005428890) (lf 9150593986187843141784) (lf 1711438235534458940)) (node (node (lf 14966841503) (lf 12214460470) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 130307766132933) (lf 3195139)) (node (node (lf 1450149) (lf 116561655005256) (lf 1450149) (lf 1450149)) (lf 8560226109437932765320) (lf 15906726059) (lf 3375425))) (node (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (lf 12550856883) (lf 1540279456911376406) (lf 2056439)) (node (node (lf 87421443301523) (lf 116558702215196) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311901) (lf 16980336797) (lf 141304358887615)) (node (node (lf 8265006124671624773776) (lf 13893058618) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806492703664705503264) (lf 131407143526599) (lf 3211535)) (node (node (lf 837765199746654370) (lf 15302516836) (lf 837765199746654370) (lf 837765199746654370)) (lf 1925315) (lf 68726792233005) (lf 3244363))))) (node (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 16643981391) (lf 26941055131685) (lf 26941055131685)) (lf 7315529805) (lf 130307900350637)) (node (node (lf 1695903) (lf 10470088732) (lf 1695903) (lf 1695903)) (lf 6863008549520194945170) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 48929945346069) (lf 131951865233436) (lf 48929945346069) (lf 48929945346069)) (lf 106115557187741) (lf 16980385949) (lf 9445881521099733975230)) (node (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (lf 1614019) (lf 8781695141208057757862) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1712335) (lf 69826572574823)) (node (node (lf 14027202705) (lf 15033171975) (lf 14027202705) (lf 14027202705)) (lf 12953510069) (lf 53332287332425) (lf 17114800375)) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808194401697948) (lf 140202699612375) (lf 70926889394241)) (node (node (lf 15369281699) (lf 136352327729216) (lf 15369281699) (lf 15369281699)) (lf 7822338331541218279556) (lf 136904835916005) (lf 3522851))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 132506252353737) (lf 140203773485231)) (node (node (lf 15944596496389) (lf 100065759117336) (lf 15944596496389) (lf 15944596496389)) (lf 1116998272919437464) (lf 123709622509721) (lf 1153058410315186392)) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (lf 69823216705583) (lf 9445746397715736690848) (lf 141304224751809)) (node (node (lf 56628540203047) (lf 15436636262) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877768) (lf 16712081641) (lf 3359031))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607919) (lf 14295916693) (lf 111225898279995991730552880)) (node (node (lf 117110136283269) (lf 139648178307096) (lf 117110136283269) (lf 117110136283269)) (lf 35738222026781) (lf 1827035) (lf 17249050813)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 1062975421309026468) (lf 3326211)) (node (node (lf 1908873) (lf 131954818023496) (lf 1908873) (lf 1908873)) (lf 745549) (lf 1941613) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 17046683727) (lf 33538393350157) (lf 33538393350157)) (lf 14027432133) (lf 132507057823917)) (node (node (lf 1140957193) (lf 12214255623) (lf 1140957193) (lf 1140957193)) (lf 12148170901) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 10330573015638421438472) (lf 98967589650476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139100906021045) (lf 16980222109) (lf 2105473)) (node (node (lf 15235063971) (lf 139650460008506) (lf 15235063971) (lf 15235063971)) (lf 1613893) (lf 62129454243941) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 1712209) (lf 69826438324271)) (node (node (lf 1812127763) (lf 15435874311) (lf 1812127763) (lf 1812127763)) (lf 1581239) (lf 48933972287513) (lf 17114783975)) (node (node (lf 18143888236557) (lf 139649520484396) (lf 18143888236557) (lf 18143888236557)) (lf 35738356244535) (lf 1843297) (lf 70926084087873)) (node (node (lf 12148121765) (lf 13423370312) (lf 12148121765) (lf 12148121765)) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3309863))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 14430150867) (lf 9372026984762097385646)) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (lf 1414163272302936090) (lf 136903762026697) (lf 16980598971)) (node (node (lf 86441664369572614550798358) (lf 138550545711156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405487) (lf 15772475619) (lf 141303956250849)) (node (node (lf 15503515811) (lf 16644595832) (lf 15503515811) (lf 15503515811)) (lf 119311039013063) (lf 7449976939) (lf 3522871))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (lf 16174817457) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 33539064438813) (lf 14967070931) (lf 1720445434923434078)) (node (node (lf 53330676293661) (lf 138550679928886) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260913) (lf 57731273252903) (lf 3383707)) (node (node (lf 58827831877675) (lf 14227767375) (lf 58827831877675) (lf 58827831877675)) (lf 1695949) (lf 68726792478765) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307651596) (lf 125358553464916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15906480325) (lf 139104127590573)) (node (node (lf 3288473609) (lf 1597447) (lf 3288473609) (lf 3288473609)) (lf 846776247694688404) (lf 48934106603593) (lf 991317)) (node (node (lf 32437539397651) (lf 13087637548) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472885) (lf 53332690034775) (lf 70927023808609)) (node (node (lf 1351717) (lf 12885549120) (lf 1351717) (lf 1351717)) (lf 55530236715013) (lf 62129454243913) (lf 3244315))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 14161191059) (lf 16644104312) (lf 14161191059) (lf 14161191059)) (lf 12953493657) (lf 66526963769369) (lf 16577781943)) (node (node (lf 10478020867438799912972) (lf 12080144436) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 35738356211759) (lf 12987084341976450596896) (lf 141304359002305)) (node (node (lf 15369412773) (lf 14228676692) (lf 15369412773) (lf 15369412773)) (lf 8486430125394151096454) (lf 15638257865) (lf 3391789))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 139654620758136) (lf 35737416605713) (lf 35737416605713)) (lf 14430134419) (lf 62129856716849)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 9224227824150620029098) (lf 136903761928345) (lf 16846250171)) (node (node (lf 14966579355) (lf 12214362166) (lf 14966579355) (lf 14966579355)) (lf 140200686117039) (lf 1876069) (lf 9482770506746634698944)) (node (node (lf 11208532105) (lf 17047249022) (lf 11208532105) (lf 11208532105)) (lf 119311039013061) (lf 16040960235) (lf 3522875))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550840499) (lf 52232641372183) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 109961632350236) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311925) (lf 16980386011) (lf 141304358985951)) (node (node (lf 53330676293649) (lf 13087752250) (lf 53330676293649) (lf 53330676293649)) (lf 11806492703664705601584) (lf 1612345848116068390) (lf 3326217)) (node (node (lf 129204227498147) (lf 15033172047) (lf 129204227498147) (lf 129204227498147)) (lf 1794255) (lf 68727060930605) (lf 3457353)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 138552693194836) (lf 130303739076749) (lf 130303739076749)) (lf 663631) (lf 9298240007368015970476)) (node (node (lf 5436219409) (lf 1695879) (lf 5436219409) (lf 5436219409)) (lf 170428463505430) (lf 53332287348761) (lf 1024053)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971885) (lf 69825498701855) (lf 70927023611969)) (node (node (lf 29140078338053) (lf 123158187999296) (lf 29140078338053) (lf 29140078338053)) (lf 117111478853765) (lf 66527500738633) (lf 3522845))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 1220629) (lf 17046757502) (lf 1220629) (lf 1220629)) (lf 16711590041) (lf 136903762043093) (lf 17249018103)) (node (node (lf 10537312397) (lf 13893009460) (lf 10537312397) (lf 10537312397)) (lf 69823350956063) (lf 17248821471) (lf 141304358904033)) (node (node (lf 125905692565637) (lf 15033983072) (lf 125905692565637) (lf 125905692565637)) (lf 44535120453641) (lf 136904835899593) (lf 3391797))) (node (node (node (lf 9887797121270329483268) (lf 3449251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215908654132681342992) (lf 1531272257522401300) (lf 111225898279995991999184976)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 9224227823600260169882) (lf 9150593986187708924056) (lf 17249050875)) (node (node (lf 8191210140627843104918) (lf 13893025846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866551) (lf 128108474179749) (lf 3227907)) (node (node (lf 1351817) (lf 117661166649416) (lf 1351817) (lf 1351817)) (lf 8560262138234951729288) (lf 16040943843) (lf 3408193))) (node (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (lf 12282388643) (lf 12617996333166656798742) (lf 2023651)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (lf 33538661785629) (lf 15101239501) (lf 141304358756543)) (node (node (lf 8265006124671490523280) (lf 116560715481146) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806492703664571285536) (lf 131407143526567) (lf 3244303)) (node (node (lf 1053937981860438178) (lf 15435874383) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1925339) (lf 132507057873125) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d45f34be197c21a644758be38d2a06dc4814be18d2a240c2a4869711fa1a4c48588fb11ea2f8c5f086bd17d22fb45f3856297db1a54481869312161a6447585a50aba241c395871511e224345f5c31715d52fa634a89030a921a5c47e8693121623ec47a856717cf18145424be58a920e742d4856497c31a5448185490d2e23f4349890b11f623d42808a85120218142598be10acd2f8e34b88fd0d2a240c349890b0b1a15942b1839d0c1623dc2d0890697c30e7447b4bdf83720e942b24bdd8c7218043384bdb86760dda5ecc1a70ac52f5e132808a97ab15b43784bd38bfe2f462a58560979f03742394bcd8aa2073c2c44bcb8d0a1c125afc6c916bd2f262e4867a84e709cc133808a978f189c28d86f4978b071c0e28a8c9787097421d86689783175c326824d048e0b5a0bfc3b316ae1a2c2c4417b82f601ec0bf4bbf812e02541be4bbd82ae13c42964bbb94361d2450a481190be20421aec345053d0d6e1ad808b023e0d7416c435b83e60d6a5dcc39d0ac12ede313865e95d71cdc5754bb5876612425d9c54d0ac52ec63fd83ec975f06dc14b4bad86160b621adc35b05ad2eae35288c497530b944c64ba786c20d8c0454ba58e6a2e8e29286b10e0d2e86349894e973f07d416e4b9d865a0cec16c83518d9e1b5452c434f869e0d425cdc51b0de52e6634c88ea972f098c0454b958d6228aa5c9c5c50d8d2e46196837a971f1a4c50f4b8d8d3223125c5c6cb0d9a10025aac69916a92bf617982e3122520de57e883697131a9c3634b878d4e1cc43634b8585ee23925c1ca4117031a8c4a64b7f83ea088a5bec6a50d3e287a5bdc2f305ee24b25aecb5d12992de65ad894116ef1a844a34b758a9215825b9c31f16e306a414b4b6f837a2db630b85628f3721bc3cd4b6b836e2da61ce860b0ad12d9e305856296cb09b4309867a96c72c741bf4b618d4a235a5afc63d0e092d763528a1c96b71a8c3528a1696b30cbc1ba4b5787661ad42464b558d2e25025a9c697142d2d463508a40969f1aa435583b8969b19fc2b14b4b8cfa0b625a4c69511b92d1e34988e4968b0e742b24b438d4a24d25a0c017070e0e241ef4b3f8d4629021a8c35101152cf634c89a696771a8c4d04b398d52161259bc6a513352cd634a8b338d32251a598c42708520f823cfc76d0f3d2cbe34b892a906b21bc41a4b2d8c261baa3b5c53b0ed620aa584c68b0a9a2c242394b2b8a4a2ca6358848a964f1a8c46e4b25836607a23cac8690f292c8e3ef87b790de1eda54ac0db160d203e29d8a95101d2c8630b86ea963f06cc2e181e8963b0a2c53987de96371a5c4714b19835e249258bc2c1126926de4db8016962b06dc2b44b13888e0f82588c2c5161f0aec4a64ae995d224ea586c2c50582269a585c8a113e2022a584c0d5002d2c1e22980bc92ef25dc44980168f5b211c3d64ab7956e0dda582c6a90b4e1b1a581c6ef16032b444134aff82ae04a23e7c7cf08f61db440c4afd90ee212a57dc29f15f3042c3e3c7c710ee1e2257bc6290c462bd603b83ed0efa21a43fd4af387fe144a578c37915df2a6414f4aed8b721b1a575c6c90dd52ba60db89e295cf0cec54dca9b06ed2b9629a8ae38fca20be418882e90db21b454ac86f10511b1636289eb0d3e24ec3498a9495c3113c2464adf95a2212a561c62706f62ade3788875956e21d23f3c51b0fce2b0c379483990be20e256ec76d0f9d2b6e2e0856295b305bc29a4ad190ee21d2564c6cf0d211b16362893b1592278c34a8a9495931b1449d86e5159227a434b89dd15a219fc34181b70ace1b9c238829695af0dfc54886bc95ab217c42e4ad38fba1f843b7876b0f8e21d442e829d0de215b435e4ad1935e276c362893b159227a434b89dd0dbe1b9444d81b7159f2a142a58567074a11940a98690959b14043ac4acb8a9216ac2c24ac98d8a0af449d415384f609e400b40b982a602e40804ac78ede204c23d4ac58a3614d255fc16706fd1b16387869913d21cc43a287470d8a1afc4f689e1132a2afc159895a95871db44404abf8d3227a455f82c511a12afe35289dd067605d455f87dd0ede1f1c43a829f0de603bc07c851513be2b06227848a957f0de417a850d11ed2af643d87cb90be1f2a55dc87b102b217c40a4ab988a21a4255bc8770fb92ad625289de8f8b1db43e24ab3889e121a3dfc7bf10de1e2a558c04502192abe03b804d0ef6219c3b8478581ca0a5a3b4c0770ed21e12556c19103a52aa62dc8aa89557183c0de85629553183c2b14aa78b8e19ea552c22b044e062c1014aa38fbe2a86437886c953f11643484a9d90ee20da54dc29d15331f7454bc8770f8d2a5615e89e895270de4548c85d151f217c3f04a8d800601dc3ae88690ef91d86001875f8ec21d7a545c6a313c52a26352893a950f1db43f34a8589f214242004a8389220d7e077829e86ab0d541af8324950321bc4074a7f89ee14142004a7d80f601f41b44a7b80060fb43af88570ff929e618b86ea8f831dac3e0476780061da43b34a77814a07a253ac7c7053d29ce43787be94e301dc13087b98ef6219c3dc4a6f8d2627aa536c18b03fe0ff61fe801694d703e424f847c94d3071c314857494cf03ec28e847a94cb10cc29d4a638a2e14d2530c49d096e236252fca5f147a165451f4a5f8b3616445234a5d85ca0cbc52dc25906ed) (ReplayFast.packedGroup 6 0x22844db483b914a210a418c8b11075208e4438830904322b4411481b917e208240bc8891035200644d88168803227c20047db913a2002019c0330fb50e260218388913310a45a7489780822ab21dcc42907710ed621483b4876f10a41db4803913e200a1d8c42107610ebe21083ae87630e141d843af870a0eba200c8990801005600a84008017002c20040138026100200bc9cb002d21be4df801690d3274c00b4867919e005a42fc9cf002d215e4ac801690a3264c00b484f9272005a421c9bb002d20ee4e38016906323d400b48239386005a410c9d7002d206e48b8016902f26bc00b48039366005a400c9b1002d1f6e44b801687f70fec00b43898712005a1c5c38b002d0fc61f88016870f0e1c00b438d871a005a3d8c7db0f611e963ed87a48eef1f6c3bb4077904601da001c82300051fe641188208f57215c3d547ef90ae1fba3f5c86917611d76434875c8fb321a43ec477990d21de23bdc8670ef51fa643387ea83131fa40c4414f8fd2053a3fac85f0fe9139643784e48f0721bc3c147d390de1f4a3bfc8310efd1fde41888168f4f20c43fc45d590a21752206c8510819028642880a08f47214442747a190a220ea3c3c8510fed175642185d489cb206c272440d900610323c1c801081906263d38188829f1e8c0a7477f8f42053a050c787014101de3c180768ef71dec03b47658efe01da001c76500050d9e6358366987b00dc61e435b84fa0d6a1f6c42507d91dae2d0876a984b0be46124be9870e2fa25e0c42d17812c261c68b08955f00d45574c978932325a5e1c72f178529fe1c68a7e978f1c6c5e3417f899205fa5f8c60917e12f763998bdc96e709e45b941c9807207220e5c039039518d62128634887b107c21e4633884a18ca291c4230a4514862118520809b00d402643b180760ec21d7c03b075d31862168c609797109c5e54b4f87122d3a1d3c387074d112e213844a889b109c2264449884e1122080c03f0201040e01f8102955b090c556464b885a192a0e9c04103a514b6215852c88b70e2c22d43a9870e0ea2324c42d0c911936216864c8c9f10b43274555871a1552295c42b0a550ee61c483b8876b0e241da4651885a19421dbc389076d317e1238c5e959f04ec5674bbd88562ef205cc03f0171326e4c3859912f1326635a83b30b05325e07c847a8f031e0403b475d8eba000a64ac1f7044521de28a870c8faf1fa43eb47d190ee1f425cbc26b172d324e2a681949923179c1144c8f83ea0b5a422c6d705ad1fee0fb81948ebf046c001875f0f2d0fb61f686330ff621a44224c8d8a2a121a275c4eb09ce1c1a645c41b083a089a644c27d06223212643c27d190b1b5c0fc82d69907104420d86769903183c2b44c7f8dae175c2ee87050d060b5a63ec5bd0cf51d063a0863d0ce531ee35a8aca98af183c423c1b30ad1123e310866689131224340848e8f03211c3c04bcb8822113216dc63d1796315a16ac2db0d120b5263cc4a90962236a63bc4eb09da0b62637c983131e146c4c0436786ce31ba63ac63d0cf131ce02980a88c0718e4301867698e316f42b44c6f8cf219ec20d85d7080131b631086f08e1713a4273848686cf0e1c1c483da86cb0d941b3808a82bf03bc0af47098e1619f43844c6b885a109c33c4c69886e19a2633c0ef091531962a48c5698c703bc28a848a98c315242a5865098bf17840ff4c5d8372158a62dc1a303ea088262cc1f503291c4638886f28eeb215c3ba4c578d5e18f42c14be18d0e0e2c37584e917c131563c4881390ee204c23e4c53950e0de2628c2f71355313e3498a56989b070c1504c4b986a2a6654c8378989309dc1858296988f0434547837e988b178433a4c438d26296242ec379065e263a3b5c729086e1af43b5885c8f271e4c5224c41865e0dd461fca99186930f607a80f1151930ee0778515092130e634f8a58986f1a7c4a84c3581f20a7a619c5c10ac91ee61d6857684bf097c3dc8076986312d46054c2f857a295a3c6c85f0f1930b61978c08950b1b2450886cb13ae2e2c5428a20985729d452b4c298b6a1b1a3c9c69514ad1db63b687929837096460d4c278d4629123bec77d00ed309625b82591831308e351895098431a6452b4c1f8d2a291253ac69912a11dbe3b780f914e930762d986c698371cac56b4c198e5a05bc56b4c1783da29ea60ac1bd052d2e2e3648b8b18271a5c52b4c0f8b4a158a5c5c6c90d4229144eb8a11171617046074c1195c614ea607c6150d0a10542b04c0d8e8a28ea605c4370a7530261738c068ffb1ff41f64c0782ce0de2602c1e1052d300e3528950980312ac0ba810a872b129c1ca845e97ff16fc3634bfd8b86158a5fdc5ab0ac52fe6137867a97ef18542b147ff8746159a3b1c3ed0ec61ffa5fac6bd0216218c3c8c8310f2129fe2a58a7e97e70e842b24a8f951e1e325f8c31303f208a25ecc5490b562f625f7c4b90d7905fe35485b302fd2fb601b803905412b9e1798ae697d31bac20a8b8a97cf21dc4094be1883617742004acf816613b409441538d321a544758903036e2f84482869512061a5c47e8acf073a23dc2cc869911d6221c47a83a502a61a4c485850108e2240414b84b3062e1af439688f0959f1a5c47e869512061a4c485869911d623ec47a888717ce159c33f8685159d2f9e34b88fd0d2a240c349890b11f6)) (q (ReplayFast.packedGroup 6 0x157c6c1c9850d46360615e893298531aa46144c6f86722a322afcd8112661a7c4c684f912fa361c1d18ca70a963604499869f131a360c449898b15b6224c4c58d8112661a7c4c685011b0e14342af897d0746329c499869f131a1b2c6c1839d12f223bc235819713061a7c4c68c6f0e1e1d1c3a18973131205bc17a81b3122609646c48b6298df260c34f898d160a1b1c37589870d4e1aac1708c6f1302126c1d6847910321f141458d8981920b144644d879b0224cc34f898d1126262c27c8d831b0a17042b04d8589f225f42a58d789b0725f43028615194d360644982bd131535f62a485889af703bc28a89b291271a4c4c6850d0d3224cc34a89850d2626344778d7b12e6224c170831f122635f427c81b712fa1ba428485670a96329a6bec39d074625e40db8c9b036e25f46c08259131235d42a58d7c9b0314046bf8982993725e42d08c9b131215246ba4d7f89663062449c1b712fa224c6b886050c2a35f627c8ca69af71a6415a89329af314246534d77897a11ca6bac5bd16cd35ce26884729ae30a5c346827b04f2159c1d283869adf0ce40b283789adb0bdc17489329ad71e8c3f14d698d5612fc5594c9d819a2d8c1bf801f193906461218190991f0a0c6474bd7850a048416c4191832207fa138c27117ad359e3a786c70b5a17141db4d658e3e34b26b1c33b053d358635584c50a4a121c244868708ae2e8c15981590201357e3ee87e10fc62a743c687a30ae6043c1df86669abb1e44417810b18c614d26adc1fb0329356607b80f31519355e3e782a29aab0e742b28d538d1611ca56fc6ef15be197a6a8c51b0ddd353e35584c50d8d35360de8c809a9715345554d4999460a82581cb030a61035e18e80d7052d351e13d827910bd2bde3348661087610cc57b4d45868a2e6c55e8c34868724ec2d9894886830d0c1a0876488b3116413d86909a8715245554147828e052c29a4145866605141bc4d4181c2035c4214145828a0b32698c0f51a6134fe31c86d10e05275644288f315e90bb617482ed126918be31786f0917b22f44ea8af49a7b12e44ee4d3b883e108c2984bed84f6215a447cbed111d22ae4fd89c111562bd269cc4550d2134de0b38c1a976b1ad45da4d358a9a159a699c5bb074d058e0b183789a630d0c14f4d2f941a0054005801310d134b60ba8378910f27c44434cc79a4e331a695ccc10c222692694c6130c363492693c60b0c2a349650280150016004c00b4cc7947e27f430880150016331a691c94b0c16251a687c6131a1d3486494860b1249347e36586cd198534760ba8ad69a370b9c68cc16f06f1345e01b80350219345618b832111e1344e20f84250ccd1016202845e9a230c7c19088e89a1f185c51f4d0d95aa1af2685c38b071a1a42684c41f084614e2683ca0f0e6e265a4fbc9f70e92280a682cd0513561ccc4d24d058e6e1d2c52943498a3e0d22681c3470c561bc2680c6210b091eb619783790fba2a5c3e88ad106ba0a7416582cd19fe1bcc37880f101ea08ec0c384e30236072c3d6879899ff0cd46664cd382d210dc6694cfd89aa2ffa67dc6270ddd33e629c86570de933de077810a86930d243794cf5873616a42b04cf3808a043a443c00b110d33c619a8c08998326646604cad801632b2677c6a70d5a25c2676c6150c0a330a675c3351735330e49f8cc299d3175c3254ce782ea059c4804ce592be0054005801310ad30062558c0108f6338e5f3878899a7334c3334ce18a92169c2b14cdf802200240754cdd9736258a125c5830b12092c3264cdb8c42198266cc33506ee335e43a8ccc99ab10e42188cc899a7214c417853a99a315243c387a30cd2199c2f386210ac2160c1c78ccf87560f12666c6270de1332e3b287ef076132be2648bfe994f002c65747b38016329a0f8c0770f021ecc3cc81f102360b42664c5190a3e2bd2659c00b1965331e0098820998b1d1c39889aa99870054009800b109d330600a80130016214265fcabd0de132f607080d710bd32ee26486c699731a14381478f8f0e1e3a65bc43315e9000e00187b303e132d63548c1c9967004c00a881699631a2c2434caf802a004c4bb4cad802a004c4114887802a221a655c81f0a4132a628a8706994f0054009885e994b1d1c3a2899e901b2034413845f0a760e3c21783e299471f343fb847c994309643344c9f993e23a417288ee993f0b9c17c8912993b2a3c0874c858d521d0c5d8c5ad0d8d2d3e07781c302fd2d2e35786430b0526f60b78132914f26f44fb88a715192ad612a85e915e92ab6321854f0bc9275e0fa88450029274e1428c850025273e1428c770a16048400986d705b126fe4df89f89397276c25989f8938f21bc25b88669387298451184a511b526fe24e89f4937726ec55a88d09377128425c88d8936f26dc46d84b913c126de25b84b311a126ce244848b0d6a0eda4d8c54b0d2126be142828307f5264e36c88a105b1013e02780a892b31a0c5a54939850a2c1a07ec28508a603f409280bc922f047c16a48cf89da1b6446788f585060b72467c6d907f6228414282dc8b0f161c33f858a9143049c1fd489d93e207d40fc800b110f004c421402b805601aa1adc31106b51dae259876a802f22cc00b486f915221ba434c8bb10d1219e441886690bf22dc42f48579122215a428c89510a1213e446884e9087) (ReplayFast.packedGroup 6 0x35f2751c0e310bd0f4e24883d309153a862848cc29d3f170c2b04e9d873a3a6e2e18bd097432e844a64e99874a159c2a584f90a12002a6bec5ab1af93a5e30286ea9d2b17dc5214e938d462892748c1b9074a15a26cac5490b06092c1fa85d71b290ed602183b49d1f1a844a04e8d81c6213a745c82f1b6d3a2628d8db69d0f0a1405b4e858d46259a6c2c5970c4e3612407c169101e032c1ca4e838aa2073c2c24e818d3e24d273fcaa10db935e61d68d789cfb0e3c2b24e7b887205dc29d4e79887214e23dcc5930f710e5e1c9839714f539de28d84789ceb2ef42484e738d921c1c381824d0c960fd41ff85d70dd60c842884e4f87ea393a738c6a3126139be1d680f91b0e15ca736c4b5086e1c8c7314e6b8e0605742954e69834a06d41c5486d82de21b2733c121127139965ef854b0a1613ec00543a988e610541d44e6382d221b629d886d0db9014602883a107b93986352894a9cbf10bc02283dc9cbb2df44a04e5b8d4a285272cc69f11c9395e59388c48c630cf431886f09cab1a7c4624e5388261132728c82b14c9393e1ff85109c9b285c34d8a1e9c971b3c13b830f05b12d9e0db8b669c9328e43a18a349c8f29443988a529c8b287c3a18a1a9c87267412c89209c8324b4398892e9c7f266c12c891e8ea3268412c89248e8f38fc3a8874714a138fe4d28743135138f634f896e9c5338a44b74e3b8d3e1a6c4a34e3993361d1c50f4e37848a07fa71acac7104d38ce2ee81fe9c631a944984e2f84f62142715ce2b1c5a285424f8a129c5b12ac24c8a229c57235c46d849511b138a634d89669c4f1c7c5cd498b861e0c5c4c58335134d2fa63058be90dd61a142b34e25819a01240874e2384fe0e22710c7270e5e2942069c0d30192235a70fca391c3b1a7c4a24e1b928e1a6c4a74e1986020bd44d44e178d3626a270ac5490372069c1c485889c271a944a24e118d362962707c69b12152eb613b8bac995b23ec6564d85875a126c28d8d8499b31c7466c4e0d9412181430a87b29c17282430886010f65382636786d91a5d092612282490329381e30b8aea9a731b4c3588d38898f1004009801507160e2441d85250d62124424384c70201380e00a8e029c0b004c00580e89c07004c0058401050e342a700c31d0f0937fe28c85349bfb10dc29847c18f82244a3d5c7ab0ec92d7e39986af16bd37ee2d28b749a8716946a14df98c6e153c2c241d783ae0f726fbc5490c1e06cc2b14df58c021baa632c5a518c937ce292873f0e0537c631e86af0e06057438240958132025429c4def82ea1c9c1bf4bdb8e262f6a6d0c4c50e7635846f685b51b4137b6353873b0d8d37ae3b6810c9bd321d46b24ab584ba17d455a4de7875a11fa6f2c7c71869378e5f3847e9a9303e425183ad1a913786292848709121a1c22b810102b21c1a6efc27904f625da6eec76d1101376e3798b010a69376625f86ab1ad22b846ebc15b09ce14b26e5c0f91b9537563a78d4e9ba703bc4d94dd1818a033c3ae4cbf8b12160c0e18621197e0a725d8c6a91761373e1bb837f1ade0cdc0bb8af49b9b147428b8af49b970eb423e4b93899e2e4a6e4cbe708f1371e315862515e91c4656887109b8b10dc2cb8bb69b8706c4033822b044217741014dc182d214d22c5c5b50b1536fe2c786270ae525d62e289749b7b0bec1bb4d879b0e11fa6ddc2bd1ad936e620a83a69b6f10dc29c4db5891a121c0ad80b1020136ce66b837c9b632b446664daf8cae1bc26d6cae30a7136ae1dc84c9076d36566708d950ac1369630b8da49b530cec14e4da7878a15cc54e87f29b4b06cc67047d9867a09541be43058efa1f641824da38a9e1a426d0c5cb076d367e1cf8bce996f10ec65b4d9d8b72158420782418cf619c412086509b37171465d4c618cf619c41208c609b33127c6b28ac70fb9365e2b184151b2b00c41d34837906e199a6c9caef06f9364638187050a2a0cb429c8ae306f9363e2f98660983b1aa42678c1c906f20dc2b94d858ae6360e41e8d798fee11e25dbc71b176d34de36586ea99771aac65d47c19a6e18243e04d378dd61b2c3e04c9b993e34da56bc47b19c6042a4bac4d50d8d157e3a28d4e816f157c05b898b0d261a5434b8699131a26144bf8933036e039406f80db01ce23bc46489770a9a35d44c482b512e6059c395897516de15944898c9f073a09644bc8c9b09722b5a4bac0b713161a544c28699126606dc349898d0abe1a5c4bf80db01ce25dc2a68d7513120ad44b9872b01be232407288ef02ce060405f897512f616342e185ab12f2261c25c8bf50d7a21644328a9d0eda043c025804918aa0aa44a94c5594d230f205bc0b70b82360a05bcd83057a24cc34f86a5131a25fc6c280b69673315408547c192fa13e46bc40b7857a24cc352897f0d3e263416189730566254c16288c90abe02fc4be8bdf1b1e065c0d981a712262bf44bb828b016e02d406c87c111de0c943f081671b22263c19d8b3906f226243878d8a9b231a9c36486909b1f0af449986a512fe1a7c4c682c312e60acc4a9855f0ac615946ba861708de26244898afd16722e1c4c74b3984b20cec38e8ae7156e070c31086271672261a6c0c1690215157e2af897f0d2e1a946c0898a9b1b2b445cd4d8b8c161bac5f486850ac1362620a85689b0f1fdc41e48938e621c122afc8931316))) (q (q (ReplayFast.packedGroup 6 0x1b1a0cac1cd0aae194c35183010d9e0a0c3488315057a004449f89510e623bc428686eb17c2187427e81950bae116c0f0870309023afa124c4490151073615e894f069e283403482bd129e092418389a915b60c041a88a59125a09641418653001215340d385c10d22158c2b284170c3e0734387872f1d7e28e423184d5074d073618389a9034e356c0e6896f03860b845e0832d15352f0615e894f034e15342e085630bae0ffc14186911d861c34382811f0e7614ac22786a5143d2b6e49682590ca61c743518a430a9a069c2e085630aca105c30f8d5b03860734573896e84930af44a782490a9a0d3e3518a4284930af44a78a0d00d224b4141865315b6290c0d385c10ac6159420b861f03f6211447a8d5b065a092408f81c3039a25bc16189a906d6096417986ed053a2a5c16287dd06ee0d3c352870f1472287c5cfc4cd1d7d2b6e15e86a3129d19160d38ada8907194c2a88b970d52073c2da8e150b0a162416182bd05660b14322892d1352253c4b788e504b20bcc5cf828309061a425cfc62106a21c7477944838756188424186c70e1e2e7c51c8ded1de629625cfc17506fe1f745f38a6b0d4a28b42278a1e8907120c1da86a5099e287a322c6a90aa20a0c00780090d9e0c5434886450e623bc43218be1119e0052322c3150d9e0a0c5e08644970b135426283b48d0f1a944a746458aa20a0c34384e90a1e00540fd88f50bca191416b811f06d501a65c2831103ea01a40d1841b04512e16188800f00122e7c0fa8069002a2e1447a4c59952e0a8a2d9c4d50b660f8a4ebca9715a2358c10fcc630de501a60078009173e0c44034821f13ad2e5e0e78c58970b047c0078b9718b51ffe0d586190ffd0d3e710834f06f90d6e3038ef6869f05d41bb8b851189087e0fa800f00122e7c188828300d2018c00a834f174e154c47a86d702aa0d6c1b58249049a087c2f24ef78c32005277ac94b199a252266eccdd12c9038e1cf80e308e52d8e064816716c53bce19d8ab69de31cc43648eef88361baa776c9710e762592775ca57146e1cfc5274ee9868a0a72579c3f515e53b9e27c850919c91efe3df828a973f0c4409186d9135e2e7a772c5c3074d3b8e2dc8569169a19ec363840f07ae112a33cc69912d9104e33c84130ce53b8612282209dbf3b444b74edd83f623d276dc5ff0c7219da63ac5a518e93b6634c89309daf06b414b4ed580ce08aa5f6c27917d934ce2b38563082a34ca47ac6d711e93b4e2ff85629da31a7c4984ecf83e60882422c5dd10891c466b287110fb93b3630685ff1a5d1f1e3e3829e9d970cb419787070daa02da62cc2830aa2068c62c4ec78b8e3b1a764c44f156636d40ad83a9000e0402763c6ab0d8d34060e18d009d8b171c3634ec38dae177416f4ec18d16158275fc3010d8d36766a985609b2b1aa46ca4d678c1a367264dc20519351e3e025878e90db1c9c43648999132359a4c9c00d1325356e2a98d5a9d7b1b5436886d3194d39be02080430b0d3856214842d0b0d36be38d8dae9abf165c6af4e098e36333257bcd1315ed1eb638e87ac99f31c6c67c4d998a36366264dc12d1935334e2578cd28f1f12d43c7439787060e5a6fdc4a31cdd33562118cd49b8f10946e34cb7883e32da6e6c4231b99356601b8d589993108c664480f895e203a436c2fd10d9370e0048dc2917b283c45e49d591f227524ebc28313ad372e2d58e14892f125c6e547d98e3a1f6216dc6af05b5359e0218d669ac31cec6b049bd85fa26f264ac6071929264e36c899280a3170c0284df38d6237ca607c549181d25d63a789748b171aa42c54d5b8506356a06bc27b01ad33d62a48cf499d71c7c6754cff8e3a33fa6a0c60b1bf534a60728d409a4f18246944d218c0a349a687cd0f1a4132be3558cae955b1b445564b4b8a9e2d2a659c91d1965329e4be8ca68f6728243d940fd81aa03f26efc6d71c1136ae13b8dde8833010c6d5402b883200aa44cc04311310ee602183b8876f010c1db4c9583563252755ca1100163aaa75dc3171b150c06353830114423ae615e8c029d6f37940854eb58e862cb23c7c43902e60f1c3c7810c86031a9c1808a45057a308a180c30103720c041d2867f1865384633f85bf168933be0fc82dc986f0e74239430186021a9c61b850d14b130de35382bd186d0c0667786a7057a254448683011c2228ec3558a2f0d52293433f82c511ce03e40b480c916723ad44f681970b962d146134eb58d4e25443558a2f19de0b1414588e70f861e447574eb38c121baa758c7230db93abe07c849f1b012a6621b859707891b0654c829c8d7f2a3c08543018d4e284433e868105c20c044a88eaf1036036c15c86c10d7e11cc4d5841505fa0be452c892f0dd613e4304801286030b84353867d05ea0c0417f8a59125e3314375860909f214247554eaf85c21a9c33e8683057226ac17e82e705f2296405b892f03ea0b7416b8b7302aa2b3a756c4f509fe0052708cead0d4e29142808e109cff17dc73f4ead899a1a9c48688bf11321aac51786a9149a33bc33f85c1058626ac15e82c512a2239c07c80c902ce2ce44f6839d168a077c1ef4b39875a128c59c4eab94220054009881a9c6f28742278a2a89df0574277852c9327049c1428011000e0ffc4c98e3705b9204e1d688129d531a7c52a4ea78502217a752c1d10d6e) (ReplayFast.packedGroup 6 0x1fc5f44a0980fe3812263c07f098d280603f8e0293fb01fc73249f980fe362a138c07f04e1002e03f800a802701fc00949cf80fe273a4e9c07f13a5005603f801486cb01fc1b249f580fe2e9a139c07f04e527c603f8a7e811701fc04542ed816e0b8c17689a8913f190c2a781f9113e16124edcbbd0915272e70c890b05ee23c24cccc5114b125f603f8c770026002c2008d0a92bf01fc64389d30016342a49fc50d07ee07e4474491d8a2a1bd2322c645125523ee22a8e0c91ab3a2c3e148138216318c6db480389f21f3e28487b28ea312ac25789e08c9f1b2c36687b28c8b141427b87b30b171b2c75944838b723752240c70f0e3a3b1c528446387fe13e4213442d92de258428688ec8853092450e4427943e242c28584fb1a5d0fde28684f90a1232b20e6c33503990fbe17b82f5049329540f3c50d1211075e52485c7148d0736171837880ff073450486450492073450483f713f21ca403f88d503ae079c4ed41d7839a28240eb83ee80ff075c0e68a0900fe0fbe3a88ada80ff073450483f707de27d46118a010b2a27e4394807f13961af21f7c1d7039a28241fb89f90e5201fc24e869513fa1d441f741d7839a28241fb89f90e5201fc24981d711aa13441f7c9db060f168435e41d7839a28241fb89f90e5201fc0eb89f5097a276c2d08bee83af041424981cd14120fdc4fc872900fe11d426e81d70d79092612485011419079e0e68a0907ee168403f8bee839b092450681cd13f20c1c28089f0839b193c2138a010906257c1f7849f01f20b0c0e684271402120c214842d0b16070c1f781e70857146c3e7442787de0b0c4cc81cd07ee10a42138d8513b6172c21588d502ea118c24f89f1099e0f84159804512be03e419d810d1bba2f1a231c3f7039a0b0c4cc83ef1b0a276c21588d508c60acc4af44638a360cec64b8abb178d10ae2e584d716610fbe1f789f487f3118c1be43ef885210ac6b489f1060f0af4352893e83cf257c0e68da9133101fe03f8a09039a218c4178859152e0fdc214842b05660b14161895f11aa26646b1871d067630d407789f50912132424984c513b627e40ba81e6840703e440941e798160fda0e6c249141a2844364830683171cac52e408980422aba043c32f06ed01fe34c893f039a21945438645049228341fb89990e560fbc286850111f627e40b7818b00fe377c187808680ff23ec1248a0d07ee022403f83f907de25f417381e7049e096448e831f035e2a94111806b0012080a0c5c249141a143447d89990a0227e41fb872b0dca062c4be8d1b085610b419683351005079e1fb872b049228345ac837b0902257a0c5c249141a1b84374850d11f6266428089f902de0fdc043c087123a062c12c82f91721021e04381af1892079c56781f51781075e1fb85950b3628040eb89fc953705d460d4a5b85e6296a502c17704ba0dfa240c32d066a120450849bf99ee122200fc01f155d1d4621484270b861d420ebc5ab1c2a10a4213839d03ae2f9244fc1d90441120e0e885b51c291206215842d0d921acc38644639ad6199a1fbc3f7140a171c23189fd07ee120c5028427085a19c43a1869b1419118e1fb8481140a0fdc2168427090616e4338874315350fde504869513fa120c5028427085a0fdc2de867087ef120c504869513fa281444f8d71181e28041f783f707f21a6449f8693141a0c84656830f12fa118c4cc869713e21c3c3998749142227e419a8d1b0fc22b542de8569169a0e744df89db0b321af26b8ca090d3224fc34a81b713f9227e5048699127e1a544fe869713e2120c502889f0b7a06dc6b884710ad13bee0db8d7488c7282434a89fd0d262834502874b08c526fe4fc84290856124c4df84a9156627c277cc1af18913bde0d782229d870cbc68d4d1985ea34620c5c2770112021c1fc82d705b207fc567818b052d3a3e0de8c489bc306c476a4d5b836231ae013822a98b707143ae4c23885210ac35a84c115652f863588de097830c2c13b8089010e0b7416a86d505520daa598c05516612b6e34a89fc95371a7c50648f58fd6094412b877c90071c245084751873a0f6a327c2c511a918760b38c4089070fdc1fc84830c3a331a322c69713e1187634a8a09057a1a8c49f4483941a0926124869f09030af449f44638b7a09bc63542498d2628220f3c277052e036c0738802839b0ad434c893e8273073409c81e6827b143c09e41e7857a0b0c49a86a31342112430a860509fa330209cc1cd090604e437686cf062a0af4141865303ce143c2248463027a154c0fd85e504920b5a231c93f0d4627f2224c54d0c89079e0f38a010c4e1b3c18a82bd127e0fdc044808707f20fbc38e86ed06da0acc672836b0676323c48e825905e62ada124c24d0c9d079e287813d00d20af4302850d0566079c38e836d124a1d444a38a3d12ce0bcc3138ef283cf1a8c74741958d46251209ec4fd002904e60e686cf0506194c180830700d2065409c8a450a9a069c2e086910ac6185430284e9002904e6367830706020c54141800f00221cc4778850d0dd6141c27e80150aa607ec42285d711ea1a445d38703027204f422d84810d8e172c0f281e704910c1e180842d085628443988702832b155c18081cd062a1b3c15e82830ca6004461187311de21434375861d09fa154c2eb8691032a1c0c22d848103b6)) (q (ReplayFast.packedGroup 6 0x3282277c6cf091a12243478bbd09de3c2a80ecdb90ad12d9e2a48b66a037152c3028562a0330edc24450178c4e1bd20b2c51f02c901de1be853b046a01da80ac17706fa027c29d4b11a0162c44809c2bb1281404612c8c0b15c60dea588d00b0d2e2c42807c90f200a23aa5d3c1b31e3e1b2c2a58ba71aea1d62806c42508461bd2805c6a520131a6450e500783662d32767c2631d9d40160b7900385f20de2800ca9706bd3ffe34f89a89baf1aac239839d076e35a46eb848c9ffb0a143484ffb8a36126c6fe421f952e2b4410f829e82ab0b5c0aa82dc9ff31f745688cdc93af0cec4eb4ff58aa23fd27fbc5bf17713fd61418ac89fe705bc17e83789edb1c7c7b64ff1952e2b4414f8d7b9af61bca7f7c35f16ad029e05386729fdb24b417489129fd701f41b54fe989f23bfa7f3c2890d3e3e4452a43a1874215a27f2c42b053d3f8e38f8cd71a353f866e386f0969f358c5a78da8894f129c605415582aa04a2576c74315d92a7e1428a9e9fbf17c44a34fdd9dde1bac27e8601110d36be6d7890f12963f4475a4fd3929232144a54daf86420c8c4874cef8e86143c37584fd0c02330a5bfc285024233bc00941bf89fa143c03381bf17e2002a3ddc7431fa509860338bf080ef027c03b8daf0f7609820d4c1a916fd125628d84949fb705dc12b837c98cf1a0c6334fd9835a070442f4c678d1e319c14f4fd7835a07044184fd5813214ea78bc4f91e2d3f4e2dc89f896df16a42a48b6e806f00dc01c82a29fa3143c68f4fcf84ee2b227e6c6171e753f2e18f8c1492a70cec19a89529f9325b434b89609ceb115c73a80bc9ecb115c7b24fc780ce351a1d4c3a9006211ca3c3c78710c13f1634a8a169f872d4450e4fc18d2e286a5a9cb530d421a5450e4fbf8d2a293a5a9cb5314813ef63518a309d533aa44a64fbb80aa3ee61ce85c307bd3ede62e83a70ac13ed606e885e9b0f2d545ae4495892a2b623dcc7b909360eb46c34fb38626243a5c8c4f91721116e279845a9f631a5c50c4faf926633ac4a14f7b85ce3dea7d6c39d0b760f6a7d5c3f711f93ea6217853a9f4f09ac0454fa58d4a250a7d1c2e705c623aa7d0c5c116f13e7e0db8f9d8d2a28c27cdc69d14a93e6634d8a549f2f1a5451e4f958d263e4e34a8a429f231a4c7c7c699129d3e3634c89409f171a644a14f898d26242a7c3c45d0d2e2d727c2c71f0de218c43168cc89e771b3c79d4f839456134c5094e77870a39dc4dc4f81920a0eb447b4f7f8c22330a7bec6171a693dee17589329ef30be44754f7785ea23a273cc699126905b60b68e78999710846654f7595a2389c4dc4f71882a3dc2230c4f90a1211846d186910802002c00a801307193dce033884296f72dec4a782fb121d2bf657e893305ca243a0b2c1650a6935b66b682ed129d3dc66a0860b074e00c46074f6f8d9e1baa6fec71b1bf936562d38d949edb346c43a8cea9ed706940da885e93b70a0422b80ff13b602f27b4c4fb0a16330a6d1c6cb1b453d9e06d80e71a153d9609080bc9ec714247a24f6186322c827afc2e116421bac302891119ca0bfc4764f45801600547a24f5d8da21b4c00a4f5b8e421cac528495f8802257a70cc7331c313d663038566979f0e945e74f578da6149c3864f558daa2f5a7a9c3a5037e159a7a8c703090a160a7a7c60d0bfe1eca7a6c6d30a4e1c0a053c0a708953d2e78f89089e9306e40d3885e96db06cc5b64f478c32181c3d94f458026219a7a1c33704aa0dda7a0c5b91d7d3cfe39c873b14693cf60058013002a2082556c1f915593cee18986ea898f002c26348938d92224a546c1ed15193ce63388f37814e19ca79ac4ff0f653866632860b1a820ed41e58e189e67185c2b34f318ace186430384f50f653cbe4d88efe9e5b2b8c1bf4f2b8b6a172c1db436789ea0d9a794c6c90e6a1c0a69ec4b11a793c9e2d083c4948f13d45234f258e4a293a751c0d91d453c8e30487b285db0a2417642eb85d60bd417188ee9e43266c171897e99cb13f42878ce485d725cc17588f09e3f13f478ec50f0f653c6e30285669e3336d42394f118b5615245ef8f110d213c5e2848f029e2b3c4c51f859f13cd3c4e2d0859b13c53c460e88e231af93c3e22e83f7084d3c363698eff0ac930ee61d8db68f9f121c5a585270f9d3c2e18a82d89e13142427c8eaa9e0f115c3484e238502388a523c4ff0976291c005801307122aca261c4c30a8d3c160058013002a20ea781c013001600544374f01870e159277fc3a5074610040098015070d3bf60098015001620c2764c48914553b1e2a686909d770e8c30c85689d5b13e47064ea78a1213e431c87b29d3313ec28587b29d173bbc27c87b29be718f46f94e658e6a1cfc5284e198c7a16bc3384e158daa09f43484e0584fe3a9a695c9a50c0234aa701c4510f65377601f8043091936b650a850711f9362e3048d7189fa221a605c72f181533de2a481b30ac9303667b8c0d14b133de398873b147131463938378984709645f4c1750e5e0dfa5e0c63d0b092e9e1918b2097231424660418f88d615a42b0818f0d1a152c00984010016342a5acc1751b5a0de2598c44f1d921232232c68b08ca159a56dc5cd196d2aee142886894ff179c2b1413d8b6a353a03fc07f027901a603f806894bb01fc75d435b80fe0d6a523c07f1d59284603f8e98941b) (ReplayFast.packedGroup 6 0x1c7c0b2900d00ed1036722871f02ea1ddc25583051cf620cc414882d150e2a046b2837d0d2e0e54495820f04223f6c6ed8ba708620e442064e7b8e3e39140ba877709560c1429a853b1cf610c434b8ba7939a3e145248b671f850e565d381af04da184c520822b072a019c05f8d47052d3c761288cd509fa173478e4f738c1616f433a48078e3e059403b462f887a201c40287eb0c5e1dea679c54b1e3d1dde34b88b4860b391409189451b0e0c14423849585c205d438f8cf311d61ddc4a584951dab2b8c1bc4777819605d4255865306f21f7c3f087e50f362a043c6882f026e1ddc22f4cf385c205d40968315016e33cc76a894a99e702dc0ba84ab0e3e24f4445874306f20acc3ee87e512622a5c3e88ad1105e34c41ae8ee901e21bc47d78dff059a08ec6cd811b12761e6473d8780860b361c0918305108f0cec1a14305824625147228d8719f2252c255871f060a23ac0658495106620a45438a81201e117c1c78b79101b170430b8846892b032c0ba84ab0e3e37fc24a81650a7629946058943087624ec26485cb1ee21e24679880c860b048c4a28e451b0e33e41824ed58f5a0d0e1598930860b04b44a5817509561c7c49e888b0db63dcc413883315a22a1c1be824f04b209744878ed507760d0c16483051fa3147c6ed4ed596f2407430b81b31da93dce0ba84ab0e3e24dc4458dff02ca14d429d8a651816145428d843b1276250c2e584c905661aac4988f710fba0df465882591102243c3508add053e251c077904a9ee31c7c49b888b15a23f82182c1750e3e35941be87d904b20c1267cc7bb16f11dde011877699631c7c1be825d19f132660108776988b180462243439276252c38f80b71f5e0cd466686ab09921bc477a86f3068618841d98c990a2a32c2677cfd119dd276e35c89da9c8b048c40580fd1c4f0af4462480b81fa2c6a091c123166d1dde255845f0a76043c04c8405078210f402687771015364e2e0901a969f1bc481c86f28247048c5be41cd808a07a2091d00b01fa1b6c35288d7142a05d438f81231c8a286c5a780b7066a07343ee87e515a220bc5cd86f1142618843558b5b0b72182c363867109263ea25a7ca150e3e0a2427788fd0b8e0acc4b0833b1a321f745bc8ad11c4e1bc43058a130c4219c42088cbb014d13be36783151fb9048e3528a150e3e03f446b81750512402c09184ef016e07343ee8ad119fe28645a783251b4a2de25a7ca1511ae05d4170812d208113be18a84ee82471a9407e900b0246285446b84efa08a23f438f82891a321f7456884ef16f233346d28a1889df1c7c14488fd1a321f745688a9705ea05d471f82b32079048e352900b207e13bc196833b066a258409180b689df04b43528a1501fa235c0ba900b09de02dc790904089df1a9450a80fd11ae3dc44b084ef1c56284c44ec0f91fc913be07e900b0d4a40fc7b889610a1e235c277824f00d21b3c27e889d16fe3dca277c6ab142a1c7c0ba837d1b261f743f280ef152e2a74568882f209227742e58b4f09922864277862707561bd46df8515142e412e245868b16d941260ba9047896a302a81fc6a5201640fc822c33b20870acc4b0504185661eb44b0503f81fa1a9446b8289123e0bcc50a8c230fba2b4454b8e3f0e3e05d48058f71207b258461a86c11426070c3558b79156e33343108acb14313dc6159900a9e173dc46a0495f9dde257a644c60903f2088a4afcc770a21048e367850f00d21ab413e8c891e16048c4af503b8e3e3f8267cc71f06fa3f8428f8cf8a073147c6e350378a1e13f47a24de38a96158a6e7c1d303d101de03b86f0913b143c27e8887113a18241134c798a321bca610c4b718f2235a47acd6f11ea373a07ec0fd18420aec4a84c21858a30826d4cd6f01f614746f187dc81bb03745844bcd8b6a2f32610c0fd18412f5619d8a9715a22f546d440fd81fa40dc15d8944a06f0b1407e90358d3228da80ec5c10c2e06cc80e4f1b8a963c6a549c697146d03f615d80fd152624d2819c69313512c462d5856495270b1407e8b3c8fcf182418981f917e2088c135806a81fb0aec16280fd174203f47f346799fce2e8207ec2c5057603f22cfc9091526054a07ec2b1162219e481980fd0e3e24c44a6888d067640dc475816f0fce0de44a187dd0fc2113c54b8ad115aa167c49d8d9f0d2a251c1ce8b091d3e3fae27c8cec8b3f113c19d871f09661af42cf85a10b32251c4a589490de635042a483a30d6a145468f8c670d2103f615d82e1111a14344758f7b05f2243c27c8509198618240fc8f3b0eb209b41138223034606c41fe806b01fa3fac4e95033a0722c4433c84c10562124c819903502de146c19d871f1bb51f9e19d871f0fce0de281cc679206e0aec47550378a1a2c4281ac2bb128540ce15d8930a0631a544b34b678b622d9a33cc2c50cf13e0e16580b69d5b25a44b589631b0a256a33ccf830cf20cec38f8b111d5a1a64515901f03cd3ab619d871f089e143434c88b7121234643ee8a9715a2358c07786a30de6087c52085150cfe26cc1ce8ead1d3d3e0e33c86db1622117426086991f0610a4817c71f0676407a33cc2b10cf140b65de82dea0571a74814c2bd129d409e3498908a04b1a74811c69714a92c461628b10a0430b844cd8315064602dc71f8cd8a03f34643ee8ad11c4d32862ce85f3086e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f422e81230132231425581750d3a253c03b8847092a33e44a5800104161f743f2882f0e3e29946ff823502c9000604c86ed06da117409180fd0d3a253c4628077108e125467c894b127a24dc4458001095605d400f400181321bb41b6845d0246243c03b80fd118a1a744a78847092a33e44a5813f127a24dc4458183016e031425581750e3e08d408d87dd0fca1f44568882f0001046e255871f02ea376c28c851f046a03143ec877d0f2a374408d818505a21f543e9882f10f2201a0c1c69d0dda0db422e81230132253c03b80fd118a211c24a8cf9129604fc475850f095605d40cb871f046a060c3ee87e5105e37fc532816582ca3dc20c1c8eb118a05d44a7871f06fa093c64484fd198504fe2558175127a24dc44580cb003f084c00f40998d3a084415e8099204607c434b8077032e04fc376836d0d3a084415e809920460a5c13b82a90e3e05d43bb84ab139a351c4b680b7003210342e78909073224ac10582e50fba1f9454b87d1105e0a7c14e82cd1bfe060c1e0c0f10ebd0e6610780670eb21b94136822a827f1a7410882bd0132408c34b813f0c5e0c8405b840d081104fe1e080bf0dda0db403b869d04220af404c9023032e242409f892b041612ac0ba871f0731082e0ba871f1aca082c1be413f841e1d64309826d027e08aa1e0c0bf01321c7c0ba821109561a5c1e0824f07320df21e0c099095605d410880bf04260db437680fd00ee1a7415e840d078204b422e90230eee065c4e68a07016e24ac33a8613003e293a33ac2a91ab608ac11180eb083a01ac0f980b300f60dac72541f1863e0c8434b892b0782102204cc2bd0dda0db4405401f8e3e12ac0ba823501321f643bd87711bb6146400f8827106620a4568876d15021bc408781f108bd007e0ba871f095608d404c87d9094e299465888810eda007c087462f861e0c2c186892d0782242a108c2bd06760842315c2a912dd148665e8908886b24ac290890880ef1bb41b6845d024601dc81584348b9f34c455e83488b17183c33d452180d232f221ac077204910c63cd878a88173ea433b43958a421fe43d74305991610746418247154901de1ca8076819f1afc1be407795260c147228077061e102c05b80cf081b032c19a817509561c7c1cc8c08819f0c8444288f311f20c3c05b833505c205d4255871f06f21f743f28a970fa22b4441783490de237fc15988ed06ba3ba407882cb059a08ec0c3811b0f2e1e643b08781019e0e42205c30500ee3914190830f08120c7c59783c1066a02da1e0c0cb02ea12ac38f83c088131a5c4844405886e203a1e0d00507330e4404cc7e5105e05d4255871f042602621cac2bd060901de18282bd00ed0e463f087e50f1a20bc7ea810e846b097421d8c1106f907c61c180211b8e0e4402640018de2376c28f8519084618ac5328625169e00040f842138e3e3f4204cc4ab0a7637fc3ee87df0fc22b44540878d0956345c806810f08be10141c1809880ef01dc19d830504231a5c049c2a912d901de04986971212391406588b5139a281c0ba84ab0e3e01dc17c90050fba1f7c3f087e515a21e6c540878d105e04dc22f810f1bfe059429d840b00b202661e08b4f0c5d01de0498697121239140658a0702ea12ac38f8077149e0264440887910fe2a1c3b68a81105e1f64087845f02ca4054044c4a70111026634b8077149e1d6449580931212391406588b5139a05d4255871f04221f843f2878d105e043c6ff81650a76299437880991b8d0846484871f19e202dc3678b211f8501de049869712123914065817509561c7c3298077110221e443f876d150220bc0878c9908bd01de32980930d2e242472280cb116a2734503817509561c7c03b87df0fc21f94540878d105e117c0878dff02ca14ec04c8405042101de32986970126242472280cb116a281c0ba84ab0e3e0df403b88330eda043c5df8ddb0de2147c11a8a7080ef12ac0ba871f02ca22d4503807684230f0431740939c8a024c3ac8697139a22d4527820f125609640ba871f06fa1c7c25581750fca20bc5328dff0fba2b440b2853b08763f82107c58b1e3d024e722871f02ea1ddc32984ab060a03f4049888110f221fc5438a81105e35941be90151a12059429a853b0d2e093c28d842f1456083c4f485c9081224ac1728251016e1dec402850f087a084c05f8404841f27341ca8f1d1255024e722871f02ea0c142068093106620a45438d6506fa1a5c12789e90b9210244958fdb041e0844128850f086213f470587b30de2188433a842f0f060e3c1cc8e9b148110c64e6871f02ea1ddc2558ddb1992173427e87b2881306bc309822b00ce351c09f829681271c7c80681750eee194c25580fd1bfe059429a853b0a3610bc21887df0fc21edc540878d0d2e27344f48a2b0b923e144958093080610d42048407080a02fc06780c5042602dc17286f10436086411a8a8c84271b3c13b84fd1eca0a5c3d982a903ba311405c82dc8127273438f900d02ea1ddc255862f0132027c049810f021a02fc06780c501de3d9405b82e50de2086c10985cf182d3d9613b8f65174d3e160d7826d0c26088c6228f1e886312ac0ba871f0a7610bc0b28dff201a1ddc3298d6506fa40541278697139a27a431785c9080610c417280b70d9e09dc27e87b3188a0b740908e7b82762e9e7b582968863) (ReplayFast.packedGroup 6 0x3c743898e4518c617041598e07016e254c15e89311e6a1aa42a480771e893cd62668713076e3cd454b8f458fba33c47a24f3586ba30d407789430d562b82703c2bd1c0e0bf47a24e078b820acc498833b1e6a1c4c70389490d5215245ef8f4d0fba2b4437886211d06213c7abc4531ff93d3619d87131e99381e159893106761c4c7a88e0712861dbc3ee8f4c9ea30cec3898ccd11022a1c7a6c37902ce3d1628188ea9e6b1b5c36c84ff19853c765be8f17819e3c4615e89409dbb01a46948e8e9da70acc766c0cf12c1395e06789409c8b391472b834e9d371f741bc4e578d3e391201dc03b006a0f1a72ac33d1ab22ce258ec16701922c741bc4d7b95a22a5c6bd835c9c8b40a434d82bd128d10ae2158c349c4f250c49889451c2b0cec07c8d989c0f252c2e38dd4802f039c06d80168e9f13343a74df7897e1aac5984de5896a128c5114dd18a963b4a6e3c4f51e6936ce06a8fb481bb0e742e18b4501ba3552631c81d11c6318c376836d01fa1404402881d1d51318e40e88051b0d316e2eb8ce091f71b6400a474f8e9e2ec240ec2c5100a231447d8e5511ca316c63188d9019e235c15988c71b66207446d4db3819e140446b4c638b82033c46b82b3118e0cec376844f0d56157c3638aed1bb21c3c4708c63076e2dfc4618d9f94b6087c3ee4c63873a142427c86e51d363d1262dc8051cad2fc663186f491f7231406788d7099a12fc46d88d91caa239415988c7103b40bc403c50d1181201615e82bb11c51ec628587a189f61eba3bac69b148119d607380db10cd18ce2cc859113c50e660da8398807300ec01c857688872a5c3e88ad11dd20b2c378823b0ba6201431987b1109110d634b80210d4a033c4a640218d2e00821cac5e303261552010c807019e046c6cf80210ad6365c23a82a9019e25b408d852f06762fc438e8435016e302417387dd152e1f445688d31059a340c3798119072a201221ac0211b2e033c4038b510d6a15242d581b71f9e23ec2b14171903a1dd40264021900e033c01089090a0e046a07ac92b086a3be2010c2a9019e29244b6833b17e21c7401080b719fe21d4604402197e2059c09682a9019e29246cb847512da0cec50388b5100e041438e86ed08ba0db41878021095e110c440887d150e2b743d0817106fa1f641278259125606bc624829f01ea1da43f883af1b7e290430b867488870aa40678dc712d900865f880cb02ce2924313811b140e22d440386ed08ba36cc12e82551b8e220443c887d0eda2a043d08847021e03d4078877d08862abc010845e888729244e688b50886012462d85749b8f0cec38e8ccc8f8f1f1c4234db397e2059c19d871d1b65365e15480cf12da046c4038a2b1b2e367e28389089b2f2fc407c849906763794423445b9e3600bc14b40bb8176116a6cac00b002a342a1bdc2e702de0dec57184a69b1f1a944a64805900a3ba25f8c6970d4a033c5874bb397e2009c1fa4235846a243a587cb0f11c52dfe2d58b7e846b16342ca859b176505de0bb823494bb1d2c52e4d0186da34026b6c1ab1ef90e463979010846b1cbc11a417382e60e423f3c6b51ea10fd61fa87e69acf1adc7884b6385ea2d8a3b8c7490ee1083e191820e9abf1c9c7f944ef8a1a13ba69bc3351ed928163978a048c3b0b9c30e44818e261202644c31319112c462a48b10999700ec6654d1789a2367a680c12d1ef506a618581a88f5f0c443d74cf98b4a37da67bc6b31c2932f62d58cf68fff15343ff4cb18632381a610c52f18412f363548bcc99330db46b64c8b8a023c5a60bc6b11ead2fb63588f4c91271a9c449446388ba118a5c2c60b1d9922665c28898977f09d45f64bb3928e25245bfc54916d92d3e1878fb282d709740b5837e908f059c065810a900f033c812417182e209741be47f985fa253449580b7086a3a3a067c11b169e033c3fc8653057a201c10886a5108d2cbe0ee867a908f25247e986a9170a07546be47f9819e2d3c08d86ed08ba201c35282bd0e8a211c4a483bb0ff1201e352902a819f1a9406744838e3a296a168c9f116d9033e2b58b4f0b82155c08d86ed08ba033c329874f09060ee415e902b1a46084420689f118ba202c1d384d503be0b42067cb4f0b82046c81587450abe0acc5978b1309320af44a589310e3a0cec07c80cf016e201c67f4b4f857a18ba423c745057a24ec4a484d51969033e283884711d609640b380cb019d211e7d98846965f0af44a14b13858a389a561cdc701ea0a7a55ec6271abd2a9630a8cb2951b0b842838f79108d1fe63fc8b04908f243c3678f3b1dde182427b8cc290170fd46b34807957a0d72402c2cb0397061c0e547f9970a36523d7cb7f0dae004a3ccc1710096311a3cbc71d066a0b9c561478397ae3daa3bdc1b704211dde28287b28ee3141427b87b31c1634da35fc45d1f9118be22e8b788b9f09646c744958cfe16f43058d970819110e52483bb0b1a164c2cb8a41149e1d24305840d13e231741d383f508860902206c5bd0c1627c42b04399834a21a2168c5c91625084e1c28572842327c46ba420b81660b7a0f8c1250115060e04281fe82cb06bc0d281b5102d04fe15e8a368277240467390028237000454986ed06da11740918001018b0af44a2409982763b7203bca9715a23ba468086f0803f06b45d9400188ba02646c3836d0dda)) (q (ReplayFast.packedGroup 6 0xd428084bf0dda0acc6ec83b7190a3a2461483ab057a1aac227878507f202dc24a82e31f7a35943ee89d71d0912567448947127a222c49d894b128a24c431284838a1a23aa1fcce890a1a339c2418fbd1d0a0fe425a86c487f3113c28686cf092a0bd4179890711ee1b9449f83f71816153c2f28da307f2209a24ac44f148d120e2868ce7089e1b3c744893b12963cd44a2893111d60f1c17c890f0a1213e43728c0b1986209c2a781f90bca368c1fcca9715a2188448e8c66878f0de41e0c7e5105e302a01ac2bd00621e140628c6307823f846f28035016e0fe43dd8fd305660b84713848313be288c38f83c689071eec1708de912ca03e47ee850d12010f1e4f989b91146288c4b18a2702ea359436087dd0fc207140e38a9715a22f543c687f506ba1bc43798e250c5a15c466a8c3d00960f1a1fcc0351bca0ed47448fb516020b8c1598ff107f23df44b28c35152e1f2c3ee887b090633fc4918da514650fe61718a2312c60fe40ba86c10d52070c6be43f99446289c6b2887519fd00d66f2845d0d9e0acc1fc87430f763f4c27782e10a1213e4801849519ce37947f883791f661f743f28035105e1eb4562876f12c91eb64dc8a2312c6289c78285350a761b042e681c719a90fe61598de5111e0fe47fe8e890b820ed437687ad0d5215245ef8cbf1c0d1eb61fc8e891bca3ab43d6889d01f2248c7ee81b31b260fda1fcce89076a0db45148963178e24841fc8e430d5235f40e18ae6978f20340d983a31b2613e4782488f9d123fc46f289431296251449881750ede209c73847ad89061f743f28ad1105e1eb40ba851b178e36dc4f247ad9b6228ca1fcc36d13be288c5148a271c8605d421b85970c4e0fe21e0c2bd00621e140628c631fc23fcc05b82b30f5a0f0438f81948783194c6f28ff11f5e0b8c6cc812d1f7a05d46b287dd0fc22a5c3e88ad11eea1e3444782cd19ba0d243798e2509c61b04221835d038a0f027d7c943128a351449847ad9bca3a247da8b0105c636640968fbd02ea35943d68ff89603379449d894502ea3ebc5808e709fe7379422e86cf1fe61d0c15984ef1b32400a24ac71f1446259424a89009b33366440580f9113a3f74480500391d6389c17c82e11d6a243a7f9cde505663fc47f98a291ffb28d444e896a9fe33fc44ad4ff385663a24405819502ea146c6db882715a21dbc66e4195832a28c27f8cde513be22744f04fe1806214040624f5f986a202e51286a31285125607c8fdc881b33541cb83c4806303141b682bd0062033c7c28fa10abd00c615e8785018a318c376836d076a033c7c28a1312821d145bc85c120860b4461a891f152e1f742418f5f092a1034108803113e207541d38d7d10153f760b380c915f518962ce8437096a302417387dd0fc22d6454b87d115a21fd428c8ee906ba0b2c37883c501e2061c31283969fb735ec3ee4fd58a920eda7e9cc8508d635027e8c46b17a13ed64a58a29146a0b8c6f44fb399ce0de43f087e50f1a20bc0878fb3019223fc56289009f67250c56289449d5b3ab44b24fa98c0a221a6f4cde919d53e163768123128136be6d788ea9efb10dc28d8b589ef3033c50a4f5f819e286a769c4f919853a2638f871d146939c64a18e8912891e160628c630dda0cd419d80b70f0a170415e8e710d563b4c2af844f1bb20edc2a48ff517be39f65648285071139c636780cf0686410c159895b12c6128c280896502ea1c7c28d8e710e8613bc7af88ed1dce032429a8d931066065c3e2828a9ce30ed42e086ed1d5a15245ef8e069b3339c44b341a184b206845b14785867608ee15e834305663a12062c0c514aa353c3c280c513d23de44b68d9908ea3e6c50e8e370676295417b8713116e22d44e681b71ef61f743f08a9715a21fd437986f10a2a188414f8ff1053a03bc24984bb038608ec51b8c7b14920edc3168ccd0ae215b42488cd5149e0f1433f85bd1cf93dee6318d6506f23dec51b4d99818a3de44b6833b18c629543c282f70e2628ac07c8d99146e3e6c50e876f0fba0de47bdc1670a062422240c27709011fe607380db10bd0bde17482f70ff13de60628f7194aa3db61548d4f8d3e25323fcc2fb0ff1328e36b89b091f73a3c18580e701b6321c42f87ff11f6323a3c2c0c50a7f1dd452a4481861a1e12062cc631c8a0314240853e98b7033c50f453f8b8228e438f81750dda0db429f86ab056625bc067833b143e12fc2278dd90d8e0af41db875719f22dec523c3790e9f275c3ee453f93d628e425a8a2d05663d344b74481818a22ec7228c63019e287c26685c1056625bc19d874f089e12043558d4f0a7e0edc2a48bdf148e02dc6bd87dd19e2140c485474f818a39140678a1f18c61bb41da8a2d0e9e328c525474f8b821aa42a4874f1afa092c2c181d518b5328e15989eb094625bc19d83ad12a703e4651829e818b39146318f1d12a61704376836d0566031425f844f0d5637646ee86c7057a0edc3ab8cf916f6387434f871312620cec6b28ff10fb903161598de5018a1a7c15e8f579262250c7a6c33b1139031634f80c49e8b039c06d886e9e6b24ec25a89449bcb37944f08de5093e277a6e0c51b1aa22c046e049538d3e254a523c3b5148e0a1414183889c0f1aa45e6824b10ae1b5c7ab4aa983662aa229fcd690a7e353a523c44f0d221b5c29f8a4692a7) (ReplayFast.packedGroup 6 0xe7436383b907be03160ef8e1081431a7c1a740318002033c0508745006203142df85011436111c3058b2f042103c63518a3e8063000426a80a10e8a32d40678c6306da1c7406285bf0a0233f46578a190062284c810833b11fa1dbc16881670fba38fc1be40c5814214045ad80c48143000426a80ff03e207b405080f114a1028638e81ed06da000407f80c5051207c40508a4b056625bc19d82e118c6140c485816719ae0de20f8c0c5069e07b634f80c481ff2df4062cf170a023c5c00084d5057a386c062894b01e3111c44c8fac818b0b8478b82bd1c36253c0008c6306da0acc49880a11ea22522050c39d197a140c19540478ede28b2018c6ad1d9900066318031139a22d44f48047129a000405b833505c60e5c51b81750e3e12d46b287dd0fca1f44568882f05961bc437985d3047207c2000c6ed00620db463180c5008e03fc0508501000224ac40186091e761d64329894d0db6117421482f503f214342848a370e3e281c45a826d0446089c0cb81b100d62c745b1808d067e0cf453840018062318c0628001008e03fc0508501146e1c7c367845d129a1b6c376836d05e603c427c8803085238342a586eb0eb235d42de81970372069c2b08b1d10be11ac238833b13b625b20c2c771149d03fe6318031008e25344f488b5139a03141b682e101fe02dc19a8397146e05d438f84b51aca1f743f087d115a21e3416682cb06921bc43798e250ba608e428c82a503da24ac0018323030a2c7448441ed840a07b4192812d0ebd0a9606180af021503fe06280a105c2318c0188047129a00044f488b70dda1b3c18a890902ce03240788397146e1c7c25a80ff1aca2c743f081970f1a042c07782a5149e16f43058d75169a15a4607868d0a9a0e941db8d0b15c211bc73a42a5806227a463180c5062a24240b38047129a03241cb8a37096a0b8407f8d650fc21e34087804b0e3e1f944178dff0fba2b4405088b5139a0fbc532851f207503fe0188397146e03c4023894d18c6031418a89090192059c189892b0d9e0004050844f05c227a4376832d067625b435c827d1ace2b244d88a49076e15341e48a4f0b7a182c15280ff1d22217a152c27d0d720a94248819120590f2625a871f1846096455e4397818a140405041e78676405a078c031008e2e0a050c0311b0e011e01889e9116a27340628c63014228dc0ba871f096a103422182a912da0cec0238a4103ce06dc07880b705ce33c43ee87e5152e1f44568882f1dd20b2c37986f1046e174c0f8ccd50a7503c613b8297100611c478d40478062110c154896d08ba028451b80c513d2281c45a89cd0db6318c0f880b70c4a10a419d84b50e3e05d41738cf10fba1f843f28a970fa22b443fa882f06ba3ba416586f30de237fc0788187046e174c1fc839719aa000c532859d1586011c1e4462583e202dc0188443055225b419d80a1146e1c7c4f48a07116a273463182e51ef61f743f087e315a21fd43d186f3194214641fc41f18886031401886db049204b40f8892b035e31242b8cbb3100507c61028031081a110c13b80c50d9e0aa44b6833b18c627a40508a37096a1c7c0ba8001116e22d44e6810506da04b4802817b0fc21f8c3f2878d0f4620bc6508a4f0a12200c29a853b0b9a14542178cd5045a15c414b81b51ed607840ee81df00da311405481f105b915c622780bf08da374c08544ef8db610a2206c031014228dc38f80c500020c3c4c5831f064202dc4958909081a110c22790050fba2a5c56882a912da3ba41ae86f30de2070c07785150c4231ec52483b71fc61244527867f1df5110e01880a102362872206c031018a0c84484831f12560c3c05b898b05c2318c4f480a1146e12d438f8175140e22d44e68a41200a1f743f087e30fca1fd43d1882f1bfe3284154896d07f32b4438f86f10de62a5c25a84431dd20d742c986310ae218b40e280f1081902860628031111e031401880a10e3a293c3bd8624814300c40628035014200c4062816d886a05b2050c00109de113c25d8031018a0c84484830f016e262c6318c090fba000445b82a91af625b2000c03118c628ac05080b70002253417183f910ea28da1fcc3351bd1000605080b7006228ac06286db07f228dc0008d37085105b63bd8a4e81431eb401889e918c628ac25180c50db61b3c43a8a37000205d438f851b143a028440184290a6a20cc543816d1a320df4802894d049e24ac0de8c8882db318c0ba851b0e3e14d4419879f065a0cec4b6827d190e0b64495811305f204cc0648785129902860188875146e1c7c63187ad13d228ac1da8a07139a0314170830f06260c544a6892b121240bc4b68ea51492407c251871f0a3602841d680c902ea2274145819f03323952050c1750096095c21c805902da0284416489d8a3637243de488f8ee2293c21a803490eb00c41fc80c50a02361a1f7ca37086e0fbc5ac47ad806229045c0803113d2318c51584a30c4a28dc3c2cc6305523d344b64625818a1404277c0311f850fe606280311b2e00d62808a1c8063031436d8c630dda1e1401882bd006a1aac25f844f1bba14041598dd9076e3cac6428c291d120fe42a48b7f17be125405b8afd09de18940ba8d650fba275c4ad896b122212d41c846258d5639244b28d9f124513be4a289311fb6359224acff51cf90fe663180c50062))) (q (q (ReplayFast.packedGroup 6 0x3bbc37586010f5b13dc78247858d921b544c64783888a1e0a389c9f30e251e0e1388aa68ee316342b1475f898a2f823a7c24f18e51c7e2788afe8e3b06bc14b40e181c2070414b47139372228c57a47118f062422371c2bd121105961858bad016603ac0b28c6a8c9f1cec5d14631855223b2316c60b0dd518963008cac834b069414b45d99fda0bec5d445b38d320002264c9490766250a221c00d000a219a206c11b142e05b634a800082371a5c00040c59f2a000608d8001006205b4520840d018905b601880c50236117436d86ed06da110c28488030a0210a432784c91256182437587590d4625340b682e7016e07e41368ef682db00c4631816d12da0cec062811b0a0228dc351894d0dda0db422185090c9e200c264892b0c121bac3ac8d650fba1f44304826d035e088c64481eb1f05132608d80010062318c0b6896d067603142808a370e3e0e5c51584bd08ba38dc2868ce70db610a422182f9200a1f743ef8a970f36132409b8135017e044c239839f0b6603244a645b39a8e0a5c7b5835f017913260188001023611740b6896d18c60cec0628501146e1c7c1cb8a2b097a1b6c21490050fba2a5c2648a49140e273402c854580b6147e14e829f038e071461e44c9945638dc7f7444380622e04170803102da25b419d8c63023611740628001061e02dc40185010dc61ba451b871f1c2a35945158e370fba12f454b87d115a20d7416586f10de603bc0f586210a2a179433f848a887f3c6c401416d80620004062811b02da103627c88031c1a3a721fcc6e91d390fbe06482f302ea0e7412c8c2316c61f843f281970f1a20bc5f2810f0a720ee472f43c9893e2b120b6c03114820aa45c0411b8062287408d8031143a363c06283c9006205b450e43c980623f0a11dc7c701f228aa078c24f1791033e04b8251155d0316018800118c6295438980c508ba0f2451b80f105ee0e74067896d067638546b28a2b1c6e1f7c25e8aa104761b7433f85e71d3d033e0188ea9018a00040788031116e09d411380c501e200c452a82f718c60f2451b8001097a28ac28d8711018a03c4018832d066a02dc47d892b019e2424240830d139e3f62067c031079228dc0628001097a28ac28d86ed092603c41ce8a5505ee318c0ba836d0eaa1c4c45b85351b82209c414862117ce2a8423d86dd01de179c2fb8a4f0b7615a4067801f0ac219c40e080db1272152c21f88a10f650f260628031000203c41ce83ef079225341fc892b037a3cc21fcc03107922534206896d0002031407883f9149e295417b871304b22f6c215ce7f0fbd103601880f10002031426588b704ea089a1fcc3ef0b762ee42ff8dc687df152c6e343c980623f9a195c5f70db9089e1ce85c3036e15946aa867f0d0a15347b340f1806214fa067c01f1fb20e8442f40c580623e6c50e40318002318c08286ed0b9600c426482bd019e113c65d80c50a0237641d980f11bae142427c850d0dca3a7450440f1800200c463184c9019e0acc37680c50a0237641d983ab0d5603fc2e58cbb0e1e0af4113832b07920fbc17a80f107f2143448143f98d56113c1fc850d12090fe619d8dbf0c4e20fc41c8add10f62fc46b143ef889e0fe21e4c00100621aac15e80cf0566031428080ff0dda37641d583b30792089a195c00100621aac15e80cf0566031428080ff0dda37641d583b31d0a089e4a48947126225144a5833b1b7e20e443d8e08818b00042e58031019e32ec387844f0d56132415e8c630dda0db4722839d018a089c34f83ef0eae28e419583f986761d3c6b243ef873a13d427f85451a5e0f8c74e85d903be2d12113c0c50dda000401884c9019e113c3558c631c8a0e742e58cbb057a0db44a782270eae387411d832b98ae2dea11dc33b0e22359428a87dd2002122a113c0310d56000426482bd129e031419d80cf089e0acc63181051c8a0e742398db50766172c65d870f1baa140c77a88eb1102059c17e8c52832b0af476f40cf8062000415e85cb06da3c74067855f1f0900c600085cb0062089c60e832b032a0e743728b74832b089c1958501057a318c11d833b07f20652195c0310002089c15e8c1d0566318c062832b1c3e39141ce8be503be15142d940c5857a0acc76f40318002172c01883b9044e133c062850107de0e743dd8fb907b6014c5e543f9872e202a1f7c23b06760fbc6318397057a202a1f7c2bd044e03142808945079314047de40c58566318c06282bd1c3e3b7c195c33b065628b41cbc0f9093e3f92195c69f1286127c7ab40c58002089c26783b90b9639141ce8fb907b6031426785cb0a8a1b1a152c69f1295089e15980cf18c604144b08a13067603e478e82271ef238ac2154227819e00042e5803109aa1d1415e86c70cfa3bbc37584f7110e18145bc41ed97d22c8c10a41418e86366a018c001028200c42e586e7197503fe3a18b928063050401882e10002318c15982bd03da389c07f8fbd1d26385474240ff899e172c37380fe83e338440ef8fb883db1bb41b681231cad050601882e10002318c0a08a3918b61c7c26782b312de0cec70a8d65145a1f74355844f13ad050600085cb00621bb41b681ed099e07c42278cbb1bb20af43ab83b304220e746eb814118ae0caa108c2bd1c7507c61598c6300620b8415e869f1c4d07b6018836d057a033c7c240ff983a) (ReplayFast.packedGroup 6 0x240a39fc82d0d0f1a7434344c38e7e111c29284c2890b1ce45d885ad0c7a161c2c284851971223e26a85cb1bd9125e3ee8be70d4a24ec4a4849712851eb63908f248d7f1a64484459d8096012428f43f38fba0dd21b9c23705450dc625884ab146d0146028811b18060af4028811b18250dbe20a861516e906163988105092612ac2578b870b963cac4ef875f13c1024e2e58cba80a31a94028407f8a2a2b1a028c32d0236117403f8371111e2e2c1b7849900a206147d188eb1266032c049868304fa24c407c8ad70a2a21dc383418580a21eb2049c0510236223c5c5807f05c20cb422e859d1b0d014603f805104ee09d41f9805104ea09dc447811b17161a5c19680b7065e1afc4b64051911e0dbc08d8b8b00fe0b84196859d01260cb41b98371030a1a5c449852f02362e2c170845d12120b9c17c80b71256392c44e82a91212032c24c845d020a25b475781af0f121e3414b8be7105602cc0758a6b094e14ec1d58fc30d8a10bc02848938d2e19161708909146e0be439a8644830b046c5c5832d08ba0614297869710eb242452782e70e66227405b418585c21a5c0c28a3681271a5c08d888f00fe0b841968b8b0b3a21d405b832f012521d608d832d00fe0b844478b8b0b3a392c7aa8e7a9023163c57b459d860216721b7c11b111e2e2c03f82e1065a11741b7894310ea204443bc7311b0d21d61b787ad865a046c4478b8b00fe0b8422e8d87086313f4218464f8cce14e431088768b3b1cc44af4431939e224a1b7c07f08620dbc13b827507e70fcc05b436f855210c403f836f07e70b9c19788ec86df10c408d832d0d3a01fc44783f306de0dcc34b84f382362e2c170845d020a02dc72582d7113a02e43988733145628dc4848a4f0d620be449581f903e606bc2ce8297016603ac38f802f004a1c34310864b19a627a45da83b30b6e13ca2cec58d0d62293c0d78297016603ac38f802f004a1c343258cbd148216744f48bb5076613ce27983dd08221e72218c11b065a223c5c5845d08620cbc32782751f921afe398891d1125193e19682a902362e2c4b186b1127e1cc435f4431855210c435886a70c9d10c605b811b065a01fc4478b8b05c209dc49f87310d2e04141968e4b017228ac43a8e4a87e72e2c5d285070f5a23fc173898086870cbc4b7407f88ba01fc44784311b0e01fc447843107e60d0a4e7c7311de21bac2eb8cc287e701fc447843108ba0fcc3538d86812f025c55743f380fe223c218845d1b0e01fc4478431065a0cbc49989cf128a03e408d8b8b0e621c1c28a8c01019623ac18a84fd07e5273e07c811b1716126439a87070a2a325c40c876d108e262e28388ea88631a5c218495f8e0a13ac451ceef11461baa49fc3210e0a3bbc37584fd1147175c3ce489d861e257a218c2a90861177677786eb0bae1eca290c3210dd6175c78f443182362e2c24c832d113a1774398873512da28dc19780b704ee392c18782d7022610c44848f551e9607ec2908ba6886305d40658847086204ca2eec11b17160cb445186830d4e25b419780b7061e0b5c77786eb18ee17743d948a3913a046c5c58499065a1c1c3828515127e02dc197891d114623b249fc2771c960c3c16b84f11dde17843cec4010f3924e618f8b20923b0c8437585d719c923ee19087330dd613f415e8e0a9147059c0658ad6913b03e4044488f8d2e1a744a78829857a2952327c697145501fe03f845d0c9e361c03f864f065e0d0a327c32f0d2e193a408cba50d623bbc27585108f3b004c6ca464f8552022615e896c80c30184112407f8d3a0cb422e81050f0a01fc25884ab016e02243278943174a2512327c0890c9e1eb4715464f861e09dc3588ba510721cc451b4089945a28e43278a5480ff01fc34e878508ba02244a189331b0e0cb434e894f174a251439786b10e621c1c28a852707e60c545a788eb18462b8c56c43f38e623bc43758c7f1985022605b82a904ee1a743c2832d011228b418782d70d2e28ac4498ef10bc231dc782408987e609dc34e8785065a1ac4416830f10721cc404481751525022603f882d065a1a743c286b104ee0c3c41c873107e61a5c082832d1c9602e40898a3712da281c19b8339111e032c099879d0f361e3440887df1052043c22f8a050111223e1878e4b121221d67b2811f159d20b634e82bd20450fce34e8785065a0fcc3d6c277145a1cd41878eef0dd60b5c2ee87ac87e71a743c2832d0c9e2e8c39a902280ff0cb434e882d00fe0fcc41fc2a9129520e616b87070e0a3bbc29385e110e90fce34e832d107202dc159845d1b0e09f4359869d0f0a0cb422e883f05321a74315407f865a1a744168785023611741f98a51129625ac5148989061e09dc35882d70f06391c4498ef11d9617844be852700fd1e0e34b8a4e87e70cb434e878510721ac41f987390e0e1c1429385290c8218e415e8739129e2234661808b0c221e0a43ac01512f90fce196869d07e620e241fc733061e1c1c3828eef107d20e63c28a2d12862604399830f04ee3bbc3758c770c023c121f9c32d0d3a20b43c280b708ba361c350832d0d3a09dc358845d07e620e45218733061e1c1c382883f8a4e18e44be807f80fe144241cc1b7204a1ccc1878a0c87e70fcc5218733061e3bba1f9c3f3036e16f45c28d88905b1e147328ba3145a250c5148981061e)) (q (ReplayFast.packedGroup 6 0x203c5208b2102e61bfc24441778e662cb20b9c6b108ea253400d890905f224ac0d7827705c20a5c5d986450a5e0b2408d8b8b08ba041441c8e4b10ea1c3c05c80b3086e13cc0a880eb101e093c3d98d5b0c2a29020b8c94d011e27a4257811b17160144096850711f603d451b8a4f04b205d439783c106f9023e047868682a31154293848a82971704592408f9052006c15e806d85fa0bec17480f5016d006e34b801a8053046c617401b8236006c52b811b00363ae2011caa30db9006e04780290236006c180820f0196059c028806d0296008c3438e1317160544730872f06f21f84352878d12863abc49841518e6218f46f8870309ce14aa0a5c06d0052046c00d8301041e059c028847500461a1c5c58731030a024c09e8e131cc21cbc1bc87e50d4a050e4178c0b127504f639885ad1762121431e81d917da1f9c209868d0a9e1e72036c029041e052c0a18051041e059c0658029027a052c716869d0236006c180845d02a205c43988e730a2a051c397896b00da28a20b8c16712de28b47108eaf151e0de20a8ce2d12ca01b4511414b804604f4014801b041e1a1c39880931c262a240b380511cc21cbc76a84a6828f2b941bc413d827a008c014820f028738c471680510f8e3e9209ec6a50236006c39c8d9b057a1a1c2e383b700521d44180820f025a1174498813d16ee03c60788510827b014429384550dc61242078c60b082a104459785688053006c159801b0052124c6f68499095e041439d85cb1e561d7c4ef408f8566006a014c01b0566006c39d820f0046223c014813d076a3e9408d83011c62014407c862f108e35f43c481c318b100a6082801b0046223c04780290e76083c1db875f1c62059c02884970d4a18bc1ba894b0b820b4412c890e811f046c014801b060211744ba8505057a18bc30585b913e23eda036c0510f8d00a63438023857a006e34b801b041e151c38780cb02ce014408d896d06f21f7c3f087e50f362a043c6882f0052293c812873506e228dc423810f15b23abc0b98133029604dc605845f09c6148c011817080531ccc7cd401b8d2e151c1078143146e0dc4065816700a2046c0a884750052293c397817706f21f7c3f087e50f361e344178133026e211c0878c0b0a6a051c00d84e302e2148a014c20f02863e6c0a8811b171622dc096845d005218f46f88bed0a2209c4641402992da083c0a189cd140e0dc4065816700a22924047820f1f3605443588a490b3a34fc07887b308aa046c5c587030c821c1c1b6824f00520da40ac849107a2122c1db83cf0cf6182c5a84029849e083c0a18f9b02a21ac4524859d1a7e03c43d9845502362e2c38186410e0e0db409688b7020a05ec4fa83630bba184c374866f0cd6264c080849109160edc1ea874f00da00240148dce8bbb3e6c08d8b8b11261baa078ca490b3a25b410781431f36046c5c58151139a281c1b880cb02ce01447778611082203c4047c3750fba1f7c3f08a970f361e3409b810f0036023c28f40f18d62046c7cd8b8b0e061904383836d020a1174449836902b203c426f90188b3b083c09681431f36054445b845d0a4e14a47058511082210742ce870104e219da2cec96d0d62046c7cd8b8b139a281c45b83710196059c02887050c82022c046859d0fba1f7c3f08a970f361e3409b810f0036147a2cec08d139a281c1b6812d020a05ec1b880cb02ce01441ba824f0152011408787890f162a5c3cd8a81026e117c011851e82871a5c0a185478d4a0aa44a643d189220f4c1db4143841e050c34b815180a222744b641438d2e046c1078777204a2e2c5d286b10a4a3ca4126836d123a05441b4850509ee050c0ac87b30bba175c321896d0a4a409422e81050b3a124c2578be10a8e2ca44f483d107963b047e1459d9492273450380cb02ce0144352894d063e24ac12c83750fba1f7c3f08a970f362a043c6829d026e117c08781c7011e008c2ce8aae923b046c5c584f711261772263c6991295130e5d285250d623ca41268d3f1be61414263815106d2130c0ac83b709221a3c22a879c898f141435885251a7e2e9423a836309ee131a3bbc697041e01444b68a4f1f361ddc44eca2b09321f1e07c87c68eef1ac42928d3f09ee1dda449c30f1b1d21de4f4873f8b3a043a371c0ef0f8d083e352820e8b3f05d4397837885471a64527420f8e7e117410788770546083c22e86e28547083c2cf8945095605d449b888b11d6046c39f8b8b00a224c434b894d0602224c39783790fba1f9454b882f14ca143c27e8177181614d4661893b0a2a173404987031286190c07c8dcd1292071c15148938e7e083c475894b0a1e167c08d8b8b06da0c04677831509fa1ba450086391a7e1c140ae8a7d06d214ac11f81411023112c33b46e38566361a2cfc20f13161cfa107c6e3041e339c4808051057a2424396859e841f1a5c10745179a42331c3008a3e841f0aa4371820f0e7e1cc451b837108ba3f0c028873f02362e2c47d8731149e1c3c0ba83790fca20bc0db851713d2170c372852199e6158a28bc175181505460a88368841f1cfc15e811b17160c8437585e709fa014447d8371146e273445a820f12da14845278e0d02ea24ac3978a4106f209643ee87e30fca2f9c3d1882f0a6a145438186b10d5e28ac5248a670a2e2042371c73f0a0e1a5c371482d8d2a) (q (ReplayFast.packedGroup 6 0x31c02281e90386352404b418384ee37441df88b703061c3462f866d05be15a41d288a11dfd080e217801b143a31d47658a490cfe1ac45a28a2b040627a2224c8b7092612d411389e8885b293c1af8a36877f1a14786435f803628740db85bd1ba2371a0c1c279003e15343068e030d2103660c182b301b106166118d6b1941060e0c18184865728ac4e68a0713d20ed421b804b1d4a19946ac8629149106167b880d9803603640c282878a1a247a0cac1750e5e312a0c2c01b01b2061415e86db025a0a1c0ca842c850f0bcc2868940832b0364286801b01b2061439882bd12820654143832b069f1a8c50b432b82ea1cc400d85c1170e124c1958a1b0e5e2bc407c8a1301260e444ee432b8e621704287860b09fa221c6c9863903ba19ca143c6c9065a0cbc05b83151dde1bac27e8c7f110d065600d812d1b59061606c81838db604b400d842881b30d7c06c819482730af476840d986be0af406c84ab125903660c2835f057a2dec195894f03060d3c00d8a1f16f61bb41808175020a036451680f9186a2bc43e6870f1c421fdc5c989eb076a319452583ad14d503662e0894f16f61bb4180812d097e113c2098ebf14a2388424c86c101de070c2468b290dee1bec37f813915960edc1ce8f0f08e6152c4d880d9168a063414341838036287c082832d065e02dc3c2834f02731bb418085c113fa0efc0c18139050611242a68a5115722e120c1c86908a603641428121160e328c16f81830205129e1978785065a1bb4180873917263b2c38289eb0a2a18f423f83ad14950efe2e089fd0dda0c0409684bf089e104c5288f0f02722aec4d8432b877e0dc4393817506f21f7c55087dd152e1a7c61a8943097e104c19544978ede250a1dfc371077e38ea209c6ed06021ce476243bf8e4e1704209842b0d3e0efc1e1832b8656252a1e1c49f01f20cbc05b86d5065a1bb418081750e722e4c765870512761454310863d08f6252440c8be71bf61db4413810d078614e21dfc0f906720cdc376830110e60efc543851518463b2c39c894a877f127c393817510d621cc4388be7150e1db4417847f1bde042c0868d090a72095c00e83bf155d10ae34f894288271c9c37684bf1d7e1ce434f894b0856308a1afc185125625b452a8ea90e4e006c50e8175092e02dc3ba832f05f61c9c0ba83790fba2a5c61a8a2b0d621f441668113003638dc3ef8aa1143a0d7c52785f71d610d7e0db80e5116e16f46e889fd0826351c348854d071a0d7c583449785f604b436a830d090206dc3888a41065a17ec0118378830b125c0c2445f973e0af422f4431973e0af42e08430892f1bb400d82bd094e287c51c8c0d092d12ae34f890e894f0af470e873b0dda006c2428e5c89332bbc52d4497929e2e7c2e0834e89131a7c11d4485973e117e2e08e3a88630d3c4a744138d0a1b4c2b1841b0f65101670f85d906e21bb418081050e7613344478b9f0b823cac5988e29065e0de43ee8a971ebd0f562e08e84879b1b541b88e1f16f61bb418081050e762e7c266888f0b1a16d42e08f2b16620f3448c8927124203e457883d3865a3b2c38283cf8a2a18846fd43cd84b20dfc3ee87e3152e1e8c70d83c10c421c1419686a3186a28921e0c2590b9e3a54330437180363972130c96112ca25ac123c5c7173d08ee4a08945129613342e38dec841f287407780f9145638dc25d8b2a830b006c50e80298a0628da00dc11b0036300c34b801b005105ce0b98f77121d05ce17c82f311d5032e0f2801e811f032c047870482cb0d6c2b340cb80ce3b846e1408f80ce370c123822080a31244452401b8d2e1a9404780cb003605940c2820f00a20acc0b985cb057a2e1c49888eb1286124c3e341738e6205ca0c2c01b030a083e05b82bd1f450616398809302e7046c5c5801b05c20af45468945127623ac17c890f1d6a2c844a589470e5e10120b2c08f0196046c5c5801b05c21cc4180850709fa059404982bd0862273c7354165811e032c08d8b8b00360b8439884fd0dd63bc40b28b210c121a8479e4165811e006c170811b1716032c283875106020af439884fd0a0e33bc4a289cf1276243c4a58175086e09643978d908197023c0b280ca82e32ca41e6849082cb006c17180b705e624ac17a80d7121103ae07c8afa8197032c047801b00a225340b889090c8a12ac154896d0476006c48482e7016e0be449581af05c209dc14b8bb302362e2c0bb82a90c8a14bc45b845d020a1ac40b289f504d6014c075861b0f66149c69c86e50e0639cc2bd857f03d103ae35881af04ee0a5c5d986eb1ab606a437f80eb08ae02c47e78b2907a62ed424883cd0ad215520b2c6b108ea006c32282e102362e2c48482f9125605dc527872f05ce02dc13b852f08ba04144af84f3049e1b940b24171811e032c22e84fd1f8625340db85c31c1a1482065c01b01960b8c05b82f312560bd4484808f01af143c27e8069116e1ecc3d783fd03620982065c08f00360b844a680cb016e0b94173892b121206bc06b8b510a1e22dc30b84fd0a421ecc0f28c951bc20ff2065c94d0552023c4f484af02362e2c00d82e108ba04144b68171121219140b380cb05f214bc49584df02ee293c21b872f094e203c4198a410eda2dfc42383b701de05cc7578a2a82e7006c170890905f224ac08d8b8b0c8a05dc527872f086e) (ReplayFast.packedGroup 6 0x1cc417c8211170e133c1da849303ae059c37683010d92202c07c81ed111624f449b893b128e09843c487b50fba3abc08680c701820114025837306ea093c1288131129218f42c38703038614546ab41318182031c07c8593075a35240e181c503d21d9c3b0819710921d9428e847f1bf6206431a814f0bda174c098821886e724dc49e888b065a0cdc19c8ecb16be1df428a89490eba07143dc4261927603e45f38497065a3b2c5af85151bce2522108c52f0dda0c042e385cb129628a46f281ec83af1cc437683010b822e1c24981d7031e252c0f6c0c901f2059c03f418f8a121b2430584f9031d075e2848a290c1613e42358bd11e09066e398813d02ce1bb400d823b0192066c0eb8b9f1f79066e39886ed0b822e1c5cf84cf146a080c4f08e1901f22ce4519413d82ce1bb4180801b143625045098413019203e4249807f81d6042c765807f0f1103c63988105012603c4083c4bf170e17047958df681e30db400d81070a5e1cc404986ed06021b2450d89dd1282171c209813d096a10645bc80f109d213ac2738491065a03bc7ee41078e62041c25f8501082628d2083c6c91436130c50a4097803623f448382bd0b8e104c47582110c163f441fb40358046036400d8a1d1256242404b8259006a28dc3978107129a2d8c0d081971482042409cc3d113d1042617c8c230fca20bc0b39046820f0be401a8a3718461f8c3d187e10f1a1f7c3db87dd17ce2a5c397825902ce25b450386c9020e28ac07c849f1d5e31045338c47017e031c05b830f04ee0a5c0cb81b7148217cc65081ed043607ac02c82d7155e0cb41b9410792da00d451b810705f2308c3f187a30fbe20d43ee8a9d152e1cbc00d8a1d139a281c45a844f0d6204e452085f3194227a425e84051492163c5348bc3021202fc06380c108e60e3c2ac819b18aa0f0a084ca0704c20422202c4bd0d62113c1d987ce82130be461187e30f461cbc65085f30fc21e343ef879b0fba2a7454b858f14d22f0c08442618036287417c8c230fc61e8c3978ca113d212f42f9844f0fbe1e6c3ee8a9d152e059c4e68a0701de2b845ab83ab1492163c2bb8bc304c104e600d8a1d036e04e41e8c39d087d04e617c8a3718461f944178167208e27a2083c2f918461f843c6825902ce041c5158eaf188202fc05b830f04ee3012083c58d05f2308c3f2882f0fc61e8c3f0878d0fbe20d43cd87dd153a2a5c397825902ce006c50e89cd140e22d422786b1027229042f98ca10b9e2f0c4f485b7097a29243148107021202fc06380c108e60e3c2ac819b078731bc14f410982ce0be4084813700b62abc138c339053d041e227858d01de0f445708515075614d42bb810704c30a6c2a2813682731ac400d8a1d089e163439786c90b8616ac4f483b7096a10dc6db864f0a2a0cb45414035803600d204bc90902ce0be44b6801b143a293c09c8097129a03240538271145603e424f80eb1d5e0cb43c58b5f14e62924351828b167229040cb8b6913d1029e2de8b3e812f1b2400d8a1d149e1ccc1c98909027214bc4b68a0704c20c3c13880b71456029c1dd8096872737d47454097893e03e40b3861d065e094414f87cd0f223abc08680c7012e0a9628e81150efd029e399850909f2200c7058bdd0c72029a138c733116e1ac427c88031c1618e469f86730a5209c2130c52f0e6624240b3801b143a25b44e688b50d920db42c685bd0b6217245208a4913d212d41308a2b01f235241d681c70f1e13e44018e0b0b9a18e4375830f016e1874197824f0ede19dc3f98827085e14cc1e283931b99098639988b70d921ac428484f91006382c31c8d3f0dd61c14294830f14fa09c44084139803628742808a3680470364376801b00460c0409c8653054a14bc0ba872f04c20f0c50f892d12de0be412c8c230fc21f943c6882f057a253c0d080c916c6290c75781970b8228b425f844f079a27ac1ce8af30ad20f3e20d861e879b12d440943c385fa0dc415e84aa86e317dc6118aa31d610986130890a854b1bb400d8247054a287c606843114710a96376801b0e4a0a944b0891112ca3bb45cf85c1057a259c0d08930854b1c940b382bd079a101405b42478dda23f4480873b173e0af42e088eb04231a8c48141398046036400d824702ea04e450f896f1216294415e8413129e124c25f80c9145a03ac07c8eaf19c6129a09cc023048e0f3c09c821106e20af4152437185fa1c9c0ba86ed0e720af47a08371097e10ac34f83c306f2125c3ee43cf81b2098615e869f11d5091e376801b1e7e0f3c50f8a51048e28e20ebc6ed1e7e098408285c70b963cac2da8a1b13ce37dc0eb82bd145208ec07c80c916710f3e00d82bd0911080e50a84bf1445008e52a80230ee9060e35885251a7e371a055c705079e1c1a011c0d91d52006c50e892b12120be40b38a5512da273450388b7116a0db40db80230bce17dc2f785fd149e10b42de8dd1181e1c9c2b4801f0ac629241d28eff10be1a3427080ab01b611243fe88f5052e1f743f08329152e1e344508b0701de042c15080c7038a1d82011c92b05f2059c0c1872504b2008c1bf4183836e24ac17c816712da006c50e8a07149e16f421687270dba21ac4398871150e1db44178d5f06fe35bc1968337065e093c05b8277089221b429a85150406060c35886af1456292407c8eaf021a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c6a3885f0d22154c4014061835e3be42408570805312f41db400394aa3db452a801b143a008c01480030d3e25340d780950ee900a600d8a1d02ce05d4014890880072954026802300c2353c4b68a550e1e006c50e836d035e01b41bc87dd0fbe1f8454b87d10f362a843c680a7146e1d6c136800300de28ac07c849f021501be358844f00dd000e00d8a1d139a22d410280bf189202dc16682cb015a07ac07a8909018e1b7414e85d1030e08dc001406f835e01bc05b82cb03d603d448481370dba015c2f3822481eb0c747008fc7044101be0d788b7040a03d403781131379029e387801b00da0de43ee8a9712da083c14f896c80df0c2c13b8c490d220b740c98f6680c325b452a801b143a008c6a781af0261013600d8a1d00460134359806f0d920aa4286808f129a242417080a7149e140451b872f00c22c740cb86a31482185c40184651e3626c41d28e0480c3008c02686b300de0aa44a680a7149e006c50e8501146e1cbc28689090192059c364808f05c20cb438287070a2a0184515849f029e18242f0853510662a1c3e2879f06fe0a2c09b824f032e015c112414f80362874401806e80c31acc36487070e0a22dc2278529100618242f086470bbe022c348826b1c0a06c403040a780362874309826d100618e4053867280df01bc52a4143893e28da037cf6d009b006c50e802312da0134364850d1212059c0378a4f011e0c7c189894d016e0324197814f14561ac40a1414f81d6127c25186a3146e27a452085c305a1050e4b6801b143a1b240478313016e0cbc2868909063e253406482e102ce140451b872f0b3e1a8c58e87e10fca29040cb878d105e142409c84f9140211ac78d408f9d663a2a037c01b143a143448481670d9225b41b6861304da0e4c79d8501063e142440180b7146e25343018639065e032433985c913d2112c25a8a7d01d62e54382404d80462954047806f1a9e29543d6896d1456006c50e81af00da0134341867d1c0224240b38c4b02630cb419780b70616312464787f8809b006c50e8a5500da06bc3d6896d145603e445b804d02ce2bc4196832f016e1b5418582771892323c7b3404d94aa01343ba406f94aa01bc6a741098b9206cc1ce8c8080df008c52a806f0ee903660e6810c80df006c50e835f00dd023e52a8023011e353a04ac6850da61b447a38eff0acd023e52a896d0036023c52787ad0eea006c50e806d035e1ac445b804d02ce025451b80d913d212f411381078b861a345a240d982ce006c50e806d116e39b425a85e7181620cc5438def1abe093c19780b70daa09dc62481a91ecd0256358801b041e14947658af0809b06bc50e8909009a38046a381e513f9023e50e80950eea01be13681af1a86183c2de85690ce63aec00f867b073a19040e98a77089501360d78205121203d418e8e010d12023c6a340458be239b2011c0450566008a022c0230532036400d88b5140e273450e892b12120be40b3804514560424083870f0e6a1ccc51b8a4f093e096461187dd0fc21f8c3f28a9d0f1a1e8c4178a6314ca0aa44a680c9034232745b1810b021e29040cb819901e629ec3ae85eb0ee61ea419583bb0b862f941f7804d149211dc0378623039215e2083c6c9145624240b3892b05f2006c50e89cd140e22d435982a9129a03242808a37093e041c52782590e5e308c5b181a1193a1f843f187e5033229043c687a3105e042c0878a6314ca03cc53d85cd0bd63a2c19583550b8632a41f741078d921acc083839282133dc4011404581b224240b3892b05f2006c50e80230d66113c7b886c9008a1c3c39a8733146e293c61182590fc21f943c6882f0552253406481a116c629040cb8d670272124c25e810b13d20edc61d404581b2008c7b886c900362874227890902ce24ac17c86b30212293c12c8131129a14040648a370e5e308c0d08b630fc21f8c3f28a41032e1e343d1882f1ace292409c84bd13d2165c0224139889e0f3409c41318552008a084c6c90d660e4c154810786aa3a9c382409583062872022c72f086e12d42478d90806b03e45f3876f08fe1454765402381b2008c01a8045012a04c415e8173020e24444988259021213344b2872f16c606840cb89671b263b9a084c3d5170d041e08381670e621bb418081091242243c064807f0926128c5c385cb123104260b387310dda0c04084814f0926133c0c28c2303da050c3f2414f970e172c0a7418582ce1bb41808493099a2514064807e829f09640b387310dda0c043648b87185216342e0814f019201fc2518a8a829f24ec4a483d3092e0fca084c3011286053c39781090342277c51284cf17fd053e5118e930b822e7a098c10702ce1cc43768301003604144b08a13057a2504064807f094638ac44789dc80ff03e403f41078e62006c0828093012e277448f8109142a157c7958d6081e31cbc0c24095808a008c01a87310dda0c0406c801b020a23f447c88e911da091c12c81750e5e025c47f80f9093e0af40b988eb1846311c5788c9d0fca0cdc19c8ecb105e14546db8095155d025e3988093020d011601180350e621bb418080d90036025c15e8045121e247c48889290826124c25f81ed1241011615e86ed0602006c022896112d624c42e38413031e3a12022c7310dda0c04078813d033608445c38493008a252c0f68a28808b) (ReplayFast.packedGroup 6 0x3ee42b483db00a6394a056c69f145a27ac52580ab81f22ce2053c0250006019e6f685c10141013e0128029004601a418887b1009e00140d880671d9e13ec285800b03f2088413589f5122e022a048c25d0f3101b6228879c809f1a7c4344027804a0a2400180290dda0c04011836d020a12fc04a870f004e02dc176803502ea02840d985c11d7601141df8a0102a203bc0268e3c808b181c6f140278006041401480250046011405085cb004e1bb404a873b097e104c227830103663aec5a28d550a262bcc3468db502a213b4058804f06c60402022c003004a04140148023014217040224063905e0f32022c0270daa1bb404a873b089e12fc18081b31d76018c6da8045172e0eda031c6d5089e1bb418084bf1bba11cc28983a50a4e26bc55c8fd51ad1013e36a804f182d01166ee8db5076e32f42a4802f0d220a141c340358d3e3032013c44f0dda0c0425f8ddd00d2142c3d0802701c60e1c1c48f18804f113c3768301097e3774034850b0f4213ec18880950d86009c5988389076e06c40058067113d009e0d989fd071a3c02012c003056600a4001806d017e009405b8027057a253c64c80ad0165009e3768105097e113c04a841308e61c3c39d82bd1262253c64c894b128a0cbc0ba869b128e0e7449d8f35078d009603680bf000600a401181050daa0af4498894f004a250c01388eb018e00d41968063008a2512031c6ed01e900d64a189310006029c4a28035008b30fc6af40359286127c393816700061bb41808023066e0114267893b076a018c4a587390b8e1c1c16d8515129214d41d68035104d011619c8337093e1c9c17e816701f224f400180230826252c0228063127602442f8894703663552048ce631d6210ec4398aaf1bd5018e17e849f0e4e059c49b888b1cda302c2f385f50be217a44198947150e06cc670837f140a252432a865b1b9a37ea022c5cb0b820112013c88d0daa01a4188802706c627d4081826b00c6024411081b11cce213a048c1f91ed1009615e894f020a035c012406d800600a40119029012202ac196800300461bb408282bd1262035c4a1806d128a03d639d848480db03e40ba806c81af0af4446893106c60cb43768301097e113c04a8da10dfe251424580ef020202c423984150f4223ac5778d5e8123000c0148023012202ae05b8dbb015602b415e80b3926225144a1832f02ea1c9c62540ad8dda1cec22f40ab9b761bb41808105012a1c3c39d80ab057a339c1b68931064e23ac1978c090fba1f7c71d87d10f362a840d982cb026e1b740f58057192102ae22784bf057a24c44a28f69065e05d41bc87df0fca2a846ae869b0dba3cd44a385e71d39024600180290046081436a82bd1262222c49e8937004a250c01388eb02ce0bf405389450e4e127c75787890f161e345f3879b15421f844158a67026e1b746af837f14c6024419b8ab514e1029e49886ed06021cec5cf84cd111e30a42c6893b01562522012c2bd0daa0db401282fd004e23aa012c2bd097e104c4a58105111a36844a2844f0daa1bb4180802508e6105401388eb15e6144c2938c1709da35a4795804f0d1a26bc5ef839f008b251c022893a809f1a4416f857d03e6192a013c88d00d20c445eb8f6907fa07e40d8806705aa0884767811f1f4d009615e84bf0826252c082888d1b42251422786d50dda0c046da8f2b014e23ac0bd80ad01d200940178af3004e021403d852917961c341f1864b127632f47ef8e6c804f03a401380d70202022c0a8826b009e104428940ad8daa029c475844f097e1bb41808011050a02c405980ad0d22054416c821d03f21e7475d89470aaa17c42c0817f1cda24ea06bc6d504c607cc05680e9020206c401381510a26106c11240ad850a082a053c06906222f5c7464095897e024c6148ebf076e17046fb406187361e72014c0030036287c34f801b1e21000e00d80030db601844a68095005101361978af08053008c026870f00061b2439a8a370e66293c030894d005228ac056896d0d66006c50e86e5167e200c0d98465014d02b624f8175003628744e688b501f203ac085833706721e3441588030a76298c56d4029929a006c50e8029089e1ac436488030dca2cfc053c1b3142238144d8406f83663c6a014c01b0d621ccc5278735146e1b6c387896d005202dc0378095819210a2037c32f05c6167c3f2882f0fc21e343ef8a730fba2a5c0ba801b143a2734503828b0d46065c5208b7f0272292424984bd10ed00a638780d70052242417a801b143a2c7435181971482185c50883f5100500a6189801b143a113c3588105065a142427c88030dca274c0fc8aad05aa02e438f848b00521242030c04d0006006c50e86c90db6008c15481af063e25b40988061017e3be438e868d04f610a405b870f0e6a28dc68d87dd0fa22a5c1b68105025a05ec17386c90036287427c88030dca04ac03781eb059501be45b85e504461bec37e864704d6022c0af829e80c3008c00d8a1d00060aa44b686c9035e04c40268735146e05d40308a2b01f201b624f8eb680c30184011801b143a000c36d806d016e0b9c214406d889e1ac4364806d1df10186011801b143a000c154896d0d9206bc098831f009a1cd451b81750e1e0de43ee87df0fa21e6c03080b709de0b2c0f584f900de08a402b813680df186c791406d81ce)) (q (ReplayFast.packedGroup 6 0x237a168ca4b1346006c2868a1884c3216435e42478bfe1834005423b8d76000c46f423986b634d20b2c68b08a605941c542258e961baa110c54917f5087e2e183a0843b1c8c0ca421987261b2c4014009801206b469942118b7a2db2107c6a71725082e06e85c31f762f7c0d3838884071a5449242018d461a6452041d78d3222320d8c2bd0f25025600d810500062884517809514ad06262e081b1170e0624280819c836306c42a58b9083632ee43028b9083130acc4aa8b87023e194c1628b050a92232c6528745036206243728bb8831315243548995096a047c21b89ab0e36194c44a8bdf057a24d410083b5089e0624348849512e60d140f1878903ae1f2c63385150a6108062a486a91afa092c0ea8d92833b26544d5899f023e268c1db8d851bb226720c4c6ab0dda14bc07e8dd9076e0af449a811f0ca612fc61487571196265425a871b089e22544cb8991104e20cc0f187c50eda14344b988f102d203240858e25021e03bc025848b177a087c196834b053630f40ce828b05c20b540f58188833b06740cc89a11b4a24520f1c3451af5075e08f871b097e113c355882b0a1a23c40b480c9079906c636f8756823f06c408f4131848a179208fc9a50d760af458685c7126a047c0988995099e2cda098c2bd126a3ffc15e89351676075c4ce86bb161a232c15e893503c626ac4d285c7023e0acc4aa86a5133613344cf851b01f2124c7e989a3075a11fc40c876d0261075e35d8b0d134a171c08f84bf03ad07b60648eae83c72694352899b1676063e35386ed0b72063c7a041c98b7627e20c1c4cf09aa393a08fc1b1134a232c08f89950392267c25a8bb10d8e3afc4d186a70d561ab44ce895501f20eb40c18819057a1db449a81230d3e26a4098c50d02623abc47841c9857a24d459b85011ffd047e0d889a5023e111c0eb889907c2078c1b3411f839206c408f89a503da2e4c3408473073a2cea0f6c12303622e2208fc9a503da26840eb811f03c9075e0eb899a83db1a8c0e441e59ffe07220ebc2bd1685048e09189aa839b09e45b841c9857a24d20d8c747057a3a020d0cd4512a9066e0b480f91c6a0f220cac5f706061b720c2c6d70d21060e28d847e82ff1a4c00041738236235a0b1c3091edd057e08b8760812b0acc04a414f82de0be41bf414b89f23d8a0a1c00311c505063658b90827b07ec16b41398002288400d88e682630344064899b0a1a23c2095c2d3048a07f208fc5b90c1611c423685610cfe2bb2080c347059608e437840f58b621abc5e040e38b7a269206bc6850a9608040ff824505b1034e34a89a6819b1b5c0aa40c388f611e407d8cca8167127c28d881908f603e41598954816316f42c540ad8d2621a2053c5d91352245417889728143270c515814311c502460e282a080ff0ce40b1404f8d26000a01ac32f186900a6001801b171d000e00182b30046000c012804f012200a415e86ed0e621434364830106da041404b807f016e0bac280803509f2142450080a1014b06cc6c940a19d26028424f81ed1d0900d64b2803501610286673890111da1cbc049c0f9009901fe37687310a1a0c041898f3b0a023bc43048ce709f23b9c1fb8c8b00fe3c12048c029012202dc159850d057a23ac08280971262250c1978c35152e1f74604872f0a022512048c73106260af479d8ef10c123b4a027c0250046000c02782b30dda1cc4014850d00ce0a241808105012e02444b589071452066c0b3807f8192127c03f40918e621b2437683010c26171c13684f90ce6142431c8a0080cf3cec27c8d26809f000c1598023000600940148731040a006c08282bd1262025c6d7823b12960844309826d16ca13e433984110c72330a014c2b3009e006c36487310052019c04880b7057a028450a8941020a23f406982e70926059c4da89ef0dda0c044b0832f00fe1a8c2cf8a13142e1f743f080931b4a2a5c3c689dd0e7e2862050c01b1282041447e80d30926059c39886ed06021314509807f2085024639882bd1f9a2de2033cb87057a3e82027c01b0d921cc401488fd0dda0c041b68a1b20860af475a85c70566104c1898b65027a10442a081410a22112c020ca7d09d500a6191850f1b161baa013c17518a1009600182b3004a0db40138041016e0bb4014804f1c7a0cbc34f8a5114720654516404f8052009400180230e7202940504029804a000c01484cd00cd0106013802500521bb4001830100461b5402780a7099e0ed40568e3d0122010405040ad8052000c05384cd00461ce405280a10049029613685c703662aa43078cf90a9a19ec77180a500fa074c0a54091800600a426784cd006a38840484035899a0a24376801b120200d40c28202814f009402786d5004e000c01480230dda104c0538067015a0282058c901019202ca056c36d13960c040d985c11aaa3afc1da870f006a010404888ed12de25ac4ad80c91cda02c453f40418b8206cc0228cbd0a92162477f8ab900820e944d740919bca339c1b689cb015a032406680c311e6221447c88ff120e3e0447b890501f236a46a480911789029e00180290826009402786d5004e0a2437683010046041405f80a7014206cc2e08ebb016201145048bdf15720a1407440b399ce1bb4180803512ca288c75f807f0b963792058cce7036617042a483b9016202b471e40b1873a) (ReplayFast.packedGroup 6 0x210c645872d07ee04141ca85410a721acc4328857150e3b0a019c0050fb60ff400d884310ca1db4056851d19161cb40ba8863105e14d4543881b08da0de40a6803306fe08cc29d809f0f02207c3be879507ee1e7c099810b015e138c291811d0a421502236c00505c2006c421838b071a0fc41fd83fd19160fdc17382f9194e36ac40b8fcf19ee1ac442b871d107602fc75740ad8e3202b428e8545000a0b8400d884310c620bc432876d150e0ff41c48c8b07ee05d429a83c919e20be428a883b1b56205c38e80bf08da26fa2a2c005015a006c421851d0e32218c4178865150e0e2c1c683f107f60ff464583f702ea35941e48cf1067620ec65388570d723f3a2a0c0050036210c1c5838d07fa14747e789770a72216454b8ad1006a2efc68586c9103633ac6454539800a006c42183fd1916142e396850a851f1c6428540ed800a219c00d884301da14bc40d83f107f60ff475e828f0f661a4c6458868851f00141808d9481db03b4281828f01d103b614780ec8a5314bc645450b8a161af2290c6b30d62215c41d803501f22be228ec699109d142e002858d070e0e3434a86991042213c0db8564872b219c25889c70a02210a175c56b05d508862b58394833b15ac0ce41878442061a07ac0f5030d13ce2b58ce886df0dbc0c34495892a061a277cc29030d13567e9818680ef01dc0c344c59d06061a261cea5030d12be5bf818689572c440c344a99fea061a253cf0b030d12665e68186892f2d9c0c3446188c2061a247cb6f030d122e6d1818689132b2c0c344859ace061a240ce19030d11fe65e818688ef2e5c0c344699afa061a22fcdcb030d11266a18186848315ac120424b8496061a221cb75030d10fe6fc81868877303c0c34431983a061a216cb5f030d10ae6a08186883337c40c3441399ea061a202c741030d10065a5818687e733440c343ef97b2061a1f0cbe5030d0f565ab818687a72c140c341cf839e061a1d9c3b3030d0f4631f8186879b190c0c343c78c6e061a1e1c551030d07460e88186877f169c0c343b98d5e061a1dbc6b5030d0e863548186873716c40c343938b56061a1bac5b7030d0dce35b818686cf16a40c3435f8b5e061a1adc56b112d0d562b5864a83a715ac0e943478b0e061a195c585030d0c462c4818685e3160c0c341d78ad619220bec56b14bd044631e81868107153c0c340818a92061a03cc56b077101462b58650807b15ac1db400f8b4a061a006c0010006206a002c03d000a22fc00080511129001601e88b7001e0014006805110a2000c162888280a300f416188b6807b0bc4007800d000a00f44548501065500f6028803d001e0014006872d0e521c5c44a88b3103618045f581d680a3003c0068005065613e41aa404384de31f201fc1bd0a963d6201ec083010201e401e803f0d321a4c34b888d11762c2c02880430d7a124c18880df0222143428082b702f9010e03c808301021a5c585869311761a544568699111a010c01e858d068e0e741ee83df09962f2c2c6860b16290d1e34988bb0d2a22b434c888d113616842cc88b316ce22c2188c00f00f2020c040869716161a4c45d8005001a14044e3405180f2020c040869716161a4c45d8695115a1a644468311001e00140068865150e01441a3885106b60c3c18f832112ee2224411832f0316346c459877b11510d6e007800d000a1a644468695115a1a4c45d80790106020434b8b0b00a20d1c4288a85103601e404180810d2e2c2c34988bb0d2a22b40078005001a1434284850109f2208c437840102de1814375873311661dac74e889a868f2a140078005001a206c18b873715d63bbc30284f90801014602888950d320ad4446405190b22b44188833b0de2188434a88ad00a222c42d58e6e80a32b4418886f30a2a2a5c34988bb0d2a22b434c888d0086003c01f8ccd036e22cc15d8d75088619fc3458c3500a10c461a3831111210d562848400868f22dc159889086571a5c42143278236210a188c2a903ad0bc634988ba85db1a7c5d042d58daa1c1438382ed18be0b5c16a82850e3d0bb600882830e3e0b62175c24d0ca10b4e18c8eb285a31cbc7968c0a847706cc79941cb89a23eea0c3c1cb13460b0c0c389490d3229220e5c1cb1492000452682c50475072e0c386991291061e1688a491f62061c1698a4b0d9e0c3c13b84f90a12143477e81cb01ce036c0aa81fb1061072e0c3827705a6292c187829705a2072a169c2d305a30ad44d186bb00020b445264187856a268c0c38001149a2924168c2bf04750a362a58efa83df16ec5dc4187830e28cc7d886930a02292a0c3c187092612dc24e84b30952237c51389e51432037c2278473073a3e5a0c3c2b513461cb41548969130e1a4c525832f13fe271445782d105ce346c34b87dd0fc2286454b87d115aa0a7c14e86bd01de070c34a858d05960b3451e81eb030e044c08b8119052a0a347eb831f05d6249c0f78c93106200641d28a7b1e3613e42018efc851b0a5414682eb052e039c649883085d71a3413c8565074a20c214ac27b15290a3614a8fd7051a2c1a168c2b50d260b4448242e3952e2a0a08ac11505990596228846902c90b6e28a832d028d0b4e3498a48839729240db8f96828b0ba4390886501370cbc5438add0fae021c1bc829d05960514118809b0f56072a168c2d10576))) (q (q (ReplayFast.packedGroup 6 0x29671f8a1a80c71a7c026c0a50d3202cc0008a5701fa04e44738a59009a10c403183b501fe294c26a8c2681ff13bc18086530d4629141df808104961814235844280c7000423a8094809b1a64059800114b203fc05280fd0272008c4738289051e24340648063089e2a140268c270002295c09c8a850e86294c0f883bf01021484091881b074a1b9422141238002239c01189ed096a05d4140828512e202dc5b6832f072224ba031c00111ce05d43518a45150a02040008a2f0e1e295c180813911ce0a240318255001a114c0918690851f1a64059800114b203f4286813884ab1d0c0f883bf01020e941da814185e2092c2eb8442824700041428281016e024c4b8406383e20ed424c404d8002295c3a18a530e1e0c040ba84a9051e02dc4b88093065e0134517837901de12fc1ea87e10fca27b43c6806281ff1a6407e80b30272000409140a58d3203f405981390002048c34c80b30002295c05289ed01fa04e4180814114a603fc61c41418d3202cc0008a5701fa04e405289ed02820a243298757184e07c6372854f073a16fc2678d9d0a1a142427c8a08814b050401180b301fa1a6400088e702ea295c25a869f14b21d0c52980a501ef096416840a58002295c52c874314a6008c47384b50e1e05d472082d1077600f4011800111ce05d452b813904ba09543518a45014a2034286838f1dfe243427080f71bb228ba07bc0c90b2e10dc25a83ad16722a646d380f70fea188c72888bc82831a64059800101fa04e401188e70d4629140918c390002295c286890d033a294c0a081a1925e13e428480a51d5506761808aed0b72142427c846b17a63aaa0a0c00114ae308c3f080950f1a0acc0f6897082470bd44cc850d121902ce34c80fd0046269c46589ab0246047c32981410eae06844d085c10166067465784cf00f207c436340b3856625541d083d3086212fc4ce83b501f202cc2348add1899068670b8141824605040d04077868a01da0d0c02313561a644d380fd024610ec05b81a1097e0e2a0d0c8cb023e1c6c4ce82b3034110ee07e80230d32269c09189ab1196118413e89550a1a23c4064843b097e2674059856b8eda3aba230c1230d32269c08f89ab004610ec26784bf132a26746c283a108c110ee34c89a702460e2e0c48b3a829b0e74268814c84c709ac131808a83f30edc1d98db483cf07e4303822881eb16ec5a240dd8786073c07a40238046079c06e89448397170c5f940dd857a1a4c51b4055873a015406e81cb034e06e403c838b089e035423941e78d3e008a09fc54d0719024604086908047008c4a28091027d04ee305843a818f044438140918046251415d8f9d0ad6267c46d801b142a28e40488c8a81430be460d40918ad6267c46d801b142a02842278023128a06dc2b8872b14723c6c302839d030e27844db803d0b2a1af442c88650a1a11c42358a9715a22a1c4808ce70552259409d857b012203bc171848d0a2a1ac40f38a3a81231af4432876d10b22a5c5fa810d018e03040258091114d15ee12a833706f904ee19c8d310276260c74789228143008c4a281b70ad6267c2b8872b11b61aec51180a10af616341c985c30d7a278442c83ad17ce0aa44b280f908f915ee46d801b142a15ec51c85650ac60e8c30284f91e0515ee51c854b191515c60118945147215c42b5899f0526236c00d8a15146a1a5451885bd1ba2322a2bcc4bd07a915c646d85710ad6267c0118945003628542bc8f451f3e0a5a2b8c023128a28d42b88a388af328e40118945146a1a5451885778a9a3bea2b8c68d1df63e722b5c023056a2512011c0232069157e3658083078e17922aac6051d3915261cd85488aa3069c78d45498e9609bc30083c70ce5082e268820a851f0f0c1b9827f0d210586199816106f108fe088839b02bb1c1438186731e720574139823f051e0da2011ce5b0d761524011454f8c0a152c7fb454980020b0c4cf402394721aec51d8c0d150a0b1446d80230a92000c4cf454985a6322a074c5cb170d008e51d82c511b61aec1618023133d00b601680e88a8f1aec16182c5134a2384000800314a515162b98d791079150615a894a8a7300440fa806902a914a615a84c68a43113c1db86908a3b1a5451f450b8a1213e4692446d94a205963498a4e800b00140b241e3800a078a105c0050415089e002822681bb001406e43fd800a3d9a1fdc0051cd10fc600289ae870f00141c3438d800a0e321cac00507f50e2e0028b4086cb00141c54327800a233a171c00513650a3e002836484e700144fa4233800a09ca0a6c0051611022e002808a823b1a4c52840ed934a3f041618a4e815f12f424340ad8192360204fc025056a2142019c00507fa3c3a012c00506da003443386ed01fa0ff42948326801b00141f883fb07fa04140128869001a1ecc1ca8033015a0a3a006c6bb0019009634986db0002009440d4033800a206c00d884307fa147401980af07ee0b8417382f91b561c7440b4033803614740828395103602fc6948033104603b4173809e81db0e54076850b10dd02be002801b1086147436483f107f60ff4286809f194e36ac1878155052e1c74536808506c204a4725409f800a0ff400d8843191605d439683f70a3a1b24082839507160e2404f883b0d62342c5df832f1d86051c3ee851505c5027e00283fd0036) (ReplayFast.packedGroup 6 0x16743058b8e8b63167414482b9143a16be2798b8e8b13167424b8589143d16b60828c210e5a3472250c503094116ae0118503110d16a604684208b4f0c8418788fd185a25fa2d2c321061e23f4678897e88470be46034117822e0464211459f85ca2a6a130c581171e0c7c2cf86eb0d7609847e2459f8b12287c30b859d942e1a542c04593865a30d22c5c68d04f609e40e588428b130af42c145878006235a2c2c3b707661c2a2c1c6931439160615e8a1c8aff05fc4cd457d950a24e228fc2bb11ad13ce18b82610c590ae615c8940894334fc44341e980a607a21bac37306e91226011850303e11206011888684ab2504187899304aa1442212c27506e61a42063c3b9018d04a60948155010a38ca026c3b7089e01321dfc595184907de0fb8609044509564a08887061a09dc5d78099861a026469441e1800624ba04fc935013e18145a18b91133506263b083be82371884178409f8b822cdc0c48fd1172100c654281e1013e098435d8031036e0b0c59b8254813706dc08d89408043008404d414580420512067c021019d108e0108a7a8843008428f441f804229c212fc02104bd0d060108340882b008457a43eb80421d8a1f4c0210fd50f96010876887ab00843be43bf80421d921c5c02118790dee03b885886eb0744244426183c2361c0db809f86ea0a240f0809f0586361a04fca85013e000436686cb0d0a09821baca85013e000436686cb0d0a095415a8261934e33042e08bf684ab24d4161894c841f1a5c48f409f83c22d54342809f0c2a10542b3409f950a1b343658013002a002c04f41f19982004c00a800b0049078636586cd1dfe1a140f086e10ac1078636586cd1dfe1a140f086e10acd03fe2de8d4a816706dc58c40af8c52094c3334075810206dc1c9856280e706dc6e840218042282c12a8693140d01c61b38081177101361d980ae80431614250899700e202cc0108a0313ee048c02683bf141e1ac42828d3e809b01c4281837a8043083c250899700e202cc026893d084a108420f86530e5616540108a0f0d921ac426585050e0e1c0c12684f30dd60c7c48d8259106d0086250899700e2013449e802103e101c6026893d00e20ad44cb40718b0a1cb407f820f07d60fa41f2807500e601c469d8697105627bc56a850909f21af434a838b0b1a1664455854b0826276207fc04d127a12dc1ba40b38b0a083c026893d07d60fa41f2807500e601c434b89ef016616342cc85950b2227645018b6b115502ce07f80b3132e1cb44f9849d04c102ce4f980ff093a083c21184210166083c2ca8a03041e013449e83eb07d20f9403a807300e20f5207fc0ff0afe281a1eac58d0b22297445540ff81fe013449e857f140e000450782bf090109861ea82608943013415a893c8903000c46943d5884610846e443758576234a107c3eb07d20f9403a807300e20dd44ec804d127a161c50786c90772083c501873302220af43818a0707aa12cc25085050e250f56026893d0b0e283c1078a03057a281c216832d0e661b241dc81110e060f54187897b07d601c403a807307ca0fa419089d5062e265c240850502de1cb46848833150e346a240c04d127a161c507820f14060af450384810b01083e10788d306ea2764026893d07aa0c3c4bd8317132e0c7c48d82e10afa0afc503457d84b216843958d1310aa2a1c043895d009a0aac49e420f87d601c403a807307ca0fa41ba89d9009a24f41ea832113aa0c5c4cb831f12360b840b3820f097215f450185a1183515f6026893d07aa0c5c2c38a0f07721b2439986e9047d083e026893d07aa0c5c4cb8587041d0f5612a8a070b0e283c364857d07aa3bbc37584f90b060e2a1eac5890b020dd44ec8587141e1ccc50185a1099612cc68383d51a26343442645898b0e283c364870f1dde1bac2be812309f21ca41c586011405161e026893d0b121a541f583e907ca01d4039807111560dd44ec804d127a06dc24b81871406179c2c38589857a281a2c3c423084a107c38a85a115bd0f5612c84af12350dd61ba83d513de1a5c2c243d58b0a0fac1f483e500ea01cc0388695115602041e9841307a9161612a8a068b0718142c0c69513f515fe091857d8d2e27ba1bdc02307150dc6397837a833b0bec1b8418f831e06720b0c2e702c115c63978ca0831f1d0c0c745438b7a315a29ec1231b59018e3a5806285db1b6c176452f8a5e1d5226fc52f09bd136e29784da8a2714bc28945118a5e144226ec52f09b9136629784d88a5b14bc3ac452b8a5e1d6a225c52f08951136297844c82f714bc0bd45258a5e14b227bc52f0a55008e27b802289eb13d401144bb8976008a223c4470045141e29e80228a0b149401144ff89fe008a281c50500451406281802289df141c01144d58ea6008a268c543004513363a4802289971cd401144a9899a008a24cc73b004511863a680228877132c011443188363622031c7330e92018a209c60517710f5627c838a87a7185420943bf823627ba1c5c0150026002c3ed428f8366061a12ac2c511a61aec1618254809b1a7c0264255932e0004107c003141d07c6011850113dd013602686a513dd01360268699140e283c16288d3000603fa026ca0b0a021bb402686990586281a059cd830165048e280802281ff0b0c4cb405589a2015207ec739041d02ce21084250ae5)) (q (ReplayFast.packedGroup 6 0xe5c48c8107044d0f9e49289291a1e0f9c2bb83a5102d0d9603c834b077a244403c820f08f223a42868364841f01e4091820e88f31cb4761443d8092012c1c54433856a245220bc54d05061a421fdc699169d0fae03c86990576243a08dc5e70aba156c08d865e872f01e42598123072d0fa6059818687cf02cc63843e3806202421ebc73706123bba1dec0790d320aa448743b18a36048a1d4c54d04c10e5e496869300f10d9648f869700f1061634c80788107020c0c243518752114c1fd434d840601e21a5c693125907863028aa480f324ac16181e100f224520f0c8c3058a24aa03cc00103c101761f184bd00f1016e02d805d022d0c4615888e306220abc4d343118002000c52b40878d7a21945438087183223ba150cd11121508de7b5894d1e922cfa118c317166908b627384f6842f36cc50e41c388a60d920cdc205064901862c680311a42085c2b18569169a1664346854b00c2279a097c1c30b1a18842b683b706a102767c480210d2e14f2010c03700420cec04e8693056a26a204ecf91006f1a6401b8021068a02dc196833b0d2e1c5c24e812f0d2a066c1a5834d013a1af411685a11275027628d885910c62f9c4178479013a37f4665403780420d1405b86bb0dda0cb419d86970d321c5c24e812f0d2a066c32982b5006d04a60098015025100de367899b126a14b401b82770dd621145c8419b833626944d084971269066e367851b0612089413b82310e96286c15b850d11c2066c48342318612058c63b8516844b252c6918224845b251c040858d12823fac5dc41cb8372072a04ec09d0a69085e0408562825f04bc07c851b093a1c5c23d881917ce205456e885910f60a8435e856d1aa105e63a589f8825f008419d869901862c5c46240c3856a0aec4654037861e0c5c4b940218a36127438b83eb104e0f5c1f483e70e2e0e5c1f58859093a1a4c34c8b9b11022b7414e81c30d7a146c43f87f708f20eac2b783fd0b1a0d1c14f80fb006e1f5c43c88270f6a1bb435d8ddb0a6213941de80c3076208b411b82310fe21fbc3d28809087a194c32c864d0d96175c04185e106221a0c0bc82e100420b2c0a980b7025e085c5a7417982261bac16e852d016e0db408c817887d31c5c24e83eb10b22e6c4408add053a070c35e858d0a3621fc3fb84790ade0eac1a3862108ea39dc43e8695104e14c41de80c3076208dc3f687e91082168c32c84330baa0fa2010c2e10d320c6c18a8321016e008449a440f857623821fec8e50576253a1f5c7171b190f5e6ed809d813a14c21e5c3eb19550e9e3918c6886d309ec78342d39356331454282d31e110d46040832a8573018c29642618b862d120a8c2a902a21a4c61741b1824628820a8ca59057a295c15d88e702a2288415a89ab04c21c3c4b881b1036e00c409181750a5a35d42bb85bd0276182c33f868d0ad20ff41ce829713da0ae42cc87e115aa2fba15cc2e1061e2172130c2b5135625c415e8a5702a2288413082b9131e0cbc62182bb11ce14347848123121a12dc3968d1b0fc21a5456a8a450d7a06dc302854b0ee10ae615e8a5702a2288415d88e71df224bc6278a5906a214341878f0902461bac48684b702ea18143008a4514a6166c05042618576239c52b81511442036c073847104c20032149c1fb01990986510869314b23c242a88c1e82a30aec473801b13560b0c60940a596aa013e15d804f04c20ad4052899b0572179c2ce8a1b123e17dc50f80310dd60b840a8830f064223f414985810b2a235c2d68c9b0b5634f42a58bfc857316045c782b905c216740188321061e23f428f804f04c20ad4052899b143605444bf8cd9144216043958595123e16b464d8167094a0dfc50987e30a0a1ac43d18cdb0e050ae62c08b8f0b02013c50d82b5133609840a885950b3a247c0188eef0dd618142d5888709fa23f4612851e82a316045c7859d02a206dc1c9818706de181424041518b0216740278a1b04c2054415c85a113ba0aec0db858b030e02041c98565082e1ca448f82a9056a266c0528693143e181444384fd11fa053c3f0878d12c2235c37484e9052e07e405f8eaf14250ae60db818701020e4c2b284171436247c15d88d7056a266c3498c25143e23f40b8c4fd1f5105462c086bb02e20ae41d9815085731aec15c41718b021aec0b882b98576136a0b8c59d036e061c04083930aca105c2c086bb009e0edc17885d70496221c69c858b02a30aec26f404f809e026e1548960809f054450f85b10136013c15c899b0d2602520a8c09b1442013c50986b1053216c42ce860b00621bac1908241074e06dc15e85bd1aea0aec2b4843102ba1a2c288864109ce13ac1b4815902a205c426f43a78d62008c28284a0809f013c28f42b991ae0afc2c1404f8b62266c04d8a21009e000a120c60b074d013e2d8899b013628842ce804f143e182c01886eb074e25fc01a8a970fba06dc2de85a71ba210c4396848081370a2404d82b9143a16bc2ce409b8dda1674144899b0b6a09042dd840f12fe15fc50f81c9064223f404d8d751ba215a45a6843118c2122444383cb07ae34dc3858a12881f16d42ce899b00022e3c1d3c031061e1baa120c99b000216244ee85990b3a16d438c86ed036e16f42b48dd10ac60904346840f074e00bc15d829711ae2fbc4328a870b4a2e3a2dac99b0002) (q (ReplayFast.packedGroup 6 0x6dc28e406794a6018427489a51a0a03b403381288547151c15186ed0036286c1b68acd06ab01842a38a4f0d32252c18786cf0dd6142c302851c8547151c52785291349018603082a30a810936126835480c3151c527851d09e2151c52789a50d32252c2368989081e13a4483851912d6151c527872d1d861f8456a8699129606dc25b86930d7a294427c80608a33151c5278699107d11b62a38a4f134a1a644a582bb11c2006c50d81230a8e11b2278c4f11435141e2a987fa8903120451f44f18a8e1e0a274c547149e14a42a38a4f023a269424188e10036143450d44838a8e293c15d84c68547151c15144818a8e3efa177c0311ec107ce0f9807880ab170c02a4241870e11ca104c4191189045e17782090bf2045c167423d918203e447f414d8d16345c0a640098a96133454286390bca09042be800903fa04ac11e87090a0e3b6a22fc04f128108e611c807888270c3c13b8eef0dd631dc4228f3c88171a5c35e8b550e1e013a1fcc2791dad088613b8fcf04420b721ebc08711950c7e18f8078864b0c9415988e2864b0aa45c641d7864a075c58d43718996118447383711195075e0eb83258246235a0ebc45d039506f6170886510c62a1c417837f049e0c920b9c1bd00f105560e0836717e5021e0b9817f11ca201c0aa88c90b66231419a837100021c6468d8a91010d055600081551719021e0bf88e506e2075c000871902e61af42c6869511ba021c039814a82ab05fc472830f04ee1b3c0b980010a1a13e40a58155052e06dc5a4415584ee036c33a81fb02a90dc60008b47024605ca0ebc00102e6075c47083710296180409184b311a23a745a4403f807e01e20ebc1d706e32d1c00041d780022d2432981730246021e043862100021aec376836d0a5a23840b98031069a0b840eb8081095e0e4c03c8bdf04b20dc4463848506e6074426183a1889e114c0e183b508be0ea21b8c0010e323bca0ebc08702e6000437688e103ae181474e850d11a223040b7876a810f00045a380010d761bb41b6852d02e60d3404384b311a20fe40a5434d852a052a043c001010e23041908b8c810f23840008b8d02de04b417080010e3205cc18f830f036e01e446482590f2e0dd41f088c711a2168404343258dce102a16ac60f00f1076e34f8b128397235c15e848082bb0eec03c86bb02720acc46385c111ae0004464832f02ba238412c8371118240dc287854b0c0a3eda0aec7310b820c0415e80310c161eec0ae83250c7240da0a0c46b0ac104a61848aeb0d9e0d4c39b83d705aa31fc341895909f204a209dc67d0d0619fc1d08521145501b60fa81db192500de1de803709d2361a01bc34d0b1a0ef44a689510d26253c59a8d870276252c2d085951276020403883d30282072c2098ced00da13d401b893082770ef46c38123077a253459a860b0062361c4a887190b1a13c449d8599010204ec1088c5d034e213c0e18485126200dc19d8943076e120c290828512662bf403b8e9a89e316341ce8bd309d71424769434d877a2534349894f069a16542cc85911a4624ec4a38d8709f23a74750434d877a2534349894f1b0e16341de894d0d2a2cd41a685a112763fac03844e9877a253435e87210e5a048c4a7434d8d92252c69187330699120e1de8d87129a3e440b7848289cb16f4803442b88563fa425344df948a00044d04347887e0f1c1db83b5068d06ae0d580788713005400580130711136e00d88dc89932aac03c438d87860e32258c8d90036284a250c1ed01921efa240c6a5077906ce0d9807888671ca465b865e82830e744a184c9076e0502216c345059510661de894d096e12c44a08123080b0ef45d04141810205021f5c3eb16250fee3008f7e87d71aec161800312690ef635d82c3126a00041de895087d33cec03c43e79e86041c3ee43bd8d76000c589439f86c20b5a121cc5f03fa090c1954397905a0b0c4844319863201e21a5c44f06950e0625d8ab286cb1464377434d88320ee408886730466057211fc73307721b24216823f070210121a5c4bb03c5030e1a586e90a1a030a1a5c6e91d3a2e42061c8f101861a640db893481c73cdc22540c39722152c09185630d3224d40718995030a030a036c03106e60d9c040824b1c4601b404842cd834e0ea2146c50d13360a3480482b512810a563658e96851b266c18d86db1c720ad44a086a3142e05c6018850f02e21baa143c9310042250a04fc9350d46027c4d0420f856224c2101c4b50966238a0f0c31112d904f636b8283027906160b4876a80f3061448780790865055e1cf80e708e5044e278815709ed02ce1cf80e71aed01e603c834b00f21a5c0594107953a29a2059c0790406247c05981071252018c48784f90a120a346594107923e0d341f588c3016601e427c81230a121b940ba8cb30ed63a7448c40b380f2080c083812300f202cc28688e902de1dac48c84f90a123a74659410780f213e40f08202816701e405986951a1d02ce05989130d9e01e41fd86ea816701e4349892d059202cc64f8697050d02ce03c8695124a1a4c496810700f21a5449280b30d320fa4487410780f2078434b84f9123d02ce03c8693125a02cc396820e81670ef4488832f00f20d943ee8a970d2624b414f80ef0fc22b543e886950d321a5c1668925121e247c08980b3052a0f9c2ca86bd0926) (ReplayFast.packedGroup 6 0x1b20a2c12511e2076c47e81cb028a2422093c125020e23c40ed88fd0396242409381458a9a0dec5cc412783b623f40e589090b122e64359817306f609d400285291eba1a42092c1cb121205145cc4065850a0b5c16c81f3024e049404584f104c6019411541ab8366076c47e890b054628441fa8f0e828b041c0ed88fd03962424349890b054212042be82a301e6208c3468588820f031c475810705762302083c107037223b447880c711d6072c484815310ca2a1c0db86931216051414b868d04ee3bec477818b120d041e0dc88ed0396242447880c711d6054c432876d10b206ac00881db11fa23cc05f80df06f623040c081ad02ea12dc34983a9021e042c48588f70aee1664024804b120e041c1c541b9818e0aa447541ab84e2076c29e40dd83b6072c48487210e5a14f448540c783961afa008c1cb12122e6447881cb1212054c42c8ad10022031c154839b01ba23b448681b906761c6463684c4818f0aa447681b90022031c138830b1a22076c47e88f106f6072c484815310b20e5c1cd858111de06ac11f868d0e1e01dc48640c791e200440e5890905760aa446088ed018e3e240a2c2e1039624240a98865150e076c18788ef065e14f43968d2c818f0aa447682bb1182076c0e5890902a62194543888505261a2413b88ef09d20514197890b018e14f46b2890c85270aa447681b90736076c47e837b052e07540db843f1206383c0ed8faa8023072c48481db11fa23c448383ab07d623bc125890b061e004413b837b17c60a5a008c8f1120e0eac1f588ef0496242c1878279002223c448383ab07d623bc0ed88fd12163eac231829287d7072c484815310ca2a1c0c58630875723c40e58909120e1cac0a98863105e216454b81db11fa221415d82a9118223b41cb88ef028a0cbc01a890b053e23fc077844f0af223dc29e817518610e5e2c5847706f7037c06d80e7001a19d2182c44f0af109c6485824b8396409a0dcc1cb12120ee41db890d013a23fa048c3b70d9e092c0dc81a710460a1422b809084970e4c04083b7120e072c48484ab030e0e3c302824b07560ecc47b84371e4d08e60e58909013a23fc1db8715072e054c040839306f5031e39980c70dd63bbc2738624843f1b942e18431043e14441f88c7682f316f40bc41db8812072e35d82c5058623044788003000224320d5c30b063e1bac36586cd150a0ad40f881a90609063e0d582388273039c2c4868d0a8d03ce13d80db0a8d030607980c10215047e025841e80831aec32982c3023e000402082bd077a0b1409c869f0d4629640c784de82ef1a8c1de40fb81f609c207ec2bd07790106162804109b6076a020c6ed008202dc07e818f02ee0c3c1f584db164d05de32982c3023e03f436487390dd63bc427c86010b4503f616180fd040a0af435183ea81fb194c161811f01fa1ce42d686ed0d763d0426c8475012a072a020c2b30081057628485a28083194c161811f0dda1aec020818f057a0fac0018b2680830af432982c3023e0b2435d858707d60b0c329811f01fa16bc36485ad0d4e1ce42e3815d02ee11b419184110a220104225415d80360574351820481fb03f426b82bd0b61135e2e28b8709ae194c161811f01fa1aec15e800316c20faa2dac8e50036287a2d8cb7d07d5136e32982c309b6047a2d7c8d1003627722d6c6530586047c35d80030b5a0b1439c86ed11ae12a42e38ebe8b5b0af435283ea8b4700542d145ab8b7a37422d3c1730546159a2d2c68d186508161028a1683b7076c47245a38026002c2cec00d10cd136e35d800285df0ba4049420589b6268203cc2ef00f10576102815c82530814094406d80da01e2272c4e500f1090e1028242860b0c1403c45919dba01e22c5cef900f10b4e169807884ab081412a41f783ee01e22c4cf5300f1079e0f3807881ff03fc03c45398a7201e2131c26300f10a3e147807888ff11fc03c4005800a01e223bc47700f111262248078891f123c03c423b847601e21e7c205079d04ae102812a8423084403c40d7840a035a283c50700f102c60588078814f081405341cd839a01e22c0c71d00f1023e047807880df01bc03c417782ee01e2022c04500f1150e2a180788213042403c457f9f9a01e2257c4af00f115f67e580788adf322403c43f587ea01e22b6c20515f906fe0df80788abb1ebc03c455b9ada01e22a9cebb00f101a603480788aa33a3c03c4547982a01e22a0cd5b00f114c664780788a531ffc03c451d840a264a28cccb100f1064610281908a17353403c44f193a601e2274c205193d120e1028c5e89032dcc03c446d96ca01e2233cb1f00f1103e102861e86ab182403c43298c0e01e20fac1f500f10c8e191807884d309a403c41ff840a07fa0fec20503f908a6114807880cb019403c431d8c3201e2111c22300f108ae115807886270814194430b8c2601e2151c61700f109b6189807884d70c2c03c41a3834601e20ddc1bb00f106be1358078835309b403c413d835e01e208ec31d00f103b636782d680cf1a5428b4017802e120c47040178a8e293c00b811c80c306a403c401780c2151c52786cf0546294c03386990036252c50d830f06aa04f437c80ed002e1204233841681db01842a38a4f0d32252c13b80ec827b0a8c03080670036286c2a38a4f0d32252c18782770a1604f400b80ed852e))))) (q (q (q (ReplayFast.packedGroup 6 0xda42008843110e115406e417f80ca160a0b8c065201104be09780a580ca2874003811b171e132c052412f80ca28744ee84b30e5a001c08d83b9005e0e4c06b8017086e168435e886107e609640d9847f011a061a06bc065143a00bc3498b55092e287a066c065143a00bc0188b8e80cb001c08d86bb00060b1446b402f9f8a2874003811b1c9a1cc41a7845e804707cc1cf400782fe000435d8d8706da287c011812f12fe05b40038a168047287c097897f00021aec376836d00460c540178941057205c2017c0010d762d4c50f812f12fe008c18a80010d760db4376804f0a5a143c13b82890b2203842bb82550049008e011808705762d540004023943e04bc4bf86cf00021aec376836d020a1a644a0845f061e14b401181a9055204f42c5830b19be08ac1118541083a01ac0f9802500f60dac032402380021a644a086bb06da1bb422f852d0ca604bc4bf8277143e0c3c5a98023036e15dc30585bd04ca0a5c6e88569086207fc0178327110d008e4a081b705520c3c13b829708be1b3c00b8bbb0c163bec24b85770b7a01cc5a68d29086215a44be8511005e0bac19384ed1b723dcc1ad80d707b2119a003c1b7009e122428186e50046152c78d8563000e3b92011c277061e122401184ef019a07ec42181c108b504be000812f05ca0b9c008836d05923c844a086bb037a287c09e8b530dda13bc27e850f0a5a16ac0f8412f80021aec1b681bd066a287c38c86ed03620ae44a081cb020a359425b87dd0fc22a5c5688ad50de22e6c35e84b116a604bc14e809a8397000435d836d037a1bb450f81b10572250415d80868363287c0d880010d7606f41b885b3202506c650f80010d762d4c0008719036222045438cf109de00420d8c00100121aec1b681bd17760cd438c86f119fe1884257839301020dd412c81b106ee1f7454b807706ba0edc0e5414589ea10ec1ce84470b763eb45e984ff0711038e282811a81a3032406881448147038c33840618daa07d429880610452028c139405d80ba0f7212fce99002102d62a681ad168900b60c68ea3016a0a44016425386521622125c517170a294211fc4fd002108f600489ea847713ec008423994de34f425b81228417010432984d503563baa0fbc04100123e6a0ecc3d10ce5072e50980f912c1002601184cd0082072c0ec80090236010434b81aa83b3133402081d90c021b2c0918a791b0d04c631d813083b301040ec85030f65076e35181b883b30ad428186991985074634a8f3c8013133402080090397048c0de40098012010401185030d2e1eca004c6c9099a010430081230dd606f437681cb0d4a06e40048fc28397133402081230d2e06f60528a1c83730ef44a6417182e210320d8c95512c210d44b541ab8002269a072c0e500210686310837305e1063e22784bd186d05461ce84f5031d04a60208016823705444a8869f14b21a945108f090342046c52b804114a605444a8869f14b204a4662870f036206ac3518a450d4a28842a789ed086e06e447384b5184605d460841b982360b1452b412982a225443518a450236295c18081290b821b1a094c15112a21a94510869f14b214340088f09036206ac3518a450236295c09484d3097e11ac4738a2f1e36065c25041b182a2254434f8a590d4a06c20d0c15112a21a8c52286a514421a7c52c811b0342295a0d5c15112a21a7c52c86a51442046c52b81530a1a0b4c17a801082a70bcc0a940d5873a082c06a84531ae5054e17f8145851a0042094c97105660544615412789860e4c0e8808106e612145ef83a0824b1404008411b82a229d2083cd6b074d031e2fb83031cd902464728c35145900460e58909002220b2015c1eb085900460e589091f1200ac38781cb121200440488125120d024601581db03962424394853c811b0e3c43087a310c61e9c667811a8057092c48581db11fa0fdc125890b03b623f4015855511ed00ae09389070022092c48580310c0a17340158107012223bc06388eb17d6023448688ed0c4e08e2048c1cb1212049c48381db11fa092c48580310056173430281070022048c259815310c620bc3d38129121a3fec313809111fd049e125890b03962424008874b024b13cc5cc410783b623f40088123039624240a988610f46218c417885915a223cc44285a1096610dc32f86670bf2096c12981070e6e24341b28cc913aa36dc0a486f4820f00441b681cb12121bac68a8b98811b0a9c008402b83b623f4125890b00223c3c2a581cb1212146448680790e96241c23083190546054c43087a310b22b441b68885036609a40d5823b051e155411588ef0c4e165447b802b0692340c21b808d04be199a06ec2791d8d032e0e18d72813b1cb425b8175037900460e58909002220b2036c1f703b2141a008c1cb1212041c00882a31f110046092810711e2076c47e801111de031c475837b01960182008c06d03962424478801111da054c42c8a97024a041c197829f03662e640ed88fd01be039c1bd823d000a09e42a685291eba1ac4348406d83962424478801111da054c42c8125020e03740ed88fd121a0514063809d11d623fc0b9837b089e159c2b1827900da0e7423781e311dd0046092810711e2076c47e81cb12120044093890d028a031c475817306f609d42b1815310b22b4403688ef19fe03fc483406d82e6) (ReplayFast.packedGroup 6 0x3340ea87dd0fc22b4456a802501ce037c06d808701aa1af43198f150d2a0e340048b9b0a4228920eac2f9200a0ddc0048259002d0096000840d061e09dc14b82f3019a0db435e858d0c663c540d281b503aa00941a3851d0a1207c2179c49306a10bae19d8001055240c2133c2670b1505b615480c500021a540b682a7081a0a4415d89670676103400080cd06da021c25b817505ca0a846b2837d130a093c17c813d0a1215bc27c81f085cb0cec00080cd15a505b6153840d00020aa40b689670042056c51241a584f20692153c123081901362c2804c85430554148402b8fa200aa133c53106f5043e05f837b021e042c0c0843c846700d414b42318d2a2952003c01b000d087e0b3812483b307dc34b81d90012194c10f812f09ea287a10fc69303ed07660ec81f681c7038c0d1838083ef00240208a55043e010427a81f71439087e08a8774843334f425688d08403010432980970036269a0ecc0091f29074635080ba8393087c10c808a8343168c66040678d2e02ea00ac74b002a04440df8a8504aa139c3a58015022206fc542824b043e08cc10c808b00ce1524005838900260e3415040678c22111433b40158392019c1af874b0dd2068400a82ea8343099c0ec4015885e002403381d109f20134284835f03920c641848041002a07f407088031e0a002c1c480130e2e0ec4010849d10ae0e340d08b02802b074427c85090a9200520e8c1c9062e01046c341c983a2019c3a581c900822d4a0e8c06700121d2c09b84f90a12080437586010026002c00a81c3071a013478280211dce10940e8404d860a0a9c02642018e96019c28484f903921b2c79e874b0d2a04da0e8c69905e9019e17284f905ca0804179865300ce1d2c172820104620bd4179800f14f21b2c28481d085eb142427c8d1f07f61baa118c2e504020bcc3a5800f04610bce3a581b9062e04da100c74b001e0104100400f801210ac305800f06de0f1c05142eb87362fe2172c041094e2d4a011c00109f2008a171c419000e1a4c0508291129d0b7600086bb06da15fc138812285b3027c59e42d39342034e04f80d283cb113c25d81a301c6062c171405387be0f6c029844c8227113c089409f813e0792164cbe701f2146c24f847a82b70c14026815b09f2098a15cc51504a9027e15e809e85671234153c15b04c509ce13982a685571454129424d84aa093412942a7847e3302150c39b05e1066e0fa8676825b04b40cd429d825a0c4a0bdc12d0a250476096817a80d704b40354011823a0042149c32300210a462868010851f0c84008428d86360042139c50f00210486090801084e31bb429642658dda14ba131c6ed0a490146376805082371c3408d42558e06046a129c7070235092e382811a84731c2408d42358932046a115c3cd023508a61b0811a84430d8c08d421f86b2046a10cc3570235085e293811a83ff0d4c08d41fb8dfe046a0fac63902350446088811a83e71ccc08d41e98e6e046a0e9c7310235072e39e811a837f0ee408d41bd8da6046a0d8c6d10235068e358811a831b1b5408d418b897a2b0208bc5eb022d027604e800883071b3c110406d834601b20bfc4b70b3d02860b380a082e3033455b409b85ce026a04ac0010129057611a81b882ab033467841438db22a7a0a0c2830a7101ce2de8072816306a4058413780820862099c54b04a504be2ab824a822b01047a740e985aa1392070c6010abd035e0208e0a81ab12e411c40cd8e32000205dc007133502960a680d480cb0b1402d8e59014a1a9403240a589f2016c16286bb103a046c3988509069a168c2e086e90a9605045c3409b8666045204cc01b000e0414030858880eb1c84395872d1486002451f4061863a0ca42d1400389f2000c0ae405b8d320182001c05b0a1a1a6405b80010236048c03a872f0006025e471804111c101d600880010236048c0b7806111c601044708325118e3b0c3f2882f012e236403488d1030603a2034c49b1815018600080030235016e28485a306aa0fa434c800102361cc40a1404f8996046a017c9cd116a200c09981370b9a016a016c18d08ba085c016402983fe0b7a011c697000f01946c38065143a2e3c052802f00ea25840328a1d0e5a00a4011897f0576235c0ba8c21036e06f4003811b0e66005c2ca840b0b3e21944318a87105e3b0c618801113ba170c05d402380ca28745c7809b009e001c08d8065143a029439680290e66005c2ca80230fc22b5435e82bb1841008e0328a1d000e046c04d804f0e66005c1878277005e1b5403a80a500520264034817300460a8c030801103a605bc3b589dd043e019450e80a50e5a00bc003811b065a09cc1be824f0b8607a204cc065143a001c08d809b009e1ccc00b80a50e5a00bc12c814f0022143c6b88277061e0384144809904aa0fe4421406980d206fc27e850f0aba210a05dc4fd0a1e0114443409b80ca361a03ac065143a0aa47c64035861a0042014c007023600bc066812f02e2250422f803500ea00a428f407581020ee413b869106ce123c1e9830f02aa02ec72582dd0dfa0cac0c8860500e900d60b88941025e03340178007023625fc06b801702fe287c24783d302aa284c0c587dd152e0aec46b80350135062e17280070236117c265894100ca2874611818b11ae0aac4b04155810205541b383b90766)) (q (ReplayFast.packedGroup 6 0x24e04c86930056290c54284b702de01d404782f90dce0c3c4c2813101260cbc512814703460ae204cc36d0576081415e8a410d260a445214025865a0cec012408f857a2904349836d011e0264521831f0a120dec13c806d09f23cf204cca43063e0aec46e800b0b01023e15d8204811327ac19688e50b6a002c02d894f055225bc04e833b031a0094044808f0d2a290c16685c3086203140bd84ed09ce0b7c241811a8113016c4a7867f0112023e0db8f92811327ac1308f94804f0094154809c804b06341358266803316ec1ce850a8017009c0598f9501660264047868f06da006c05d8019020a09e413d859d004e022413b86890d061a34091850909f20a44012872d00160be408381310bca07f408c824503e6046c28a853510662a1c6118016826307d4115817d1936005a083c6890d061b942eb824b05b60952059c099004e041400c827904f616741b6801b01761a341d281c10ace15942c680b3024613e41488c251a4102ce00c810504f209ec2ce81c10d1a0db400d80bb074a15942c685670132023c347802701121aec13b80a7183602cc27a81d902ca04ba059c27904f616740e0868d074a159c059823b048e005a04cc68f06da006c05d8019020a09e413d859d004e022413a82770d1a06ec08383a50b1202642d3856505aa08ec27a858d1eb61a4c35e898d12de21945438478820f041400c827904f61674047802704ea0db400d80bb04ee1a3c34481070246142427c8291063e009400583550dd607cc00b80b70ed640c4173872d06da006c05d80930d8a1a540ab84bd1449041e7ca8026813b0d0c4c6408f86da006c05d8175043d0226249815701a9009e00c8275020a09e413d859d04ee1a3405b808f01120af44b68a55065e0ba404e836d003602ec39380270fbe2a8436e85e70d361624520409d8032023c04482bd020a09e413d859d06da006c05d868d09ea026429f4089811e0064082827904f616741b6801b01760dec04e808900021a3c268823508e629541d287748113006413b8279000202741b6801b017613fc082827b0b3a13d40058107024a02dc13a805f0111046613c82770d121a0c0fe8483048a092a083c6890d061a340fb820b03ea092c2f2813103f90276047801904ee0db405380b704ea041413c827b0b3a1a3c08c8107013a04ac094817506da006c05d819d04b2308c4b78c410fc628b43d184bf0ae2055c4f5412b8256295208cc08f00320db4082827904f6167400d80bb0d1a0e940e080b30ace08ec1238119085204ae0ce8a4e82330db400d80bb003209e4082827b0b3a0e940e085a4820f29045218041033a28fa059c68d074a07042b38565083605ec1ff85bd079d023e00c8277016e041413c827b0b3a09d41b6801b0176142427c82910016023c08380b3074a070478d40b3800229044b3804103a6017a047c01904ee02dc1b6801b01760a44173812302ea000413a810504f209ec2ce868f0d120af418f896d011e1c3c0f980171d86024c3f28a2b105e30c405989e8820f006413b80b706da006c05d829105ce1424082827904f6167427c800b024605d400082750d1e041c0ab84cf097a25b451580930e1e1cbc0958a4e820f006413b80b706da006c05d829105ce1424082827904f6167427c800b024605d40008275023204ac083812905ce308c3f187a30ae2017c4ad412b8d121a0c34680d7026e07d4125812b0bc9046600081d303e6041e4b689e9149e0cbc101839081c30af47cc409d80823e6202fc017012a096430e404f84b2041c61140198032016c0dc836d013a131c395816d1266088c20c803710c620bc4328a87003602ec344868302460a440ba8c0902aa14d419682aa8033050402d81b906da0274263872b054e05b44998223083200dc43087a310c620bc432879f150e222c49b801b017609fc0b38c0902aa34040b5816101c20cc4027837f07aa24c4532815d0ef20a04427801900be142427c853b026a002c32e865702321734219427f86da088c00d82910175050602d827f028224c204ec05b02da24cc1118419006e2194543836d003602ec04e82a103e5027611182a70616016c0b68933083200dc4328a8703720db400d80bb020a0bd4149809d0a1213e40aa81f503410a9e02d816d1266088c20c803710ca2a1c0dc836d003602ec2b682a7098e00240ba872d06f20cd40f982f5025b04b414842a782da15b402d8223083200dc4328a8706da006c05d8c23024509f602d8419006e219454382f9157d05b602d827d02d9088e02d840483ab0a14141884e82db0ef41b68105058d05061b6829900b6041413c83bd058d04064ce805b1285038602d832f12650316130854b1e1d021e2ca85a113d6166c5218697143e0f840db8f8e8057000459a8025818a103414882eb02da0314012840d0246033401581d50fc22b543ee8ad10fa21034000836d010e124c06a84b3093a0f5c4bc89df0562113c0f1895a810f00040668c7905f210341b686bd0d2a02dc78986331e2a1bc44e082cb020207ac2e983ed09f2038420181f080570004066831f010e00241858695130a04f415481a91a360b9c4b3822300561f72043c31f00021aec20680cd06da3c5415382710f82346c3f08ad50d2a1af425989e2804b0314367830f081a05b4175802509f205041bd858a804b09dc367840d0002) (ReplayFast.packedGroup 6 0x3d400d41dd8862006a0edc3930035061e0c3801a8103020400d41d98886006a0ebc3ef00350016002801a83a70dbc00d41d188d2006a0e6c3e10035072e255801a8393084400d40b18162006a0e0cf2f003506ee2a1801a8213042400d41b7844e006a0dac2f70035007e00f801a83633c6c00d41ad8ab6006a0d3cbcf00350696232801a833b3bfc00d419b9422006a0c9ce0d0035062e285801a830733b400d417781a6348a0b9c9b1003505b65ef801a82bb034c57441578c0a006a0aac5650035051e0d3801a828306b400d41378b76006a09ac31d003504ce30a801a82530e8c00d4121874a006a08fc561003504762b1801a8233159c00d41118ad2006a083c54d003504162a5801a81e3132400d40e185aa006a059c5bd0035029e305801a810f06dc00d4047873a006a022c5c3003500be02383fd008e0bb405382bb07ae232c022801b01020e4c5ef81b7010e159413d802e808b0f5c02240a7856a0bb2023c1050166253c08389a9001603840238087803602041c981b701e215941f083b50746024c290404781c2295400d896f13520cec066800b01020e4c0db81870aca0f841d180d5014e294420780870bb61af4290804710b1029e00d896f014e06dc0ec8186814f006c0db8081072615941d189a9067603340058021145a0edc2908ddf014e26346b280770fb9038600d89a914aa25bc082844902e603847ad8a5107c2059c04380d513d61af44328a870eda15ec0878551131a05540224107856a253a06bc01b01e6117407281cd10d204cc21340b3820a035c34980410372269c0058107003602041c981b701e215941f083b5074602cc29041078082011600d8173037e02041c98bdf08fe154c02281a1037a114422c80dd070d03c600d81bf01020e4c0db81870aca0bc41d181110456103a070c0e50022006c040839317be06dc0b6800b052d035e34982b50371034e2ab801a819f07b41648788818b08f44f3404180020102015c02b12dd02e61bd885081230acc243402b931a2a5c1a2834b0121006e01586950036000402082b5020d02ce0de811e8153139c126408b865a16a40e44083839607a452a405980b204d2036c3410841006e0ab801a80bf19cc27c81f51985015e73c8040805f09e41c3401b8056034c06280e102ba02cc03682f9023200ac0a0809700360af447180f113d1006e0368119016605740a0809704b21cbc01585f3023a2a1417c82bd11c6006c0058c2301761f7c3f187b70f4600bc05b830f00be0a5c0d28197036a07747b581df042a086c0e1851d03d6015c16b82210452022c054842f088219a43d9858f0105017e0ae802b023201b40598141012e0af4471801b017600bc05b830f03c20be461187e10f1a002c1888a85017e0dec75780951c6e28ac0d881a303061a4405c8193031607ec16b402f91c6078417c8c230fbe20d4005801b04b217cc329816f00be310471b8a2b034612f401784730dce200c1c782970916065c2c78558805f238c0b782f918461f7c3cd80bf06f60604017409785f205bc00b812902c2025c10081e1062202ec09b8095061e127c07c80b718820cbc1278c350f9a1e440868eaf003a0a9406783bb024213e406b414185760572090ca8509f20484401807b14fa07d40bb41218a12200c225819a82270a6404e8035052e2e74090839880db0504015806d063e051a036c02b0d2a0b4c0a08113033a000c0dc82bd027a2014005829706f601b440141b1837e0f0c348419d8176006c4028baa80d327a40ce8069034628aa0cec72f007a27a421b8c0b00d214dc2498e37191a28aa059c141052202ca0bbc24b0472068c27b414180560b4c0bb805b0282253c15e823082ef00ac34a814100562954402817682fb1c9c17e86dc82db0694717829682d71bac27c8d2a82cb000c462411b865a046a0b0c1d303e6293a0aec1470055046608c815780560ad40a3c69503b5050634d802a826303bc07c81e51455047e0d887b2823300ac34a80b302460382089c2bb020f076c01540e180561a8c07081b88137059c17e80f9057a22d42518025016e18741978c350f921f343e9879101360b2c086822f023d009625180f9004a162c05f8eb681db00440728580818b1a5401540b383a200aa04cc12314a9024e0de81b10b45020e0df8082811f075c472407584561792020c09f134d00ae0158b3500822684015894700b623741628a40808301041618a4080832ccc015c02b056a2682015c36d005629040208a3f00ea1cbc39282bf1486048c1024075811e00ac5208041147e0964000809905f2024c46e816706fe1f7c55080b300ea0252059c041147e074c11a821d148501d601580010132023c5208041147e096404988dd00ea259c30e80b7031a11d4005836d040a0c04059830f0246104c27c8221045a228c12a40b385f2059c0208a3f04b20dfc3f187a30fbe2a843ee8a970602290c10e84a91d7e16341e086210b26092a049c02b057e290203ac02b055a2902015c6bb16a600ac0918f948057023c04c82f902de0aec46e8693096e290c0158a8509f2142479e82a912ce024c03a81bf016607cc6fa40b3947e05f405040758056290c542800b00ea0cb4197898501da2e742f085e30236044c3484075896e002c03a8379028e1f7428a8a97186a0a7c51280ef089e12440c5803d0915))) (q (q (ReplayFast.packedGroup 6 0x43138365086e371401d8667015e17e42f5825b1c12105466481491b6d003e15782c1000219e40298075001e02a445a89cd11c627a450e896d096a03240b480710c4e1c6c6c284370b2e38dc037815300f62edc33380af0bf217ac12d820d19922354145407b8002212c42a8a9d15a21db42ba86f1053602b2037c00100a627a46c28a2b0e3609a40d98803186215bc0378827016e11ac0f140718002014c4f484b5007a005c04182250e96029c13784f90a120c24038867b016e11ac225834500f62bec075826301de3b22054c67900ea1a64007c00100a606e44a0893b118a082414387170b321af442c8185089e00c402980d3002e0894184807108d6003a03ac6790db610a433c869905222502029c2c300a60adc03a4081808e13e40c9814d040a06b4040407580ea361a052c4ed12b2024600083ff015101d6000805500a70ad40298d87024601d2029c2b500a50236108808d01e604e409f40539b0e01d40298021023a07a4018809111c606e40168a2b03c2127c06482ff02d203e40f684a101d61e240cb832d17ce11ec0f585150cfe094a016c0470062113c0c781a3100606c40168172812301d434c821509d500860f4828d00661a64010408382f2005a029cd87008e01d4022821500e2005c0298083000229842ca871b0c4e1af442c8ad10d3235444a140839456238c0dc81e1019e097a029c215008a011c25e84f90a120e240294071814e142408f84f900e102066d980ca80bb2ac402e4079897a06da03bc08703d501d616182b50cf101c633f804d8d0a1a34082879c8003000411182c3000100be147804c804307bc7a5400180420a240178001056a2c3c00389a6806700c41468eef051a07bc11f8cc2805f00cc017404d83de09ca019c2b5004100be0008066804300046c3400f9262078c499400180020b140178083001e00840c981bf012200c404081db00ee061c0ec81f7046e0674142804c805f003c03c81aa801f01c4010812300020aec03c800f004200bc09d84c700ea0ed40df8091006202040ed816d03a20bc40e7822b038607dc041819d03b204cc0198a00810713e40104075801e06fc010803100020204260844f034e01d406f836901ba090203ac0010042020400781bf09f200bc09d84c1089e069c018852100f2024426380330a1228040ab804d8456179404081db03ae090a019c6db08ba0a0c0ea8285100200cc42881530b4209646bf400f8042048c00082bb045e008403a800109820134227807901220aec0ed8083001e09c40e984f903e204b40f740838e2e24d449889331276078c2598859006d01d6000808109820edc2278075034e020a048c20b0041003e031800e8107000404084c1076e125404840798582000203ac451028603f40d3839480e30ac4000402f814a0002010c021023100060008015857a004e16181f88003000400980150043273434989d0802b000408c80138062049a000c227000227344e880710002089c4e88123000223344e68957044e27440188383070a020438b8135004226e40ad8521135a002c4c880151392168421b83c50f0e1af2000c001005e089c52a80750342020c0ae81db03a601e40df8081030e075c0b182370486004a03bc08103b605b422881c30326075a03ac227005e295400081bf00ea06e2017c001005e01c60918699037e01c403ac0310102076c0b68087030e072c0ab819d08a2116406d407180e204bc394820b026a24ec21b85a10d7a06fc04081db02da01dc0a381c3109e07dc0ea81d30486060c009c031010213e403a801280e307340438071030713e40c1412f844e04bc00b813b83e6003a097c07109f204ba08ec1e900f1023610882050452086a017c699005d01de0ed80810119000608c8123023a06ac15a811d023206ac00a8a4f0e36238c000896d041600c422e80810372054c06881db0462065c11b828b0f7a0b24515813b0a4201dc7434231830e057627c8192823b04640918135023204740438231171a021c76c871700421a640a380870102076c0b6803102ba213c4a183b70a420a140058933126a01dc00a8859060e005a118c15b010e08be76c80211f15047608c81cb03b6020408e8157045b13e40ce4229863e03cc1c384710901089e11386931399089e36d8118844b02cc00b4223857a07e604f806580ca0ef20d0c8e300b6269a09ac49314c204d422781f9031d04d606a820311a104667f3802e811b061c046815481fb1b640fe402f81fa00ba06dc0dd070d00be01782a91741006e073801a817306740d081350231006e06d80b8801f003c00d413f827e006a00cc0190035088616e801a828b051400d406180c2006a097c12f00350196032801a816b02d400d40438086006a046c08d0035087e2d5801a827304e400d40f381e6006a093c12700350296052801a82f305e400d418f831e006a0a8c1510035037606e801a8437169c00d406f80de006a0d9c1b3003508562aa801a829b053400d4115822a006a108c2a30035082e257801a80f301e400d40e981d2006a102c589003508062a9801a807f00fc00d41fd882e006a0fdc2cd003507de1f1801a80e301c400d41ef852a006a061c0c3003500c6018801a83d7098400d40d381a60892039c0730035079e0f3801a81ff03fc00d405580aa006a0f2cbd30035077e0f7801a81eb) (ReplayFast.packedGroup 6 0x234007802f200a0cb445c8003010e0be4005816f00460a5c315829d00fe06341f2882503ba05ec29a84e109da148c16f80f903220362015c3bf0001009e1dd802f00220014349800b0e5a000c043807903f601141bd82970dd20224516862b187e4012002c001002200bc34984b7001605bc3968003004604f404189d1005627ac2cc8bef10ca2a1c3b6802705c20b9c2c0898d017e0dec07380050c5606340fe810f1d5e03fc0d1857b1451009e000802f0e5a000c04180110d2600ac4f5859917de2194543816f00460de419680268057000c0418011005e1a4c25b800b02de0eec00c8a5100560b842c081fb06f500ae000802f0e5a165435e8865150e02241bc401180221a4c14888e480230004008800301ca00bc396817505221a4c01c89eb006229442ca817f131a021c0154039800200bc00580030b322fbc4328a8700720b8404382968073000c01783790552044c4b74031808e04dc0f28f0e8023000c0418010800700bc0328d87005e01941768031000600e4017872d00ae00ec0288b8d007200bc011805b04fa093c12c84c702ee089401bc1f30a12017a001c00300ae00c6091803a800701440178057007608440018165006200dc03681b3008900de01780390e5a08240b7803710c620bc6184045808e0112018c02f0062059400582110072131c27c81b3037603a40d281c080af00bc03282ec808b01140884051807200fe1488f90807701c44724039801e00bc03281a1037100be007809f134e019c007802f013e269c0919032806710ec0db401b801e04f402384f50876054401f801b1aa602e2017c00f013e269c033800f119600cc0178001001e05a404f89a7096e165439486bd10c620bc42d8aa1007608744d48039126a01f461889948077003c04f89a70072014449a4039801e0b62017c00f013e269c01c803b005e40ca01dc00f0066194c04f82910a5500e600780568067003c04f89a700ce003c04f89a7004640cc007809f134e00c468280c302d500ae13b80aa8047003c000804107ae008c0158075006603340b382f9002e189c2ca8259183630941bf84b9094a05c43ee87df0fc60cf419f8a9d15a21e6c3d18213007215cc67d86670cc20ebc20385eb0fe20f2c1f284e300b100ce007804100ce00040078041004626942ca871507ae00ac03a807b006626a403e80d50d7a003c000802b00ea008c4d280331352010438a8863105e1e9c42c8ad110c21e8c4c8859507ae01ec03e80d5132a00ec091407d801e021c0fd807700361a34061829680f7003c02084c70e2a01ec12c827c80eb003c000802b07ae01d40b380cd0082002c0038023002e165403e803301161af424981b701a9022e000800f0116001c04189d1008221644328ad1150e1db467f87d9131a0aa42c5896f0036054406a810f13d5022e0078001000e020c4e880410b2a033425b808b0d7a006c43281fb150e1db44f587d9011901f6007800107ae01d4020800700b6008c104803710b22b4467f893304423e4203ac00f008201ec033800f0082014604190328057003c000802b00460f5c020801700a2021c03a80070016096407280ab052e0b84147869319b2263203ac00f0082019c0078033052226a2028c00f00821aec6c3800f0002010401180170b2a00ac1eb845d00f6016c171402b801e01d40078041052200ac008c0110d26035a015c00f05223e440204023801e01d4000800f00fa033402083d700a2051406a80090046194c0438033018a166435e885910ca2a1c05282a9001e03341eb800b12de00ac19d84230157039411940a58002003c03e80cd00820f5c028814501aa194c01980c50b321af442c800900460aa407f802b0036162a028c00f00460f5c019807d0ca6021c112807300a20294054c0a7045a0442052c00f000201040ba84b70e2e2744045801b01ca02d417c89eb0b321af46bf886504a21db4046c10f0c55022e0078001010e010400584b705520a5c4b782e106760b946b24051801e010435d808304ca014203ec00f0066008c03e89a881070c7c046407d801e01cc5c84023801e008c03ac0bb001e1a5c0204023801e0f5c020803300e2002425b807b00b600dc431882f02ea1c5c03a802307920402011c00f07ae002c01886b9089e1a440118509009901ee0078e79008101460008653044a038405881bb036606a40848129043e19cc225807d00a101d600780410d760b1a031c00f0062194c061893500c605aa038c00f129e016c4d4406d801e24ec02d89948067003c3498040801f0ad4007402180020eb42a2400f858600cc00782ed00422952029ca2d001228a2021c001007a26ec07180d50432235a019c00f1f2200860918d86801f0b04000804300a600cc4f484370b2e06e44e688b50ca6003c01e836d11c6080c038803103d2047401080d105fe05a40f08075016e01ec51581a31b0e113c04187cd0faa214c3e1828b033e0664045811704961884331825b040e01b40af82ce8107068c0b48791105e02b407784910a2a14ca03dc0ab000101d60f48031061207fc0b180a5032501c675480338d32003c7c881e90086014c49d80330582061446240438cf2010c527800f03d2029c112826f0ce607d44018b5c80871a6400b8679001e07a4053822504de010c208805f1b0d01be08a819d0221003e7c3800e8077)) (q (ReplayFast.packedGroup 5 0xaf4001400d801e001400b89e9005e002400882f902ea000c011800d14aa03dc04b400d800a07840018087002e27a40088009005e008c36d80c702560894039806f037a114400680bf0ff2007c06e85e7034605f4515856b10e5003600780010006021c002802f0db60024008812b00e6005c4f480c7044a01bc2288023037a1c9c0f08311007a0be44e688b502ea002c14b829d09ce13b400c812108d6006c51583ad01f236a40068181003e179c0be886d10d621cc21c876f0eda043419b801d1d5d0036017800b0012003405e8103010a0564014401b83462aca00cc003010e001401786db001204ac03989e9018e089403784e708a2008c0de872705f205d4088815508e6179c33f84dd02fa11d44398095150e19b408d8378802f00bc004801105f2001400b8a4f18461f7c550821d14aa0014001808702ba011200bc00f000200140178003026e02d41bd818f1456194c023801102ea00240118087008a025c0f085e714aa03e40be886d10e610bc3b6805c802300040178009000a0a44008801714aa293c4f481b50bee165c0274017800a000c12f810500ed00460018005010e01cc059823b00dd002601780050006201400382bd0012006400884b513d1002600080050006201415e802f0016001c076816703c2020c52a8023006600f44f4800901c61c9451582ef004a02da008c001001e001400182bd03c22014017800b000e03b40b3808314aa06d44e688b50e4e00644f480090ca6165c1688e6d0a560f9c12e86550bea17a404a8dcd004100260008003057a00144f4803d100a0784017800b000e03b40418a55027a008c52782250136062c07480f1040228ac026821708d62aca002c00f00ce00140048693011d0026002802f00161a4c00484a509ea00440918a2c802300bc01181a3089e038c27f8389012605ca004c001005e009c008802b0d26059c00580050006008c019803d01c60aa400b80c500a600241d688b913a225bc07c8d4908fa07140e388190eda2b74060810d021603ec025801a805700042ca80a0803b030400dc01d0311004600080030106001400d869313d6008c01e80e3145a0eb4021802f004e059c154896f004a0042013c005024900464b7809d12a5001600080050d2623940178011004e0be4001802b11a216646bf825911c201cc0a5402b842a052a013c0050006020c5a34019801e000c041813d005e008c00c8077008a14ac33f868501220182002c011000600bc002802b002e021c1128073015200040178011096e0014015801700061a4c0398225004e0be40b7872d13a227ac2cc8bef1afe2194431824f04a2095c543876d105e) (q (ReplayFast.packedGroup 4 0x10422e81e1001a02dc76180118fca20bc034400d83660844148801504da200c284819b03ce15bc0d7806a8017003c00a8007001229540208a4f02c2029c4018509020a07d40ef82250145002634c8003000200fc004816f001601543b5893a80171a640018001098e3e44053803f001a004417c872d00160154112893b0b3212cc6bf86bd049e21945439005067600da008c00f098e00540038063135100367c884c701d206ec0e4812909f20132005c20f000500260078e78800f0bb4002c2bb000700bc00180050012001c005400980060af40068009000a0262004c01700060af40008009001a00140118011007a27a407184a31455002600280030012002e15e88e28013000c15e8009005e0bec001801904b21c9400580e502ce0dfc3ef8aa10329002e0008005002227a400c8597005e1c9400482590046003401e80e31456273445a800b05f6000c0f08087026235241f38297038a006c19c832f016e00d40b38c4706fe012c02487e107aa1e34060875c80370024017876f0fba36f200cc00d000a293c0018087044a01cc27a806e802300bc005800d0066000a006c02f000a00340038010801b003400bc00500230044471400d8022003424f84b500120014001802f004627a4515802d031e1fe4083814101ea04aa006c00d0023) (ReplayFast.packedGroup 2 0x280131b0e000c00280151d52001400081231f21000e0918001800a000c000800f002a00244d3800702de002c00682590e5e010422e80550022053a003c0150012001c124400d801e000c000800b002a00240038a550102269c148816f0e5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  intro h58 h84 h92 h110
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3672,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),Z4123,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u101 (R Z1904 u69 69) 101),Z2781⟩,⟨⟨(R u71 Z327 71),Z3886,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1277 121),Z2197,(R u121 Z2937 121)⟩,⟨⟨Z540,Z3973,Z540,Z540⟩,Z1519,(R u110 Z2367 110),Z3257⟩,⟨⟨Z811,Z4057,Z811,Z811⟩,(R u92 Z1637 92),Z2636,Z3386⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1123,Z4139,Z1123,Z1123⟩,(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨Z360,Z3922,Z360,Z360⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2231,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z631,Z4009,Z631,Z631⟩,Z1545,Z2404,Z3277⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,Z1754,Z2664,Z3465⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z4155,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2050,Z2841⟩,⟨⟨Z441,Z3939,Z441,Z441⟩,(R u92 (R u84 Z1437 84) 92),Z2253,(R u92 Z3088 92)⟩,⟨⟨(R u110 Z697 110),Z4025,(R u110 Z697 110),(R u110 Z697 110)⟩,Z1564,(R u110 Z2472 110),Z3299⟩,⟨⟨Z910,Z4091,Z910,Z910⟩,Z1831,(R u84 Z2688 84),Z3566⟩⟩,⟨⟨⟨Z285,Z3862,Z285,Z285⟩,(R Z1205 u20 20),(R u110 Z2144 110),Z2881⟩,⟨⟨Z483,Z3956,Z483,Z483⟩,Z1500,Z2276,(R u110 Z3192 110)⟩,⟨⟨Z761,Z4041,Z761,Z761⟩,Z1594,(R Z2588 u122 122),Z3322⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z4107,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,Z1869,(R u101 Z2742 101),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,Z4127,Z1083,Z1083⟩,(R u37 Z1909 37),Z2788⟩,⟨⟨(R u71 Z332 71),Z3902,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1288,Z2218,(R u121 Z2941 121)⟩,⟨⟨(R Z567 u28 28),Z3977,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1530,(R u110 Z2372 110),Z3261⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4061,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,(R u101 (R u65 Z1698 65) 101),Z2644,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z4143,Z1127,Z1127⟩,(R u101 (R u71 Z1997 71) 101),Z2813⟩,⟨⟨Z386,Z3926,Z386,Z386⟩,(R u92 (R u84 Z1422 84) 92),Z2235,(R u121 Z3027 121)⟩,⟨⟨(R Z647 u69 69),Z4013,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1550,Z2427,Z3281⟩,⟨⟨Z895,Z4077,Z895,Z895⟩,Z1761,Z2676,Z3500⟩⟩,⟨⟨⟨Z156,Z3825,Z156,Z156⟩,⟨(R u71 Z1172 71),Z4159,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2058,Z2853⟩,⟨⟨Z452,Z3944,Z452,Z452⟩,Z1447,Z2257,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4029,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1569,(R u121 Z2516 121),Z3304⟩,⟨⟨(R Z938 u20 20),Z4095,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1844,(R u84 Z2692 84),Z3574⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,(R u84 Z1219 84),Z2152,Z2885⟩,⟨⟨Z487,Z3961,Z487,Z487⟩,Z1504,(R u110 (R u101 Z2307 101) 110),(R u110 Z3204 110)⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,Z1600,(R Z2593 u122 122),Z3328⟩,⟨⟨(R u84 Z1019 84),Z4111,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u37 Z1879 37),Z2755,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z4131,Z1091,Z1091⟩,(R u110 (R u101 Z1933 101) 110),Z2793⟩,⟨⟨(R u7 Z337 7),Z3906,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1322,Z2222,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z594,Z4000,Z594,Z594⟩,Z1534,(R u110 Z2377 110),Z3267⟩,⟨⟨(R u65 Z849 65),Z4065,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1723,Z2649,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z4147,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2022,Z2824⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2239,(R u121 Z3037 121)⟩,⟨⟨Z657,Z4017,Z657,Z657⟩,Z1555,(R Z2456 u46 46),Z3291⟩,⟨⟨(R u84 Z902 84),Z4083,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1788,(R u84 Z2680 84),Z3506⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1184,Z4163,Z1184,Z1184⟩,(R u121 Z2096 121),Z2858⟩,⟨⟨Z456,Z3948,Z456,Z456⟩,(R (R Z1473 u25 25) u61 61),Z2264,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z739 71),Z4033,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1582,(R u121 Z2529 121),Z3308⟩,⟨⟨(R u84 Z952 84),Z4099,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1850,(R u37 Z2710 37),Z3589⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3878,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1227 84),(R u110 Z2161 110),Z2906⟩,⟨⟨Z496,Z3965,Z496,Z496⟩,Z1509,(R u101 Z2317 101),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z775,Z4049,Z775,Z775⟩,Z1609,Z2613,Z3351⟩,⟨⟨(R Z1046 u5 5),Z4115,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1890 101),Z2764,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨Z1101,Z4135,Z1101,Z1101⟩,(R u101 Z1938 101),Z2798⟩,⟨⟨(R u7 Z341 7),Z3914,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1341,Z2227,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,Z1541,Z2385,Z3271⟩,⟨⟨Z869,Z4069,Z869,Z869⟩,Z1729,Z2655,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z4151,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2029,Z2834⟩,⟨⟨(R u65 Z424 65),Z3935,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1433 92),Z2243,(R u121 Z3041 121)⟩,⟨⟨(R u110 Z682 110),Z4021,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1559,Z2460,Z3295⟩,⟨⟨(R u84 Z906 84),Z4087,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1817,Z2684,Z3545⟩⟩,⟨⟨⟨Z261,Z3858,Z261,Z261⟩,⟨Z1197,Z4167,Z1197,Z1197⟩,(R u121 Z2109 121),Z2871⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,Z1496,Z2271,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z748 71),Z4037,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1589,(R Z2564 u49 49),Z3315⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z4103,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z1857,(R u101 Z2732 101),Z3599⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3882,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1270 121),(R (R Z2191 u41 41) u59 59),Z2910⟩,⟨⟨Z503,Z3969,Z503,Z503⟩,Z1514,(R u110 Z2361 110),Z3244⟩,⟨⟨Z779,Z4053,Z779,Z779⟩,(R Z1629 u28 28),(R (R Z2620 u49 49) u59 59),Z3373⟩,⟨⟨Z1058,Z4119,Z1058,Z1058⟩,(R u101 Z1896 101),Z2769,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3675,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1075 u69 69),Z4124,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1905,Z2783⟩,⟨⟨(R u71 Z328 71),Z3896,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1279 121),Z2198,(R u121 Z2938 121)⟩,⟨⟨Z544,Z3974,Z544,Z544⟩,Z1520,(R u110 Z2368 110),Z3258⟩,⟨⟨(R u1 Z814 1),Z4058,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2641,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,Z4140,Z1124,Z1124⟩,(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨(R u71 Z363 71),Z3923,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1366 u28 28) u59 59),Z2232,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z635,Z4010,Z635,Z635⟩,Z1546,Z2408,Z3278⟩,⟨⟨(R u84 Z891 84),Z4074,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1755,(R Z2670 u20 20),Z3467⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z4156,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2051,Z2843⟩,⟨⟨Z443,Z3941,Z443,Z443⟩,(R u92 (R u84 Z1438 84) 92),Z2254,(R u92 Z3096 92)⟩,⟨⟨Z705,Z4026,Z705,Z705⟩,Z1565,(R u110 Z2473 110),Z3301⟩,⟨⟨Z917,Z4092,Z917,Z917⟩,Z1837,(R u84 Z2689 84),Z3569⟩⟩,⟨⟨⟨Z287,Z3863,Z287,Z287⟩,(R u84 Z1209 84),Z2145,Z2882⟩,⟨⟨Z484,Z3957,Z484,Z484⟩,Z1501,(R u37 Z2291 37),(R u110 Z3194 110)⟩,⟨⟨Z764,Z4042,Z764,Z764⟩,Z1595,(R Z2589 u122 122),Z3324⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z4108,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z1870,(R u101 Z2745 101),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,Z4128,Z1087,Z1087⟩,(R u37 Z1912 37),Z2790⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3903,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1309 u25 25) u28 28),Z2219,(R u121 Z2942 121)⟩,⟨⟨(R Z569 u28 28),Z3978,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1531,(R u110 Z2373 110),Z3262⟩,⟨⟨(R u65 Z843 65),Z4062,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2645,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z4144,Z1128,Z1128⟩,(R u101 (R u71 Z1999 71) 101),Z2815⟩,⟨⟨Z387,Z3927,Z387,Z387⟩,(R u92 Z1423 92),Z2236,(R u121 Z3028 121)⟩,⟨⟨(R Z650 u69 69),Z4014,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1552,Z2430,Z3282⟩,⟨⟨Z897,Z4078,Z897,Z897⟩,Z1765,(R u84 Z2677 84),Z3501⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨(R u71 Z1174 71),Z4160,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2059,Z2855⟩,⟨⟨Z453,Z3945,Z453,Z453⟩,(R (R Z1469 u25 25) u61 61),Z2260,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z723 7),Z4030,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1571,(R u121 Z2519 121),Z3305⟩,⟨⟨(R Z940 u20 20),Z4096,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1845,(R u84 Z2693 84),Z3575⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3873,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1220 84),(R u110 Z2154 110),Z2886⟩,⟨⟨Z488,Z3962,Z488,Z488⟩,Z1506,(R u110 (R u101 Z2310 101) 110),(R Z3206 u122 122)⟩,⟨⟨Z772,Z4046,Z772,Z772⟩,Z1604,Z2594,Z3333⟩,⟨⟨Z1023,Z4112,Z1023,Z1023⟩,(R u37 Z1880 37),Z2757,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1097,Z4132,Z1097,Z1097⟩,(R u101 Z1934 101),Z2794⟩,⟨⟨(R u7 Z338 7),Z3908,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1325 92),Z2223,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z599,Z4001,Z599,Z599⟩,Z1535,(R u110 Z2379 110),Z3268⟩,⟨⟨(R u65 Z856 65),Z4066,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1724,Z2650,Z3439⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R u7 Z1137 7),Z4148,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2025,Z2829⟩,⟨⟨(R u65 Z418 65),Z3932,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u84 Z1429 84) 92),Z2240,(R u121 Z3038 121)⟩,⟨⟨(R Z675 u46 46),Z4018,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1556,(R Z2457 u46 46),Z3292⟩,⟨⟨(R u84 Z903 84),Z4084,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1799,Z2681,Z3524⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3831,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1186,Z4164,Z1186,Z1186⟩,(R u121 Z2100 121),Z2859⟩,⟨⟨Z459,Z3949,Z459,Z459⟩,Z1475,Z2265,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z742 71),Z4034,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1583,(R u121 Z2532 121),Z3310⟩,⟨⟨Z969,Z4100,Z969,Z969⟩,Z1852,(R u37 Z2716 37),Z3591⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3879,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1228,(R Z2167 u122 122),Z2907⟩,⟨⟨Z497,Z3966,Z497,Z497⟩,Z1511,(R u101 Z2320 101),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z776,Z4050,Z776,Z776⟩,Z1610,(R (R Z2615 u49 49) u59 59),Z3352⟩,⟨⟨Z1051,Z4116,Z1051,Z1051⟩,(R u101 Z1891 101),Z2766,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z4136,Z1102,Z1102⟩,(R u110 (R u101 Z1939 101) 110),Z2799⟩,⟨⟨(R u7 Z342 7),Z3916,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1358,Z2228,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z621 u5 5),Z4006,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1542,Z2388,Z3272⟩,⟨⟨Z871,Z4070,Z871,Z871⟩,Z1750,Z2658,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z4152,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2031,Z2836⟩,⟨⟨(R u65 Z431 65),Z3936,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u84 Z1434 84) 92),Z2250,Z3052⟩,⟨⟨(R u110 Z685 110),Z4022,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1560,(R Z2461 u46 46),Z3296⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,Z1818,Z2685,Z3550⟩⟩,⟨⟨⟨Z264,Z3859,Z264,Z264⟩,Z1198,Z2112,Z2872⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,Z1497,Z2272,Z3158⟩,⟨⟨(R u71 Z749 71),Z4038,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1590,Z2573,Z3316⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z4104,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,Z1865,(R u101 Z2734 101),Z3613⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1271 121),(R (R Z2193 u41 41) u59 59),Z2911⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,Z1515,(R u110 Z2362 110),Z3245⟩,⟨⟨Z807,Z4054,Z807,Z807⟩,Z1630,Z2621,Z3382⟩,⟨⟨Z1067,Z4120,Z1067,Z1067⟩,(R u101 Z1898 101),Z2771,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,Z4125,Z1076,Z1076⟩,(R u37 Z1906 37),Z2784⟩,⟨⟨(R u71 Z330 71),Z3897,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1280 121),Z2201,(R u121 Z2939 121)⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,Z1525,(R u110 Z2369 110),Z3259⟩,⟨⟨(R u1 Z817 1),Z4059,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2642,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,Z4141,Z1125,Z1125⟩,(R u37 (R u7 Z1974 7) 37),Z2808⟩,⟨⟨(R u71 Z367 71),Z3924,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,Z2233,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z637,Z4011,Z637,Z637⟩,Z1547,Z2414,Z3279⟩,⟨⟨(R u84 Z892 84),Z4075,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1758,Z2674,Z3475⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨(R u71 Z1169 71),Z4157,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2053,Z2845⟩,⟨⟨Z444,Z3942,Z444,Z444⟩,(R u92 (R u84 Z1440 84) 92),Z2255,(R u92 Z3097 92)⟩,⟨⟨(R u7 Z707 7),Z4027,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1566,(R u110 Z2475 110),Z3302⟩,⟨⟨Z932,Z4093,Z932,Z932⟩,Z1839,Z2690,Z3570⟩⟩,⟨⟨⟨Z289,Z3864,Z289,Z289⟩,(R u84 Z1215 84),(R u110 Z2148 110),Z2883⟩,⟨⟨Z485,Z3958,Z485,Z485⟩,Z1502,(R (R (R Z2299 u41 41) u46 46) u61 61),(R u110 Z3198 110)⟩,⟨⟨Z768,Z4043,Z768,Z768⟩,Z1597,(R Z2591 u122 122),Z3325⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),Z4109,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,(R u37 Z1873 37),Z2748,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1089,Z4129,Z1089,Z1089⟩,(R Z1931 u46 46),Z2791⟩,⟨⟨Z334,Z3904,Z334,Z334⟩,(R u92 Z1316 92),Z2220,(R u121 Z2943 121)⟩,⟨⟨(R Z571 u28 28),Z3979,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1532,(R u110 Z2374 110),Z3263⟩,⟨⟨(R u65 Z845 65),Z4063,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z4145,Z1129,Z1129⟩,(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨(R u1 Z392 1),Z3928,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1424 92),Z2237,(R u121 Z3029 121)⟩,⟨⟨Z652,Z4015,Z652,Z652⟩,Z1553,Z2432,Z3283⟩,⟨⟨Z899,Z4079,Z899,Z899⟩,Z1773,Z2678,Z3503⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),Z4161,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2061,Z2856⟩,⟨⟨Z454,Z3946,Z454,Z454⟩,(R (R Z1470 u25 25) u61 61),Z2261,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z725 7),Z4031,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1572,(R u121 Z2523 121),Z3306⟩,⟨⟨(R u84 Z945 84),Z4097,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1846,Z2700,Z3578⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1221 84),(R u110 Z2156 110),Z2887⟩,⟨⟨Z490,Z3963,Z490,Z490⟩,Z1507,(R u110 (R u101 Z2311 101) 110),Z3211⟩,⟨⟨Z773,Z4047,Z773,Z773⟩,Z1606,Z2601,Z3339⟩,⟨⟨Z1028,Z4113,Z1028,Z1028⟩,(R u37 (R Z1888 u5 5) 37),Z2760,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z4133,Z1098,Z1098⟩,(R u110 (R u101 Z1936 101) 110),Z2796⟩,⟨⟨(R u7 Z339 7),Z3910,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1328 92),Z2224,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z602,Z4002,Z602,Z602⟩,Z1536,Z2382,Z3269⟩,⟨⟨Z859,Z4067,Z859,Z859⟩,Z1726,Z2652,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z4149,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2026,Z2830⟩,⟨⟨(R u65 Z421 65),Z3933,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1431 84) 92),Z2241,(R u121 Z3039 121)⟩,⟨⟨(R Z676 u46 46),Z4019,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1557,(R Z2458 u46 46),Z3293⟩,⟨⟨(R u84 Z904 84),Z4085,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1813,(R u84 Z2682 84),Z3527⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3832,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1191,Z4165,Z1191,Z1191⟩,(R u121 Z2102 121),Z2863⟩,⟨⟨Z470,Z3950,Z470,Z470⟩,Z1494,Z2266,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z745 71),Z4035,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1586,Z2537,Z3313⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z4101,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z1853,(R (R Z2722 u49 49) u61 61),Z3595⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3880,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1265 121),Z2170,Z2908⟩,⟨⟨Z499,Z3967,Z499,Z499⟩,Z1512,(R u110 Z2356 110),(R Z3236 u59 59)⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,(R Z1627 u28 28),(R (R Z2616 u49 49) u59 59),Z3353⟩,⟨⟨Z1054,Z4117,Z1054,Z1054⟩,(R u101 Z1892 101),Z2767,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,Z4137,Z1107,Z1107⟩,(R u110 (R u101 Z1940 101) 110),Z2802⟩,⟨⟨(R u7 Z343 7),Z3919,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2229,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z625 u5 5),Z4007,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1543,Z2389,Z3273⟩,⟨⟨Z873,Z4071,Z873,Z873⟩,Z1752,Z2659,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z4153,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2034,Z2837⟩,⟨⟨Z436,Z3937,Z436,Z436⟩,(R u92 (R u84 Z1435 84) 92),Z2251,(R (R Z3077 u28 28) u59 59)⟩,⟨⟨(R u110 Z687 110),Z4023,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1562,(R u110 Z2463 110),Z3297⟩,⟨⟨Z908,Z4089,Z908,Z908⟩,Z1824,(R u84 Z2686 84),Z3563⟩⟩,⟨⟨⟨Z267,Z3860,Z267,Z267⟩,Z1202,Z2117,Z2875⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,Z1498,Z2274,(R (R Z3182 u46 46) u61 61)⟩,⟨⟨(R u71 Z751 71),Z4039,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1591,Z2579,Z3319⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z4105,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z1867,(R u101 Z2736 101),Z3614⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1274 121),(R (R Z2194 u41 41) u59 59),(R u121 Z2935 121)⟩,⟨⟨Z520,Z3971,Z520,Z520⟩,Z1516,(R u110 Z2365 110),Z3246⟩,⟨⟨Z808,Z4055,Z808,Z808⟩,(R Z1631 u28 28),Z2632,Z3384⟩,⟨⟨(R Z1070 u69 69),Z4121,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1899 101),Z2773,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z4126,Z1077,Z1077⟩,(R u37 Z1908 37),Z2786⟩,⟨⟨(R u71 Z331 71),Z3898,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1282,Z2217,(R u121 Z2940 121)⟩,⟨⟨Z550,Z3976,Z550,Z550⟩,Z1529,(R u110 Z2371 110),Z3260⟩,⟨⟨(R u1 Z823 1),Z4060,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1692 65) 101),Z2643,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,Z4142,Z1126,Z1126⟩,(R u101 (R u71 Z1988 71) 101),Z2811⟩,⟨⟨(R u71 Z370 71),Z3925,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1421 92),Z2234,(R u121 Z3026 121)⟩,⟨⟨Z644,Z4012,Z644,Z644⟩,Z1549,Z2420,Z3280⟩,⟨⟨(R u84 Z894 84),Z4076,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1760,Z2675,Z3486⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,⟨(R u71 Z1171 71),Z4158,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2054,Z2847⟩,⟨⟨Z451,Z3943,Z451,Z451⟩,(R u92 Z1443 92),Z2256,(R Z3099 u122 122)⟩,⟨⟨(R u7 Z710 7),Z4028,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1568,Z2486,Z3303⟩,⟨⟨Z935,Z4094,Z935,Z935⟩,Z1843,(R u84 Z2691 84),Z3572⟩⟩,⟨⟨⟨Z290,Z3866,Z290,Z290⟩,Z1217,(R u110 Z2150 110),Z2884⟩,⟨⟨Z486,Z3959,Z486,Z486⟩,Z1503,(R u110 (R u101 Z2304 101) 110),(R u110 Z3200 110)⟩,⟨⟨Z770,Z4044,Z770,Z770⟩,Z1598,(R Z2592 u122 122),Z3327⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z4110,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,(R u37 Z1875 37),Z2753,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,Z4130,Z1090,Z1090⟩,(R u101 Z1932 101),Z2792⟩,⟨⟨(R u7 Z335 7),Z3905,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1317 92),Z2221,(R u121 Z2944 121)⟩,⟨⟨(R Z572 u28 28),Z3999,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1533,(R u110 Z2375 110),Z3264⟩,⟨⟨(R u65 Z847 65),Z4064,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1712,Z2648,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z4146,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2011,Z2821⟩,⟨⟨(R u1 Z398 1),Z3929,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u84 Z1425 84) 92),Z2238,(R u121 Z3036 121)⟩,⟨⟨Z654,Z4016,Z654,Z654⟩,Z1554,Z2435,Z3284⟩,⟨⟨(R u84 Z901 84),Z4080,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1787,Z2679,Z3505⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3829,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1182,Z4162,Z1182,Z1182⟩,(R u121 Z2093 121),Z2857⟩,⟨⟨Z455,Z3947,Z455,Z455⟩,(R (R Z1472 u25 25) u61 61),Z2263,(R u121 Z3138 121)⟩,⟨⟨Z728,Z4032,Z728,Z728⟩,Z1581,(R u121 Z2525 121),Z3307⟩,⟨⟨(R u84 Z947 84),Z4098,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1849,(R u37 Z2703 37),Z3579⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1226 84),Z2158,Z2888⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,Z1508,(R u101 Z2313 101),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z774,Z4048,Z774,Z774⟩,Z1608,Z2604,Z3341⟩,⟨⟨Z1032,Z4114,Z1032,Z1032⟩,(R u101 Z1889 101),Z2762,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1100,Z4134,Z1100,Z1100⟩,(R u101 Z1937 101),Z2797⟩,⟨⟨(R u7 Z340 7),Z3912,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1339 u122 122),Z2225,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z605,Z4004,Z605,Z605⟩,Z1539,Z2383,Z3270⟩,⟨⟨Z864,Z4068,Z864,Z864⟩,Z1728,Z2653,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z4150,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2028,Z2833⟩,⟨⟨(R u65 Z422 65),Z3934,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 Z1432 92),Z2242,(R u121 Z3040 121)⟩,⟨⟨(R Z678 u46 46),Z4020,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1558,(R Z2459 u46 46),Z3294⟩,⟨⟨(R u84 Z905 84),Z4086,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1814,(R u84 Z2683 84),Z3528⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1196,Z4166,Z1196,Z1196⟩,(R u121 Z2106 121),Z2869⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,Z1495,Z2269,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z746 71),Z4036,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1588,Z2541,Z3314⟩,⟨⟨(R u84 Z999 84),Z4102,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1855,(R u101 Z2729 101),Z3596⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3881,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1268 121),Z2188,Z2909⟩,⟨⟨Z500,Z3968,Z500,Z500⟩,Z1513,(R u110 Z2358 110),Z3240⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,(R Z1628 u28 28),(R (R Z2618 u49 49) u59 59),Z3359⟩,⟨⟨Z1056,Z4118,Z1056,Z1056⟩,(R u101 Z1895 101),Z2768,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,Z4138,Z1121,Z1121⟩,(R u37 (R u7 Z1962 7) 37),Z2803⟩,⟨⟨(R u7 Z344 7),Z3920,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2230,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z628,Z4008,Z628,Z628⟩,Z1544,Z2392,Z3274⟩,⟨⟨Z881,Z4072,Z881,Z881⟩,Z1753,Z2661,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z4154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2049,Z2839⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,(R u92 Z1436 92),Z2252,(R u92 Z3085 92)⟩,⟨⟨(R u110 Z696 110),Z4024,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1563,(R u110 Z2464 110),Z3298⟩,⟨⟨Z909,Z4090,Z909,Z909⟩,Z1825,Z2687,Z3564⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3861,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1203 u20 20),(R (R Z2139 u41 41) u46 46),Z2880⟩,⟨⟨Z482,Z3955,Z482,Z482⟩,Z1499,Z2275,(R u110 Z3187 110)⟩,⟨⟨Z754,Z4040,Z754,Z754⟩,Z1592,Z2583,Z3321⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z4106,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z1868,(R u101 Z2738 101),Z3615⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3885,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1276 121),(R Z2195 u59 59),(R u121 Z2936 121)⟩,⟨⟨Z535,Z3972,Z535,Z535⟩,Z1517,(R u110 Z2366 110),Z3247⟩,⟨⟨Z810,Z4056,Z810,Z810⟩,(R Z1632 u28 28),Z2633,Z3385⟩,⟨⟨(R Z1072 u69 69),Z4122,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1901 101),Z2780,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
