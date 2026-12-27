import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 8560262142083443753096) (lf 8855513644349823500462)) (node (node (lf 1187975) (lf 13893009460) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 51132995510293) (lf 1157564759124345056)) (node (node (lf 10671562903) (lf 14227767375) (lf 10671562903) (lf 10671562903)) (lf 31339638497305) (lf 9298167940976408625308) (lf 3522875)) (node (lf 35736342749209) (lf 17114341563) (lf 128108608659625) (lf 3539313))) (node (node (node (lf 10000343173) (lf 10469629980) (lf 10000343173) (lf 10000343173)) (lf 15503532199) (lf 1053962173398220994) (lf 141303419347153)) (node (node (lf 11879456905) (lf 14362820666) (lf 11879456905) (lf 11879456905)) (lf 35737416605737) (lf 123709622509781) (lf 3482023)) (node (node (lf 119309428072601) (lf 123159530176596) (lf 119309428072601) (lf 119309428072601)) (lf 106115288604825) (lf 70925010313297) (lf 3457353)) (node (lf 123705863954585) (lf 70922862567457) (lf 130857723322538) (lf 3506557))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 15906611405) (lf 68726792364093)) (node (node (lf 46730922074131) (lf 15436611648) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 14967087323) (lf 3178773)) (node (node (lf 120409073885339) (lf 17047486560) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 9445746396616225063072) (lf 3490133)) (node (lf 2885984291) (lf 55531042054213) (lf 110016824868412175078228012) (lf 12886007872))) (node (node (node (lf 7379382255801213173892) (lf 109962706092076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 62128917192721) (lf 70926889525313)) (node (node (lf 99516339658901) (lf 1884355) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674337476628) (lf 123709890978005) (lf 3408169)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 127558852591782) (lf 3506533)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 9298240007368016167084) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 15436283928) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 876623) (lf 1974385)) (node (node (lf 1433735) (lf 125356405981236) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 186922681532436) (lf 1157563658807279808)) (node (node (lf 14429708439) (lf 15033172047) (lf 14429708439) (lf 14429708439)) (lf 4362543145) (lf 123710025195735) (lf 3473729)) (node (lf 35736342732825) (lf 17114341551) (lf 132506789388489) (lf 3424633))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 6241755205) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 131953878499386) (lf 14027202705) (lf 14027202705)) (lf 35737416572945) (lf 123709622509721) (lf 3211529)) (node (node (lf 7969822186296669536392) (lf 138552693194836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272302936090) (lf 12987084341976450596896) (lf 3244363)) (node (lf 123705863938201) (lf 11806492703664302850080) (lf 68726792478821) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 14362673192) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 663631) (lf 1711436585126035516)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 1810525) (lf 3424537)) (node (node (lf 1286173) (lf 17047519332) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 57731139018789) (lf 3277149)) (node (lf 11476967587) (lf 97926681079912863791333380) (lf 130307900350637) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651620) (lf 123709085556937) (lf 8657838145)) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (lf 12416622741) (lf 139103053766813) (lf 3522861)) (node (lf 2080595991) (lf 139101174472877) (lf 7584161893) (lf 3178861)) (node (lf 55528894275589) (lf 57729259970569) (lf 9298240007367613317292) (lf 2080903)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 1695949) (lf 111225898279995991999184944)) (node (node (lf 5435957257) (lf 17047126068) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 990910679573102740) (lf 3227907)) (node (node (lf 18143619751945) (lf 1884367) (lf 18143619751945) (lf 18143619751945)) (lf 12416622761) (lf 140202833862815) (lf 3178821)) (node (lf 53328528744465) (lf 2089147) (lf 1925227) (lf 3539321))) (node (node (node (lf 73735) (lf 138548935098396) (lf 73735) (lf 73735)) (lf 57727649128457) (lf 7315496973) (lf 2072789)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 119311307448473) (lf 3326221)) (node (node (lf 32437539397651) (lf 1884374) (lf 32437539397651) (lf 32437539397651)) (lf 103366643761306) (lf 123710025179345) (lf 3178833)) (node (lf 106113677861009) (lf 17248559265) (lf 62129722662989) (lf 11275395112))) (node (node (node (lf 84122371432581) (lf 131952670539816) (lf 84122371432581) (lf 84122371432581)) (lf 32438747488291) (lf 1712335) (lf 17249067231)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 53332555767885) (lf 3178785)) (node (node (lf 88521223348365) (lf 138554572243056) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311917) (lf 13134568226422339960868) (lf 3318163)) (node (lf 24741763391523) (lf 125907571875973) (lf 132507057823917) (lf 1753223))) (node (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (lf 6936768500368374268044) (lf 132505178579089) (lf 141304359002305)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515687) (lf 139103322218701) (lf 3375413)) (node (lf 1319071) (lf 139100905971869) (lf 7047258153) (lf 3285391)) (node (lf 99517145063587) (lf 12101532530700077006856) (lf 132507192090855) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 1324083581831888902) (lf 1794255) (lf 141303419363565)) (node (node (lf 9731940489) (lf 109963645616186) (lf 9731940489) (lf 9731940489)) (lf 35737416622125) (lf 122060287959190) (lf 3326211)) (node (node (lf 10330428900450345582600) (lf 16913129596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416524441) (lf 9371954918371161129118) (lf 3211591)) (node (lf 88521357631641) (lf 2089119) (lf 1630363545496281130) (lf 3391869))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 89464347826477860678565896) (lf 14027432077) (lf 1745077)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 1794139) (lf 3260687)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026781) (lf 8302034753247350751392) (lf 3342673)) (node (lf 7084274890716363292816) (lf 1614019) (lf 68726792429645) (lf 12080701492))) (node (node (node (lf 92919001391241) (lf 102266124582956) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664867) (lf 1712209) (lf 8658067569)) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 68725987057693) (lf 3457315)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 1062977070777794724) (lf 3514795)) (node (lf 55528894275619) (lf 8412670172895966150788) (lf 139104127590573) (lf 15301927012))) (node (node (node (lf 385055) (lf 12080144436) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 132506252353681) (lf 141304224686305)) (node (node (lf 17044108140563) (lf 15436677192) (lf 17044108140563) (lf 17044108140563)) (lf 1515577) (lf 139103053652125) (lf 3506485)) (node (lf 1302679) (lf 9298010295745849426076) (lf 62129453998121) (lf 3441009)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 140203907735727) (lf 13087473688))))) (node (node (node (node (node (lf 286727) (lf 14362542104) (lf 286727) (lf 286727)) (lf 125906229469349) (lf 647245) (lf 9372026984762365821102)) (node (node (lf 1302673) (lf 116560312827956) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 186923151433796) (lf 1157564759124345024)) (node (node (lf 118208171548823) (lf 14228774996) (lf 118208171548823) (lf 118208171548823)) (lf 3825639465) (lf 1826911) (lf 3350935)) (node (lf 53328528793625) (lf 1581231) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 11074084997) (lf 13892812828) (lf 11074084997) (lf 11074084997)) (lf 15503515811) (lf 5436448837) (lf 9445818464107210014928)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 26941055115281) (lf 119311441764553) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 125358553464916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864792845361676440) (lf 53332555735073) (lf 3490121)) (node (lf 123708011454623) (lf 11806492703664571351088) (lf 1941613) (lf 3539325))) (node (node (node (lf 22541666164741) (lf 11274936360) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 14832738445) (lf 1711438235534458972)) (node (node (lf 46731190509587) (lf 131954281152576) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766673) (lf 14832853147) (lf 3227927)) (node (node (lf 981871590655615122) (lf 15436906596) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064438813) (lf 1876069) (lf 3539285)) (node (lf 2886000675) (lf 55530236715013) (lf 132507057873125) (lf 1105987))) (node (node (node (lf 7379454313395251101828) (lf 11543371820) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 101553310987325458780586000) (lf 70926889394241)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 1387139475112755220) (lf 139103322218715) (lf 3457321)) (node (lf 1302559) (lf 106115557138589) (lf 1071984270166769830) (lf 3539301)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 8855504637150434525356) (lf 16912449543)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 876611) (lf 62129856716849)) (node (node (lf 1433759) (lf 15436513332) (lf 1433759) (lf 1433759)) (lf 1450159) (lf 1531274456545656852) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362543129) (lf 140202833862875) (lf 3506497)) (node (lf 53328528777241) (lf 17114341535) (lf 132506789388457) (lf 3449251))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 7315497029) (lf 9445818464106941382832)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 119311441666201) (lf 3227913)) (node (node (lf 7969822190145161576584) (lf 17047388244) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414163272302936090) (lf 12987084341976316379168) (lf 3260747)) (node (lf 106113677893777) (lf 96718788228420168508112928) (lf 59930565189677) (lf 10469212167))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 647239) (lf 14020102025498287898684)) (node (node (lf 29138736029701) (lf 1695811) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 53332555817045) (lf 3490073)) (node (node (lf 51131384569877) (lf 16108011632) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977629) (lf 59930162274341) (lf 3162463)) (node (lf 11476983971) (lf 117111747322053) (lf 139104127639725) (lf 14227767303))) (node (node (node (lf 112710479126669) (lf 125355869110316) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307602444) (lf 132505178579145) (lf 70926084087873)) (node (node (lf 99516339626117) (lf 2080835) (lf 99516339626117) (lf 99516339626117)) (lf 12685058213) (lf 123709890928845) (lf 3178801)) (node (lf 6375596059) (lf 139101174472861) (lf 62129454227529) (lf 3244397)) (node (lf 88253503491431971867082756) (lf 12101532530700077023300) (lf 1957999) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 1679555) (lf 111225344864161882050265136)) (node (node (lf 3288604689) (lf 105565599039546) (lf 3288604689) (lf 3288604689)) (lf 1958063) (lf 122610110881991) (lf 3252619)) (node (node (lf 10330428900450345598996) (lf 16107044943) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416622745) (lf 140202699612375) (lf 3195205)) (node (lf 53330676293657) (lf 17114292399) (lf 7449976939) (lf 3187075))) (node (node (node (lf 188423) (lf 17046929436) (lf 188423) (lf 188423)) (lf 89464347826477860678582308) (lf 14027432133) (lf 2072757)) (node (node (lf 1234000593027235859) (lf 109964048269376) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318524526761) (lf 123709622395033) (lf 3162383)) (node (node (lf 50031738724379) (lf 16107880560) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 141302345474265) (lf 3211601)) (node (lf 123705863905425) (lf 9445602263833815416992) (lf 62129722662957) (lf 11543085063))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 58827831894059) (lf 1695943) (lf 17114718431)) (node (node (lf 46732801122309) (lf 1753155) (lf 46732801122309) (lf 46732801122309)) (lf 8855301943827497320592) (lf 68725987057749) (lf 3211553)) (node (node (lf 121506572181645) (lf 17047617648) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 1603338648727093284) (lf 3408225)) (node (lf 29139809902627) (lf 8412670172896167502018) (lf 139104396091597) (lf 15033171975))) (node (node (node (lf 253969) (lf 17047060524) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 132506252353737) (lf 141304358904033)) (node (node (lf 7822230218758660702340) (lf 14362935368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1515671) (lf 123709890863261) (lf 3391797)) (node (lf 14966595743) (lf 139100905906333) (lf 57731139051561) (lf 3309935)) (node (lf 125905424130211) (lf 114912455614661) (lf 140203907735787) (lf 102264782405656)))) (node (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 11342766243) (lf 1794243) (lf 141303419347177)) (node (node (lf 10805715085) (lf 12482895930) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 118761685827734) (lf 3350935)) (node (node (lf 84122774184073) (lf 2080847) (lf 84122774184073) (lf 84122774184073)) (lf 106115288703145) (lf 1843297) (lf 3227975)) (node (lf 106113677910173) (lf 1144019870952046750) (lf 16040960235) (lf 3416479))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (lf 128104447402149) (lf 14832738501) (lf 138553767657652)) (node (node (lf 84672462880915) (lf 14362869824) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 6376104027) (lf 3293455)) (node (node (lf 120407194837147) (lf 15436873824) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 9445746397716005191840) (lf 3391829)) (node (lf 8265006124671624741008) (lf 1630403) (lf 68726792429613) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 105564659515436) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 62128917192781) (lf 8658067553)) (node (node (lf 117108257235091) (lf 15301640259) (lf 117108257235091) (lf 117108257235091)) (lf 33538661720085) (lf 68725718556749) (lf 3227941)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 131407277777095) (lf 3391845)) (node (lf 29140078370853) (lf 1630279) (lf 130307497500845) (lf 1884167))) (node (node (node (lf 647199) (lf 13087703092) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 141304224686273)) (node (node (lf 1252017190627065862) (lf 131954818023496) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 35737953542185) (lf 9298167940976811344076) (lf 3522869)) (node (lf 14966579351) (lf 1581243) (lf 7047028777) (lf 3457393)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 140203773485287) (lf 109961363914776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 745549) (lf 9372026984762097385646)) (node (node (lf 1433745) (lf 14362771508) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 1531274456545656852) (lf 1157564759124213952)) (node (node (lf 14429659287) (lf 1753167) (lf 14429659287) (lf 14429659287)) (lf 3825639449) (lf 53332690034719) (lf 3408193)) (node (lf 53330676293663) (lf 1581215) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 15503581351) (lf 6241787981) (lf 9445818464107210014896)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 62125695672361) (lf 119311441764505) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 15436775508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 172627352576042) (lf 12987084341976450695248) (lf 3162443)) (node (lf 88521223381137) (lf 11806492703664571351072) (lf 62129722712165) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 1711438235534458940)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 14967070875) (lf 3277079)) (node (node (lf 981886983952629915) (lf 131956697071716) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860077) (lf 59930430971973) (lf 3391835)) (node (lf 1306066984232058915) (lf 55531042086981) (lf 139104396091627) (lf 13422362631))) (node (node (node (lf 9887797112474236461060) (lf 116559775957036) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926403964965) (lf 101553901283135817486237712) (lf 8657969249)) (node (node (lf 99516071190661) (lf 16107724912) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 123709890977949) (lf 3522857)) (node (lf 2214846491) (lf 139101174472885) (lf 130857387475110) (lf 3359083)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 876635) (lf 62129722499121)) (node (node (lf 927837191354318982) (lf 131953475846196) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433771) (lf 14564368533) (lf 3187075)) (node (node (lf 1253401) (lf 15302516836) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 140202833862871) (lf 3522881)) (node (lf 53330676293661) (lf 1532079) (lf 132506789159081) (lf 3473785))) (node (node (node (lf 13221798021) (lf 15436316700) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 5167947789) (lf 9445818463007429755056)) (node (node (lf 1204243) (lf 17047175226) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 123709622493385) (lf 3326217)) (node (node (lf 7969822190145161560200) (lf 15034138720) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 172627285327898) (lf 123710025212113) (lf 3293515)) (node (lf 123705863938193) (lf 17248559289) (lf 68726792478765) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438613270563) (lf 778319) (lf 1153060608667254972)) (node (node (lf 46730922074117) (lf 1597519) (lf 46730922074117) (lf 46730922074117)) (lf 132503030800529) (lf 68725987057755) (lf 3522841)) (node (node (lf 121506572230805) (lf 16913318012) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 1603340847951945796) (lf 3211615)) (node (lf 93469629776035) (lf 125907840344261) (lf 139104396091621) (lf 14228185172))) (node (node (node (lf 112711552868493) (lf 15436447788) (lf 112711552868493) (lf 112711552868493)) (lf 130304007577765) (lf 132506252353741) (lf 141304359002353)) (node (node (lf 117108525670533) (lf 2080963) (lf 117108525670533) (lf 117108525670533)) (lf 12148056213) (lf 139103322218709) (lf 3309873)) (node (lf 6375596055) (lf 103915996946589) (lf 62129454227497) (lf 3309933)) (node (lf 88255274414894044026257412) (lf 12101532526851584983048) (lf 62129856929839) (lf 92369177608216)))) (node (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (lf 1368103) (lf 1794253) (lf 111225898279995991730552880)) (node (node (lf 5436088337) (lf 12482797626) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 119311441649815) (lf 3285391)) (node (node (lf 10330428896601853558792) (lf 16107823216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953526441) (lf 140202699612319) (lf 3227973)) (node (lf 53330676293649) (lf 17114292383) (lf 7315742763) (lf 3219847))) (node (node (node (lf 319495) (lf 94569274638376) (lf 319495) (lf 319495)) (lf 89464347826474012186542088) (lf 14832771277) (lf 1876181)) (node (node (lf 10134659219) (lf 12885549120) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 977398781112287384) (lf 3211535)) (node (node (lf 50031738707987) (lf 16913186940) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026805) (lf 141302345474257) (lf 3244369)) (node (lf 123708011454617) (lf 565315) (lf 68727060930637) (lf 11543830572))) (node (node (node (lf 110510650499205) (lf 17047027752) (lf 110510650499205) (lf 110510650499205)) (lf 58827831861283) (lf 1827023) (lf 140754603065566)) (node (node (lf 83418980732527781374738436) (lf 1753283) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497287824) (lf 53332555767837) (lf 3326241)) (node (node (lf 121508719730829) (lf 17047715964) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810925) (lf 13134568226422339960868) (lf 3440993)) (node (lf 55528088969251) (lf 8412634141899923931268) (lf 139104396091565) (lf 15033491552))) (node (node (node (lf 385041) (lf 102266661453876) (lf 385041) (lf 385041)) (lf 8707655931444491223180) (lf 123709085524113) (lf 141304358904001)) (node (node (lf 7822230220957683957892) (lf 123158724870216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1368215) (lf 139103322218653) (lf 3424565)) (node (lf 10671579287) (lf 9298023808194401697948) (lf 7584161865) (lf 3342703)) (node (lf 99517413499043) (lf 110514274869385) (lf 140203907735783) (lf 105563317338136)))) (node (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 127004935774371) (lf 1925315) (lf 132507057856721)) (node (node (lf 14026940557) (lf 13893058618) (lf 14026940557) (lf 14026940557)) (lf 62125695688745) (lf 999917878962077846) (lf 3416479)) (node (node (lf 119307817394327) (lf 2080975) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 53332690051105) (lf 3342663)) (node (lf 123705863954589) (lf 1581121) (lf 15906726059) (lf 3441021))) (node (node (node (lf 1368199) (lf 11274838056) (lf 1368199) (lf 1368199)) (lf 97318121808009) (lf 15906480325) (lf 206716776808504)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 6241869851) (lf 3326223)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 9445746397716005126304) (lf 3424597)) (node (lf 1335331) (lf 1613893) (lf 110016382146554406048989228) (lf 12483354682))) (node (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 62128917192777) (lf 8658067521)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608667668) (lf 68725718556701) (lf 3309861)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 130857454854342) (lf 3424613)) (node (lf 24741763391493) (lf 1468216364241534982) (lf 139104127393965) (lf 1884295))) (node (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (lf 1433647) (lf 8265082710607389065360) (lf 141304224555201)) (node (node (lf 10268893331) (lf 138551887888456) (lf 10268893331) (lf 10268893331)) (lf 35737953542169) (lf 9298167940976811344028) (lf 3359035)) (node (lf 1826975) (lf 12953542831) (lf 132506789404901) (lf 3482023)) (node (lf 95119098552453) (lf 8560262138234951729288) (lf 131407411994799) (lf 10201194520))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 745551) (lf 9372022478413690945710)) (node (node (lf 1302663) (lf 123157382692916) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 186923151433748) (lf 1157564758318907584)) (node (node (lf 14429642899) (lf 1753295) (lf 14429642899) (lf 14429642899)) (lf 35737953443865) (lf 1576312102422429726) (lf 3440961)) (node (lf 18143888220177) (lf 2089153) (lf 128108608430249) (lf 3408249))) (node (node (node (lf 13221601413) (lf 14362574876) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 7315529805) (lf 8892402629997261095088)) (node (node (lf 14027071633) (lf 15436562490) (lf 14027071633) (lf 14027071633)) (lf 62126769446957) (lf 123709622509769) (lf 3178761)) (node (node (lf 7969822190145161576596) (lf 131955623329876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 172627352576026) (lf 12987084341976450695200) (lf 3195211)) (node (lf 106113677893785) (lf 11806492703664571285536) (lf 68727060930667) (lf 10200743943))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 1695823) (lf 1711438235534327868)) (node (node (lf 29139004497941) (lf 17047224384) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 122060556427418) (lf 3408153)) (node (node (lf 981886983952621714) (lf 138553766936676) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860061) (lf 59930430971941) (lf 3244381)) (node (lf 11208532131) (lf 55531042021381) (lf 132507057873069) (lf 13422878792))) (node (node (node (lf 95117487743109) (lf 14362705964) (lf 95117487743109) (lf 95117487743109)) (lf 90671650296583557193433100) (lf 101553901350691461298487312) (lf 8657969217)) (node (node (lf 117108257235077) (lf 16912449603) (lf 117108257235077) (lf 117108257235077)) (lf 11363464596172608667668) (lf 121510733455517) (lf 3326251)) (node (lf 2214846487) (lf 106115557073053) (lf 1908841) (lf 3457387)) (node (lf 55528894341157) (lf 1646665) (lf 9298226494919463764140) (lf 2080775)))) (node (node (node (node (lf 1335431) (lf 17046896664) (lf 1335431) (lf 1335431)) (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 111225898279995991999184976)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 1433767) (lf 121510330671253) (lf 3195139)) (node (node (lf 18143619768329) (lf 1884239) (lf 18143619768329) (lf 18143619768329)) (lf 12953526453) (lf 123710025162911) (lf 3547567)) (node (lf 35736342700049) (lf 1532063) (lf 1080992018976014504) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128485) (lf 7315628109) (lf 2072805)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 123709622493337) (lf 3178765)) (node (node (lf 1269787) (lf 15302574180) (lf 1269787) (lf 1269787)) (lf 12550758555) (lf 123710025212065) (lf 3342667)) (node (lf 123708011454621) (lf 17248559281) (lf 68727060930661) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 15436415016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831877675) (lf 909391) (lf 17249067247)) (node (node (lf 46732801155093) (lf 14227767363) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607889) (lf 68725718605909) (lf 3326235)) (node (node (lf 121506572230797) (lf 2080998) (lf 121506572230797) (lf 121506572230797)) (lf 35738221912093) (lf 1603340847951945764) (lf 3277151)) (node (lf 1351717) (lf 117111478853765) (lf 132507057823949) (lf 1753095))) (node (node (node (lf 95118293049477) (lf 131952938975276) (lf 95118293049477) (lf 95118293049477)) (lf 130304812884109) (lf 123709085556881) (lf 141304359002337)) (node (node (lf 117110136348821) (lf 13422420040) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 123709890928797) (lf 3326257)) (node (lf 10805829787) (lf 139100905971885) (lf 7047258185) (lf 3211631)) (node (lf 95119098552483) (lf 12101532530700077023240) (lf 1648378493627121710) (lf 94568200896536)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 25841275035683) (lf 1925325) (lf 111225898279994892218925104)) (node (node (lf 5436219409) (lf 13087752250) (lf 5436219409) (lf 5436219409)) (lf 26941189365801) (lf 122060287959238) (lf 3293443)) (node (node (lf 10330428900450345598984) (lf 16912449615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12953526425) (lf 140202699579551) (lf 3342661)) (node (lf 87046201075363972919820304) (lf 2089135) (lf 7449960491) (lf 3375485))) (node (node (node (lf 581639) (lf 98967321215016) (lf 581639) (lf 581639)) (lf 89464347826477860678582280) (lf 15906513101) (lf 1876149)) (node (node (lf 10403094675) (lf 13893107776) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 1008925627771322520) (lf 3244303)) (node (node (lf 10404368998033204142098) (lf 2080982) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026797) (lf 9445746397716005191888) (lf 3293521)) (node (lf 123708011454609) (lf 581699) (lf 68727060930605) (lf 12080021511))) (node (node (node (lf 110511187370117) (lf 98967589650476) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 1958095) (lf 2105473)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 68725987057741) (lf 3359011)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 15906709733) (lf 3490145)) (node (lf 55528357404707) (lf 8412670170696942895236) (lf 132507057627309) (lf 15301640199))) (node (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 8707709976289488486540) (lf 132505178546321) (lf 141304358772929)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 12349390998) (lf 121510330736797) (lf 3473717)) (node (lf 1302683) (lf 9298023808194401632412) (lf 7584161833) (lf 3408241)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 132507192058031) (lf 10201096216)))) (node (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 11745435815) (lf 1925339) (lf 132507057856689)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 62126769446959) (lf 122060220711062) (lf 3449251)) (node (node (lf 101715631349909) (lf 14363033684) (lf 101715631349909) (lf 101715631349909)) (lf 101716973658265) (lf 53332689952801) (lf 3408201)) (node (lf 106113677910169) (lf 35738221944865) (lf 16040943787) (lf 3473789))) (node (node (node (lf 1630343) (lf 13087604776) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 13758931085) (lf 2072701)) (node (node (lf 29138736029715) (lf 125357211287616) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 1558297154291458074) (lf 3391763)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 9445746397715736690848) (lf 3473749)) (node (lf 2617548835) (lf 55530505183301) (lf 110016824881924623630434348) (lf 12885426183))) (node (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 53331750363153) (lf 70926889525345)) (node (node (lf 86321931657349) (lf 1884227) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674337476644) (lf 105181121531399715726917660) (lf 3326247)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 130857454854310) (lf 3457381)) (node (lf 55528357437477) (lf 127008023060679) (lf 9298240007368016167116) (lf 16107044871))) (node (node (node (lf 9961593105864873607174) (lf 12080242740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 1744981) (lf 141303419248833)) (node (node (lf 118207768879251) (lf 17047289928) (lf 118207768879251) (lf 118207768879251)) (lf 4362543157) (lf 9298154428528259072156) (lf 3391803)) (node (lf 1318945) (lf 12953542815) (lf 128108608659657) (lf 3506545)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 140203773452463) (lf 13892780056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252a4abc2a70745 0x5a4acc9430ad2 0xf04241441d883a 0x2576110824692b7) (w 0x884420495f8b0a 0x2324b0c57111f2 0x1bca4b1c1ad033a 0x259e3c389658f36)) (q (w 0x1e644b4c79b0f0d 0x25b634f86f492d7 0x1ca24b7c41f09fd 0x1420786910f06) (w 0x25ce3cd873a92e3 0x1d7a386c6a50e19 0x25de37b89758efa 0x1a4c34849798a9e))) (q (q (w 0x1e5435a4691800a 0x1a4e002807f0d1e 0x25ee3c4878b0e0d 0xb3412480a30c59) (w 0x11e429e497d8b16 0x25f6101897c92ff 0x1c144c0c79b0f31 0xe944c2c6471307)) (q (w 0x26264c183a4930f 0x9824c3c193130d 0x72613d82770392 0x1e72351c6a30e81) (w 0x78c16f498b92da 0x263e272853c931b 0x2324c8c5a30c91 0x2aa4c9c1a3036e)))) (q (q (q (w 0x76c16f499580d2 0x1fc34d86bc932f 0x9ea35ec71d0d37 0x1e4c353471d80d2) (w 0x266603f804f0d66 0x1be24cdc4dd0c8d 0x1524241499d8d46 0x1a7c37a873d05be)) (q (w 0x1b1a2a4c6470f3a 0x1bea379c6f30f36 0x1394210499f8d4a 0x6241d549a189e6) (w 0x157a4d2c2a11347 0x1e2c3c449a78b02 0x26ae18383a89353 0x1d4a4d6c9810eed))) (q (q (w 0x26c63cc89af8f36 0x1d643ab49b38a4e 0x26d6293870b0eaf 0x42a4dbc9830755) (w 0x1c9a4dcc2f702f2 0x1fc20786b50f2a 0x26f6165862a9377 0x26fe31986391251)) (q (w 0x270618e831f1075 0x270e25981b50255 0x5a4e2c66f1179 0x1d724e3c8970f7a) (w 0x11cc2a049c98f16 0x1f34481808c9397 0x23464688016939b 0x4a24e7c9730f0d))))) (q (q (q (q (w 0x1c124e8c4b101b6 0xb2c43749d392ca 0xb0446149d590b6 0x8fa4eac9d5057a) (w 0x275e15e81fb0636 0x15824d7c9af0e75 0x25ec1d449d987be 0x14ac34f875493b7)) (q (w 0x277e3cd875a93bb 0xadc04649e18eee 0x25a64b4875a93c7 0x91a4f2c6a10ded) (w 0x2324f3c2b7043e 0x27ae14589e982e2 0x27b63af877d0e7d 0x1a021bfc37f0119))) (q (q (w 0x27c61d989ef870e 0xb8c4f9c9770aa5 0x27de10d82f693eb 0xeaa4fcc77d0f3d) (w 0xf7c24d49fb92f6 0x27fe110824493fb 0x280640483df1005 0x280e0fd82c10491)) (q (w 0x281642783df1091 0x232503c9d30755 0xd344384a09851a 0xd344064a0b8692) (w 0x91c0e38248941b 0xe241c5808c838f 0xd2419a8858941f 0x19a4333893c9423)))) (q (q (q (w 0x11cc25985409427 0xcc40b88a08942b 0xdf61be837e9413 0xcc21bfc1a90249) (w 0x7bc11f4a1784b6 0xe4c1ca808c9433 0x287619b88aa9437 0x232393c727081d)) (q (w 0x23250fc38d071e 0x12cc1bf450f8a1e 0x288615e8a1886ff 0x1e74511c78b0e79) (w 0x69c0d488bc944b 0x28a62bd863c944f 0x28ae2a9897705bd 0x2522516c069143d))) (q (q (w 0xb82517c63d0ade 0x2441f54a31819e 0x164c2a6409187da 0x186432786029467) (w 0x28d63c5879c8c33 0xd04172898b0c89 0xf942c383e0946f 0x28ee19a82de9473)) (q (w 0x103a51ec10513f9 0x125a346c68d0e4a 0x41424c472587be 0x29061c38818947f) (w 0x290e419863d0cce 0x232522c4770119 0x195215dc2cf0576 0x143441786730bea)))))) (q (q (q (q (q (w 0x209c41688331486 0x18f43348a409487 0x290e4198a431052 0x17d4523c2210abd) (w 0x204441688331493 0x292e52185670af6 0x17d4526c3df0ab9 0x20cc4168827149f)) (q (w 0x290c525881f0ace 0x294611085609497 0x20b440f882707be 0x159c2bb85751022) (w 0x292c4174a439486 0xae40464a439486 0x294e0bf83a49497 0x295633f81b50a81))) (q (q (w 0x188a52bc509092d 0xe2c15d4a598b8a 0x296e2fa862b0717 0x157432a850d07c1) (w 0x7dc00b4a5d8bea 0x1e4c360420b8416 0x35600280d50d16 0x5cc345c0a50119)) (q (w 0x1b064b5864482e7 0x297e05b84c30285 0x2986220859d0841 0xb9a531c35505bd) (w 0x259c16f4a65819e 0x1912534ca4314cf 0x29ae3318193136e 0x902536c75b0a9d)))) (q (q (q (w 0x259c1704a6f8b02 0xf7c2bf856094e3 0x29d608282f694e7 0x29de2bc845d07dd) (w 0x9e253cc65b0c79 0x265a1afc35f04be 0x196c4a04a7b867a 0x1e743244a7d8952)) (q (w 0x1b2a34fc6f50d3e 0x29fe3c786cb8eb2 0x452540c63d0226 0x29fe024863d14fe) (w 0x9ea541c175028d 0x1a543954a8580e2 0xcdc1d14695881e 0x29c6538863c8e57))) (q (q (w 0x2a1e2558a3d129d 0x12224f9c9f31475 0x259c51d4a89819e 0x25e416f4a8b8c7a) (w 0x2a3e0d38160951b 0x62c548c0490231 0x2a561e084849527 0x2a0a54bc0d109aa)) (q (w 0x64c0894a838172 0xf042b585549533 0x2a76082849a9537 0x155454fc9df0dc1) (w 0x1d6e3ad85529543 0x1cfc350875f0aa5 0x1a743ad4aa38912 0x6241d2475b8f0e))))) (q (q (q (q (w 0x1ca6394840e954b 0xbda552c3391549 0x1cec2434aa7820e 0x3245494aa98d3a) (w 0xc244fd8a289527 0x2ab626a84869557 0x6344fdc9fb0c79 0x199c4fd4aaf8cd2)) (q (w 0x1a8635086e29563 0x1a76382869d14d9 0x2aba536c2a11555 0x1fa557c30b054e) (w 0xc2c55846b58d6a 0x1a943664ab1854e 0x1b364b3863c8d4b 0x9ec4394ab385c6))) (q (q (w 0x1b263c586c8956b 0x1d7a55bc5af0c89 0x27e62a6875f93f2 0x185a55cc21b1371) (w 0x252255dc645135a 0x28942434abd83c6 0x1b8a560c649157f 0x85417b46e393ca)) (q (w 0x2b0e269894093cb 0x121a562c34105c1 0x17c1fe4ac789a6 0xc1406781189593) (w 0x2b361b182ee9597 0x117431e89dd0f11 0x16ec55a49dd8cca 0xcec3224ab58b46)))) (q (q (q (w 0x2b461a08646959f 0x18f2512ca250c8d 0x15a42d786c18d82 0xbdc14789e895a7) (w 0x117e22f83ee93d3 0x2b5627784ad0921 0xb8256bc33505c1 0x8e2379c1190de6)) (q (w 0x1bca56cc1e30ada 0x18dc4a44adb819e 0x1cbe397840e95bb 0x231a56fc34d118d) (w 0xbba570c8330696 0x13643234ae38636 0x2b9e4ce848695cb 0x17d42ae4ae985c2))) (q (q (w 0x1aae3c186aa95d7 0x1de2576c57f0ab9 0x1c52577c7890f16 0x6940b047158f06) (w 0x2bce50f8a2d15e3 0x91a578c06915e1 0x69402c812305ea 0xe641cb808d059a)) (q (w 0xb3402e824695eb 0x2be612d81cc95ef 0x1bd451aca350c8d 0x196c57ec2e115f7) (w 0x13240678ae695ff 0x33c580c30505c2 0x1ef40464b0386aa 0xec01f849e960b))))))) (q (q (q (q (q (q (w 0x2c2611082f6960f 0x8845394b0b820a 0x140420a84fc961b 0x1406020823489fb) (w 0x265a587c3871179 0x196c1aa830315f6 0x196c57d82de9623 0x179420f84fa95f7)) (q (w 0x1cf424145e58882 0x2c563ce8b138f16 0x2c5e209841b09f5 0x2c662dd85b71289) (w 0x1e1c31e82d9090d 0x1e2c39e87990f36 0x28d43c442d98f3a 0x15641de8482946b))) (q (q (w 0x79c16c88070ace 0x1e2c39e865b039e 0x2c343fd4b1b8f3a 0x15a42a74b1d9012) (w 0x41458488c0963f 0x18f417c8b219176 0x2c3445d4b238cb6 0x2c8c2ba88c11166)) (q (w 0x1e6c3c38b111076 0x196c2db864b0f32 0x79c58f4b2386aa 0x1e2c3ae8b23117e) (w 0x230c2db864b0f3a 0xd5426483870fea 0x2c8e587865b1606 0x153c2b38a491181)))) (q (q (q (w 0x192c3ce878b0eba 0x20ec45f81e70b76 0xe1c588865b06aa 0x292659184c9161e) (w 0x2c9622b84510c55 0xae4593c3990119 0x71c00b42b9859a 0x23406f80d700b2)) (q (w 0x22dc1cb839915ea 0xae418c858b0f82 0x1fd441d87c1116e 0x2c5c5918a49070e) (w 0x18fc27e8b0f1622 0x71e58184c908fe 0x2aa15cc41712dd 0x40c046496f80b2))) (q (q (w 0x292618c8b208207 0x16457ac397164d 0x28fe2868a3e9643 0x2c9e45d8b238952) (w 0xb244f14b29870e 0x2cae1c387f493c7 0x71e0e38b031652 0x1f1a594c5f51181)) (q (w 0x213a3e3c7b10af6 0xeec1fb4b2d8af6 0x2cb447c4b2f8772 0xeec2298a5c965b) (w 0x15f42af8aeb007a 0x158a52ec5f50cee 0xb7a598c03d007e 0xdec41c4b338d3e))))) (q (q (q (q (w 0x2f456282e703b6 0x1bec18b8105024e 0x16dc32587a30e1e 0x6d426483550cb2) (w 0xe0c04642e78966 0x4ac02d8b35870a 0x6d417382f9020a 0x4144e142e78966)) (q (w 0x1fa4173832100be 0x71c49b81c7123a 0x10ec21a83f685cf 0x17f4081849c966f) (w 0x2934210852d08ea 0xf7c52b8b3707fe 0xb9c46341038966 0xb9e0e38b03101e))) (q (q (w 0x2c7c1108a73100d 0x1d743f688031636 0x16dc325879d0f16 0x17f658883550cb2) (w 0x2cdc27d84c1092d 0x24dc3aec4ab07be 0x71c4a785fd0b0e 0x11fc13182e70bca)) (q (w 0x21542648b030c7e 0x250426481c71622 0x2152173c1c705ce 0x18f418185e59612) (w 0x23fc18b81050aea 0x1e1c463880f126e 0x16dc32587990f36 0xb9c4a783550cb2)))) (q (q (q (w 0x254c0e38b030992 0x6d427e42e7838e 0x166c21045fd834e 0x2c6e315862d0882) (w 0x48a59cc303132d 0x8942874b3b81fa 0xc5c53a849d00b6 0x1d741ef81050206)) (q (w 0x203c49b85830956 0x253c48e88ed0fd2 0x49a081c47f0c7e 0x2f453e8317020a) (w 0x25040da8ae9126e 0x143e1aa83030cb6 0x2340aa847912dd 0xdec1c1838506f2))) (q (q (w 0x26421bcc2cb036a 0xde41d949918f3a 0x143c42a83210596 0x24743f4880f036a) (w 0xb5c32b865b1282 0xde613184c90c7e 0x143e4a78b0b126d 0x1e4438786fb1671)) (q (w 0x29f61aa83031452 0xc5c585c50f10a9 0x40c40788ff14fa 0x71c17388c706f2) (w 0x7fc2ac41039606 0xb9e034896e838f 0xcc207fc0ff0931 0xc841d9414f829e)))))) (q (q (q (q (q (w 0x17cc2e3862886f3 0x2c0e0a484fe94fb 0x2cf62c185f50c55 0x225e44b89a1102d) (w 0x13fa1ecc3b907b1 0x2cfe055844300d2 0x18a258dcb2f1635 0x1a40ab4b2f8bae)) (q (w 0x265623b89949683 0x2d0e208841909f5 0x2bea5a2c1e310d5 0x15dc1a08ad105b2) (w 0x1ae63b886b8968f 0x1c423b8c0410249 0x2d407a4b498d1a 0x14fc1d689c3025a))) (q (q (w 0x2cfc03480670982 0x17f423a805b0156 0x106427f43ad8966 0xf7c24e44118822) (w 0x132456888ac8833 0x290c0688ac48983 0x1e6c38787870df6 0x13fe56887990f46)) (q (w 0x270e22a84510a7d 0x2cfe1ab80d115f9 0x1fc35987930da1 0x2d2e2f5860e8da3) (w 0x2d3633a85f50c49 0x97c13b835d029d 0x1dc411c414f9342 0x2d3e54181248ee3)))) (q (q (q (w 0x283c1c480690391 0x2d461b389a111da 0x205a5a9c47914f9 0x15625aac3570682) (w 0x2d661de8b578ba2 0x159c2a48483117e 0xd0457d863d039e 0x1cf43cc879b0f0e)) (q (w 0x196c568879d0f16 0x2c844af88c08a93 0xc0c3fa883b13aa 0x224c2a482f9060a) (w 0x2d0c08184c90722 0x22f43e0863f08fe 0x231a5adc8c71186 0x1d744594b5d8722))) (q (q (w 0x15d445d88c10fea 0x2bfc31e80cf0ace 0x1e1c1a0847f0c7e 0x132456887990f36) (w 0x25723aec8bd0cb6 0x107c32a86010b0e 0x149427d847b0a06 0x6944b78459086a)) (q (w 0x13241cb8af500d2 0x1f044638b431642 0x182434488bd0cb6 0x40417b447b8c7e) (w 0x11ec15982bf011a 0x1fd441d88c10442 0x1d7417c83050606 0x2b443cc879b0ea6))))) (q (q (q (q (w 0x196c5ad8b5d1126 0x2d0c26487c1117a 0xb8a23dc63f08fe 0x78c4a2475d95ce) (w 0x1d76067875c92bb 0x9ec13884c314c1 0x2bec05e81cf02ae 0x2504456834115fe)) (q (w 0xe1c59a81ab00d2 0x11fc5a18b170992 0x18a2573c3670c7e 0x2b9a57fc4350882) (w 0xe1c4a04ae786f6 0x2b9e573847a962f 0x159c590c5f50ac5 0x2bec3f482d90fba))) (q (q (w 0x1f8432d834115a2 0xf401f87d50f7a 0x2d6e1618b3495f7 0x13241bd8afb15ce) (w 0x11ec31f847f1686 0xc0c17c8b0a95f7 0xc141c3880f070e 0x2bee57d8b0b88f6)) (q (w 0x19643f98b470fd9 0x1e6c39d8ac6968f 0x20e42bb863d0f0e 0x2d1c0678afd0682) (w 0x15dc538473b8cb2 0xe1c3f44b47819e 0x2b9e585847b15ce 0x2c2e3f681e3100d)))) (q (q (q (w 0x18fc23f8b431669 0xdec3de4b5f8586 0x1e243c5879d15a2 0x2d7c3d885770c7a) (w 0x1e2615e86590992 0x1e2418187b11669 0x2bec57382bd0586 0x11fc31f8b4308f6)) (q (w 0x19cc5a98af488f7 0x92c0e782728f13 0x1bf437d832505be 0x1e5c3d187a50e1e) (w 0x53c449834115a2 0x53e45b88b10992 0x26843e08789118d 0x2cca573c8b71162))) (q (q (w 0x1a41a08271039e 0x231c1c88af51126 0x13240a785a314c2 0x22dc45887c109ca) (w 0x53e57388c30cb2 0x78c530ca491075 0x1fd413a85c9117e 0xb7c12580cf039e)) (q (w 0x1bf437d8325158a 0x1e5c3d187a50e1e 0xd740aa889315a2 0x230c32c814f0666) (w 0x22c44d084c915ce 0x20ea0a7c47b116e 0x230445d88b3161a 0x18f445f85750aee)))))))) (q (q (q (q (q (q (q (w 0x1e6c3c3834115a6 0x55632c8ad10f32 0xc0c3ccca610fe9 0x53e0a789a1860a) (w 0x22dc573caf5118d 0x5544494afb8f82 0x2bec16388c316ba 0x2b9a586c14f0992)) (q (w 0x2d0e181883b057e 0x53c45b87c1161a 0xecc33f8952829f 0x9da586c387062a) (w 0x1a423c86290b3e 0x2cd433f85c70b3f 0x22743de88a9112e 0x2d4e1bd83670292))) (q (q (w 0x73c58585d104e5 0x2b1416f824b019e 0x1c3c37e86fb064a 0xd043cb87a30f4a) (w 0x2d442cf8b3496bf 0x1fa433f837b06ce 0x19242d1891d070e 0x19fc1d9831716be)) (q (w 0xd9c58683870992 0x254c5a98341035e 0xe1c456459f870e 0x2cd25a8c37b161b) (w 0x49c01c8105120e 0xecc2998b53825a 0x1ea459a4b5f862e 0x1a45af8b618ffe)))) (q (q (q (w 0x4bc05e80cf02ae 0x1bf437d8327158a 0x1e5c3d187a50e1e 0x19645a8834115a2) (w 0xd9c0d784c90b3e 0x20e41738b348b3f 0xdec44e87bd0fe6 0x168c0e78a3685cf)) (q (w 0x55c13b8271017a 0x54c5a98b60946f 0x4bc1258a3700d2 0x1e9437e8327064a) (w 0xb9c1a08ad10f2e 0xecc32b85350a66 0x167c17c83050606 0x14ce1b381af0992))) (q (q (w 0x2cd229ac89d1609 0x167e1c387e9123a 0x1fb224ec1050939 0x167a51bc3050606) (w 0x53c2998b058586 0xc14574414f88f6 0x168c594862888f7 0x2bd43ce84790c92)) (q (w 0x1bd446188c70f16 0x2cfc17086570cb2 0x1fd4524883b0606 0x104427e84c91602) (w 0xd5c3e0863f08fe 0x14ce0a7881901a2 0x2c0629982bf15f5 0xb1c461865915f9))))) (q (q (q (q (w 0x2c0441d830315f6 0x3441ab84c90a66 0x191a299c14f1032 0x9bc3144afb957e) (w 0x257c1d9896f0c0e 0xe1c18b867f08f2 0x254a303c0590706 0xb641724b018cb2)) (q (w 0x20cc47f80d10aea 0x1e8c38786fb12a6 0xeb43038b010982 0xae427e84c905ae) (w 0x18fc23f85fd0822 0xae61bd8b55070e 0x1c01c80f50245 0x2ba216cc00d0076))) (q (q (w 0x2154419830301a2 0xdec59a82b916aa 0xb6420884c9070e 0x11fc31f85fd062e) (w 0x33c23d42b985ae 0xdec5aa8387101e 0x110c13b42d98992 0xae416c43ad8882)) (q (w 0x53e0a78533160a 0x1e1a15cc38710e5 0x104631e82d99552 0x40c0a782b910b5) (w 0x57419782708207 0x9740e6414f86ba 0xcbe02d89948573 0x110e16382b50119)))) (q (q (q (w 0x206423dc4dd167d 0x15240aa88c28983 0x2cbc210415589a6 0x19cc4bf850b0ca6) (w 0x20c23c839b0f12 0x15dc530439b810a 0x18f22a4ca710a67 0x1bfc3cd87870a66)) (q (w 0x2f40ac812f064e 0x14ce44980690a92 0x231a2a4c50d0931 0x5542fec8bd164e) (w 0x2982303cb5d1126 0x2bd2303c6070606 0x4f4079439b8736 0x53c0b0815d0052))) (q (q (w 0xe3c1ae808d00d2 0x7fc41d414f871a 0x15142bb8275117e 0x230c034824b0b46) (w 0x2bd419286451512 0x1bf43ce87410736 0x1e943c58759118e 0x22f437886f50df2)) (q (w 0xd040aa8ac514e2 0x11fc16b814f1126 0x1f0445b88b10206 0x181c3fa8305019e) (w 0xd5c26e8afc829f 0x206213ac305019e 0x181c3fa8275029e 0x231c1c8839a829f)))))) (q (q (q (q (q (w 0x196c32c88bd1186 0x22dc4588103029e 0x6b4573414f8f82 0x2d744498155117a) (w 0x53c18287c1116e 0x181c3fa82751032 0x7243c5899082ab 0x20641ba86f509ba)) (q (w 0x26c0d68341158a 0xe4457a83971126 0x22dc31f82d70f12 0x22f446188c70f82) (w 0x53c0aa865b0cb2 0x181c3fa80cf060a 0x110c29988c2829f 0x1f0445b839915ea))) (q (q (w 0x230c5a3883a82ab 0x55422182bf0fea 0x40c463839915ea 0xd040a787c1116e) (w 0x5564d08b5d1126 0x130415f83031075 0x1f0445b838f011a 0x9d60aa814f0516)) (q (w 0x9d44498b4309fd 0x22dc0aa881909ba 0x28520aac14f0f82 0x2944f542758ce6) (w 0x1f0445b815506eb 0xb1c57a4155829e 0x55432c88c3118e 0x53e45b87c1029e)))) (q (q (q (w 0x1c020aac7a50df9 0xe3e3d183270e1e 0xf043c689750aa9 0x22640f185711452) (w 0x25121cdc839114a 0x2bf2260c5710aee 0x25bc1cd83411586 0x1a0431085d1065e)) (q (w 0x2f41c383b30c7e 0x51c20f81c90b46 0x5741c28af101ae 0x1a41c1837b0206) (w 0x53c1b38317166a 0x13fe02c8a208737 0x72c4a785570abd 0x19fc2ef820b04e2))) (q (q (w 0x72400b86190736 0x51c20a841f0836 0x2bc40ae80d701be 0xe0c1c28b3500d2) (w 0xc5c1d9838706f6 0x53c1b381030c7e 0x14ce1e083ec8737 0xe6c2abc3871239)) (q (w 0x2f40ad439b829e 0x1cf4193812f158e 0x1e743d2878b0dfa 0xd042698ad10f2e) (w 0x92c2d182728c0f 0x25bc303884a8c33 0x18fc340862105ce 0x1a41c3810d06ce))))) (q (q (q (q (w 0x72c27f885485cf 0x19fc2ef820b04e2 0x106c0e4801705ce 0x37c0a38415083e) (w 0x1a4578815d01ae 0x2cd41c38383070a 0xecc181863f06f6 0xe6c2ab836705f2)) (q (w 0x8fa105c14f0206 0x98413842e780a6 0x134c1a08ae88737 0x1a3c00244ff819e) (w 0x18861ef88a08c0f 0xe6a347c37b029d 0x51c0048029083e 0x5740b080b701e6))) (q (q (w 0xe0c1c28b3500d2 0x40c105868f06ce 0x155c0a782d708fe 0x1ae403f4029829e) (w 0xe6e1ef8ac88417 0x241a2abc3871065 0x34457d46b9893e 0x1bd65aa855709ba)) (q (w 0x1bd237dc4750119 0xa60a780290d1e 0x297a0a7c4d30e75 0xeec1f1414d829a) (w 0xf861dd83e087c7 0x18121f2c3bb07c9 0x115c301460588ae 0xf5e1dc83d68c07)))) (q (q (q (w 0xf4a1eac3b907a9 0x115428c43d38772 0x180622b86008a33 0x42a113c03d044d) (w 0x114423e410b8076 0x18601c806088a3 0x5ca031c03900c5 0xcc07d417388aa)) (q (w 0x119e224846681f7 0xf72231c44908c5 0xc40254037806e 0x136018804c8097) (w 0x141a027c031009d 0x113c2f743dd889a 0xf261da83c888fb 0x862232c44908c9))) (q (q (w 0x15bc4b04219806a 0x17be18a89e68a0f 0x28e2347c2ff1475 0x172c1af46f58776) (w 0x1bf644e889686bf 0x2bda0e3c581038d 0xc44cc46ff8b1a 0x1cee1868a7e8e03)) (q (w 0x277239ec34f155d 0x196456947418aea 0x1e2e33b8a5a8f13 0x2bca44bcb251635) (w 0x1a64002490786ba 0x1634b80048d33 0x1fa34bc6b700fd 0x1aec03f46b38d66))))))) (q (q (q (q (q (q (w 0x2ce35f80b280ff 0x71235bc6d90389 0x1cb420741c58dae 0x12fe3a284be881f) (w 0x166235dc7670b31 0x1e940e245998eca 0x16663d28598838b 0x1dea35fc77d0e41)) (q (w 0x1df435b46d78efa 0x1aee3be86ba8d6f 0x2ca36cc7590e45 0x1e6c25f40b38f36) (w 0x1ba638786e8897f 0x1d2a372c70f0dc9 0x1e4c359470f8f26 0x1c4e3ca87128d67))) (q (q (w 0x1c9a303c7950c0d 0x1e0c38d47218f2a 0x1b0e3c186c28e37 0x1cda36dc7830db5) (w 0x1d4400247238ea2 0x1fe3a8807e800b 0x1ab2207c751081d 0x1c0c35846ad8e06)) (q (w 0x1b3e38186ce8d63 0x1b7a36ac7030da9 0x1c0c37346df8e06 0x1bbe38186ee8dcf) (w 0x5a34cc7030d31 0x104c00b43b98772 0xeee1dd80168827 0x5a20dc41b002d)))) (q (q (q (w 0x217c00b4703919a 0x1cb641f80168e4f 0x5a39bc8ed002d 0x207400b474591ba) (w 0x1d4647080168e97 0x5a3acc8d5002d 0x22c400b476590f6 0x1dee3fc80168ecf)) (q (w 0x5a3bec8e9002d 0x239400b478391b2 0x4e0098420802f 0x1082005c00b0841) (w 0xedc01b4015802a 0x114c1f140378896 0xf8622983e0876f 0xeea1f1c45307c9))) (q (q (w 0x1f2438143bb807e 0x108622986f487cb 0x1cb237ac7b50e4d 0x1fa439b47038f62) (w 0x1cb63ec87448e4f 0x1d4239bc7ad0e95 0x1f443ac47458fba 0x1d463e688d08e97)) (q (w 0x1d9a3acc7b90ec9 0x1ea43bd47658f82 0x1dee3f2877c8ecf 0x5a3bec7d50f05) (w 0x15ec39d40178fc2 0x1e0e17f89f28e77 0x174400a800b0421 0x84613b82710b8e))))) (q (q (q (q (w 0x20aa3c9c0130ea1 0xdf23cac81103c6 0x14c055437d8586 0x253c11187268f37) (w 0x16c23b80aa8f4b 0x150432885388f5b 0x1ed62fd85a08ca3 0x26ea3eac35d0e39)) (q (w 0x9c23fcc29f0b4e 0x212a40ec35d00d2 0x157241fc9390ae2 0x1af401b485f8bf6) (w 0xd9444446bd8896 0x168c2d9864d117e 0x1e4e00a879290f7 0x1cda458c04914ed))) (q (q (w 0x271a39bc0150026 0x1caa466c0150026 0x3740a3472b8542 0x14ca468c16102ba) (w 0x116c4dd45338ae6 0x4c005876491ab 0x2c3ac48d9802a 0x8e246ec0150026)) (q (w 0x462470c0490af2 0x1932472c0450322 0x175432648e98b46 0x233600588cc91db) (w 0x154a4b0c0c91061 0x14f24b7c5730782 0x1344397499188b2 0x77c43349958996)))) (q (q (q (w 0xa3c1134999925e 0x26860648aac844f 0x14660848519092d 0xbdc0bc80b50215) (w 0x279e0ef854e93bb 0x57246ec88111b9 0x25cc54a49eb9506 0x277c38f49f38d8e)) (q (w 0x28861f68553142b 0x32426a89f31525 0x1194346873093e7 0x146628c849a9473) (w 0x296e56b8335140d 0x2b6252fc6e30471 0xc408a4a7f8092 0x76c5a24a838066))) (q (q (w 0x1cde00587369527 0x2362556c9d30745 0x2d6c1d948d9916e 0x93c34686ae955f) (w 0x1abe135826900ca 0xb7a3c9c00b0f25 0x129c24b4ac393a6 0x2b4e26584869593)) (q (w 0x3ca573c5a50a9d 0x119429440b7816e 0x2bce1c282ba95e3 0x2d2a57bc369155d) (w 0x4c3814b1b8b46 0xbba592c00b002a 0x21145924b27840e 0x15541e28720964b)))))) (q (q (q (q (q (w 0x1b440cb4b2995ce 0x122421483c88da3 0x2cfe3598711090e 0x121a5a1c0cf15ad) (w 0x5b408944bb8976 0x63c1d441138302 0x18bc4a44b458552 0x2d2e31788be968f)) (q (w 0xb8c0f18b470ce2 0x2244338887696a3 0x19c433d895296a7 0x231c33688c296ab) (w 0x1e1c31e857716aa 0x2d465a98b5112ca 0x64c56d823114b5 0xa6c1d14a5b866a))) (q (q (w 0x10c07d811496ab 0x1c4436283c90002 0x654186b30416 0x2d6e48486791225) (w 0x45aec1810749 0x10a452d8b5516b6 0x1b2c35187050912 0x25942b8857b0aee)) (q (w 0x2b5c5388ae90df2 0x18f2000c30d066a 0x276e2bb82ab13b6 0x221c4468a5b8326) (w 0x22445adc66f0cda 0x1b2c08c4b5f861a 0x437c8045031e 0xc345a88b5f15ae)))) (q (q (q (w 0x22445ad8b528003 0x61868001019e 0x12225a8c2950465 0xac41194b53876a) (w 0x12220e1c24d0386 0x8e2214c4870852 0x185200fc043003e 0x117411b8b5b850e)) (q (w 0x1b5c3c886e50092 0x12125afc29d0f1a 0x116c26886170856 0x112422685288857) (w 0x2d8e14d83a896c3 0x1c845b2c2550659 0x119439a87330d22 0x11941ee852896cf))) (q (q (w 0x1acc10587310e9e 0x1c343ab8b6396c6 0x14a25b4c7910f1e 0x1c2c1ee84650eae) (w 0x1c4c1d4870f0e66 0x15c411883c90e22 0x2a4408c8b690c7a 0x2d8a387c193061a)) (q (w 0x1c2c3c787551452 0xc3438786cb0d92 0x26a431e46c98326 0x1c3e2ec89448e17) (w 0x1d2410585ed0d29 0x1dcc23e474989be 0x12125b1c07f0ee7 0x276a5b4c4250846))))) (q (q (q (q (w 0x18525b5c30d0302 0x231a5b6c449089e 0x19f44a049c5938a 0x18cc0004b6f8ce2) (w 0x2dc6232852a8003 0x45a5b9c5050a4d 0x8d2018c0330062 0x44411c4b758092)) (q (w 0x8e408883a896ef 0xc240c289da96f3 0x8cc00c823696f7 0x2b5c31987f08033) (w 0x15dc31e8791133e 0x1ad256bc7f50612 0x27ec0e98607032a 0x1a3c06280d316aa))) (q (q (w 0x2b5c31987f1066a 0x1e44386899f16f6 0xc2415585770c7a 0x19b43fa88051016) (w 0x1fdc40786710cde 0xe9256bc7fd0f4e 0x2b5a5bdc339031a 0x296c45440018002)) (q (w 0x22b4337866d1146 0x46256bc7f3061a 0x271a5bec045031e 0x153a5bfc0dd01d6) (w 0x78c2a74b8183aa 0x17662d185d9114a 0x2b5c44986711159 0xaac42d40018002)))) (q (q (q (w 0xc3452d4ad7854a 0x2e0e0f182e294b7 0x25225c2c877117e 0x2e1e4488b839706) (w 0x267c52d8b85070e 0xc342bb863d0f22 0x17742e588dc9713 0x14f4285872b10ae)) (q (w 0x2d0c30b888708b2 0x2e125c5c5a30556 0x2e1c5c48b8b070e 0x267c386864d0c5e) (w 0x18f43c686d70f22 0x2e26319830d0aee 0xc34155819313f5 0x268440a4b8d8aee))) (q (q (w 0x2e4615583a2971f 0x15dc31e87910e1a 0x279a5cac30d1727 0x21dc1b4885710f6) (w 0x28c43178889172a 0x267c3198b890666 0x18f43c389df0f22 0x283a43dc30d0aee)) (q (w 0xe1c43b4b8980d2 0x18cc4488a5b172b 0x19345c58b94972f 0x27ec0ef8b769717) (w 0xdcc43b8ad710ae 0x22245c5833306d6 0x18cc44888150c5e 0x21ec06780c9172e))))))))) (q (q (q (q (q (q (q (q (w 0x1e444cf86e50e1a 0x15dc31e878d0dae 0x18bc5c2487b861a 0x21bc2e6886a96ef) (w 0x10c21686ae9717 0x8e413585530312 0xcdc15081df13f6 0x175446e88570972)) (q (w 0x21fc44485c50ba6 0x168c5a18b7d111a 0x267c35286e50dd2 0x25cc5a989df0f22) (w 0x9ae186863d0f0e 0x2e1c135838716ed 0xc3431e8791133e 0x9ae317864d0c66))) (q (q (w 0x17d42ae83df125d 0x25144a488f71286 0x159c2b8857b085b 0x14f2135c62f04d6) (w 0x1c3455246af88e6 0xe8a552c63d0f22 0xdcc42b8b778542 0x28c43868aa5102a)) (q (w 0xccc31e8791133e 0x25cc5c74aa5861a 0x1e444cf8a310f0e 0x22125c3c30d0c7a) (w 0x221c239853d0a1a 0x77c4b7887d170e 0x2e141b4836b10ae 0x22343178889154a)))) (q (q (q (w 0x267c4ef8a311122 0xc3431e87910f0e 0x21ec13583330c66 0x1c3e2ea870e84d7) (w 0x2a9644685cd1111 0x15c42bd862f0859 0x9ae43d826b0ace 0x131432a85f51115)) (q (w 0x56c2e285d311ba 0x215a216c88d0c9a 0xdac1b988770e56 0x18cc4488815085a) (w 0xc3431e87910e1a 0x10b606480cf017a 0x18cc5c2c62f1111 0x33c2168571170f))) (q (q (w 0x5a135c87b04d6 0x245400a800b0026 0x462216c5d50bba 0x27920c3c045030e) (w 0x279611a887b81ee 0x230a5c7c46d0a79 0x8e25cac8d90ba6 0x2a4c2a74b978546)) (q (w 0x18cc45288750bb2 0x176632685a30c5e 0x205c5ccc18913f5 0xdbc1b8889315ae) (w 0xccc2bb830d06ca 0x21d40678a709737 0x277c2ec83331736 0xc342bb863d0f0e))))) (q (q (q (q (w 0x1e1c4ef85d89737 0x173445285710c7a 0x2e6c454830d0c9a 0x205c1508b988bb3) (w 0xdbc1b8889310b2 0x2e6e199830d06ca 0x21d44cf81e314c9 0x15c431e8b9b0f22)) (q (w 0x1764199862f114a 0x9ae000826b061a 0x1fac2eccb8902c1 0x1fbc05e80d10fea) (w 0x1ea453d82e31476 0x28dc4bc87f10ffe 0x201c3f8857103c6 0x19342d1862f0c66))) (q (q (w 0x2c2c16f4a65901e 0xccc2a186330fe2 0x2e6e31788069713 0x18f43c8899f1712) (w 0x2e6e2b88b9a9713 0xc0c3fa83650fe1 0x29945cd8b890612 0x6000826b0fe6)) (q (w 0xcd4135c9bf1105 0x22e44908927171a 0x19c6338866f0cda 0xe923c9c9030f25) (w 0x19c44954a658326 0x1e1c31e4671913e 0x78c1868a8a9713 0x2f42ec8824971b)))) (q (q (q (w 0x240c16f82e3067e 0x29ec43288830f9a 0x78c5c688b912f2 0x18bc4df89231106) (w 0x168c400830d1256 0x18bc4914b8d8c9a 0x21944d288249737 0xd941b783711172)) (q (w 0xdcc412436f8666 0x29ec1708865018e 0x1c344cf836f1106 0x2e34199863d0f22) (w 0x2e6a1b7c801061a 0x2004338836f0ae2 0x2e62000c001113e 0x4c3bd436f8672))) (q (q (w 0x19c648c80150016 0x185c5b48749090d 0xa1c35a47498c22 0x2d6a4d2c6111652) (w 0x1c8439986b508c6 0x2d8a4d2c9a50b62 0x4d40594a7b850e 0xea45bc8691021e)) (q (w 0x1cd439886b3042e 0x11453d861508c6 0x238411982390086 0x103420282ab061a) (w 0x8dc1438696821f 0x1d2406081110d22 0xaac3088b450752 0x1a6406084888e93)))))) (q (q (q (q (q (w 0x16c42d2854b0e5e 0x1d260f281d50e92 0x1c3448b88e70fc6 0x1e1c4b987910dca) (w 0xc3431e878d0dae 0x18241ce86890a36 0x4d4142832c96b7 0x1cd439886910d66)) (q (w 0x1014024804508c6 0x8dc5a28a7a826b 0x1f8c3088617026a 0x1e140aa891711ce) (w 0x1b5c3c886e50e1a 0xaac186863d0f1a 0x1a457a413596d6 0x2f4202c161050b))) (q (q (w 0x4d42a5848916c7 0x24640f281d516b6 0xdbc418851b0fca 0xe7434486830556) (w 0x25cc4558b6b0c12 0x2034186863d0f0e 0x11408789a4826b 0x4d447082330472)) (q (w 0x1c3448b88e70fc6 0x1e1c4ef87910dca 0xc3431e878d0dae 0x22ac4068b6b0556) (w 0x18241ce86890a36 0x10343a48ae6821f 0x245c47387e3021e 0x25cc3c886e50e1a)))) (q (q (q (w 0x1e3436b878713be 0x1a2428d8b6b0c7a 0xaac1b78609073a 0x20344558929061a) (w 0x18dc4a3410f8002 0x43e000810f026b 0x1d2606080f91501 0x25524d2c51b13dd)) (q (w 0xcaa4f7c93f0cee 0x2d6e06081150162 0x2b9c59485b10e41 0x22c635e88b08b63) (w 0x2b9e4aa83871189 0x2b9a594c38712a9 0x1caa087c001021e 0xc3431e87910e1a))) (q (q (w 0x2e362d989e696d3 0x1e1c4ef8b99826a 0x43c438830d0c7a 0x2cfa087c001101a) (w 0x1b643c389731162 0x94c35d48b18f1e 0x156434685eb0b46 0x15fc1ef871115da)) (q (w 0x22c45af88fd0792 0x2a2449a894d077a 0x73c48b88e70fc6 0xb8c0f1894703c2) (w 0x1a944728ad3133e 0x1b5c067842b0f22 0x18f43c389730f1a 0x27bc4624253861a))))) (q (q (q (q (w 0x2cfc35e8a769163 0x1f8c129829d045a 0x25cc3c786d9122e 0x78c45888e50f0e) (w 0x267c5a182e303c2 0x18f43c886a5019e 0x16543084253861a 0x10ac394832d0b2e)) (q (w 0x2a04116869102d2 0x94c0c18acb0e92 0x7840e988b115a6 0x223c0678b4305c6) (w 0x245c47387e3021e 0x1a943c281551156 0x1e1c4b98791133e 0x24a431e878d0dae))) (q (q (w 0x43e000880d061a 0xf1c36486751189 0x1f8c214848912aa 0x94e5698951122e) (w 0x25cc3c886a511ca 0x10ae186863d0f0e 0x1af649f867312a9 0x19d446281930751)) (q (w 0x1e44386830d12aa 0x1af4406830d0c7a 0x10ac09a46c992a2 0x16fa215c9510d7a) (w 0x22c62a98255078a 0xa84142c28510e1 0x24644aa8675118a 0x58441889510fca)))) (q (q (q (w 0x10ac05e80c91062 0x2552215c80d0d92 0x2d0c364c8c50cea 0x1e444cf842b111e) (w 0x2544406830d0c7a 0x10c2128b668857 0x4640b485270a52 0x2a6408987491522)) (q (w 0x24fc462818315a6 0x1f8c4aa86730cea 0x1e140aa891711ce 0x1e1c4b987910d4a) (w 0xc3431e878f0eae 0x25524f7c07312a2 0x29de3f2891915ea 0xf141e0848116e1))) (q (q (w 0x29de0348a769533 0x1e44386872b10e2 0x20c40b0830d0c7a 0x10ac4f780bd0192) (w 0x43c4a886c9101a 0x43e00089291156 0x10ae11c81bf046d 0x27be1b68b6910e1)) (q (w 0x223c155836f1062 0x1e444cf83331462 0x21c2576c30d0c7a 0x2bb446283611732) (w 0x28c4447878713be 0x18f43c8899f0666 0x64c35e4aed861a 0x94c09a4b6793f6))))))) (q (q (q (q (q (q (w 0x1a941868b7d0d7a 0x25443c389730f22 0xa84438836d12c2 0xccc518888f16ce) (w 0xc3431e8791133e 0x25443648aed12a2 0x2d74462425395da 0x43c19982531652)) (q (w 0x22ac31e87910e1a 0x4406830d1252 0x2bac1ef8934821f 0x159c2bd88fd12aa) (w 0x94e4a6857712a2 0x8da087c001021e 0x23f42c9804914f6 0x116425386150c2e))) (q (q (w 0x24fc286853d0a76 0x245c3f1893514b6 0x2dac3c686d70dca 0x1e443528b7d0556) (w 0x1af64aa830d0c7a 0x1b2602181e50471 0x1af640686bd12a1 0x1f9448c8b8d0509)) (q (w 0xdbc418878713be 0x18f44aa89510556 0x58431b8947061a 0x2d0c44786bd017a) (w 0x20c431e8791133e 0xc344a882ab06de 0x20c44f7880d1156 0x223c4a882ab06de)))) (q (q (q (w 0x1e444cf88ab1686 0xa16406830d0c7a 0x23f41b7c5831499 0x1af64aa85f5126a) (w 0x14344b0c97f15e9 0x2a440c9893f13df 0x255449a894d0d7a 0x1a9418687e51232)) (q (w 0x1a446846bd8f22 0x296e288850b011a 0x9a4133843100c9 0x18f2032c1d1049a) (w 0xa14406830d0d7a 0x7460008929021e 0x154a133c50d0a79 0x18dc4a381d51532))) (q (q (w 0x1acc34b87310d22 0x64c1d482a90536 0x1f8c49a89ef127e 0x1f9448c891711ce) (w 0x1d5c3c389df0e1a 0x267c5a1888f0f1e 0x1824186863d0f22 0x255440680cd0182)) (q (w 0xccc53b816084d3 0x60439583a510e2 0x2f4064883104d2 0x43c455828503a2) (w 0x24a431e87910e1a 0x43e000880d061a 0x7461878af30765 0x2b9a134c71d1669))))) (q (q (q (q (w 0x41298001021e 0x43e31988368003 0x19b442a42539686 0x1e444cf8252850b) (w 0xe1c42a42538c7a 0x94c35ec83b0863 0x94e42387ed10a6 0x94c087c305021d)) (q (w 0x2132129c7ed10a6 0x214448cc5690c5e 0xa16429828510a6 0x94a53bc4a70a75) (w 0x441c88531232 0x27bc532884a9233 0x259438288551092 0x21143d88b43066a))) (q (q (w 0x20dc48c88510d7a 0x1fb442982850c66 0x441c8253108e 0x43f68853021e) (w 0x236c3eb89ba821f 0x21744dd42539216 0x26ea142c8630f66 0x7b23d9ca8316a6)) (q (w 0xd40df86970db6 0x33408882370472 0x169c2678b6d0f66 0x191432385b70b6a) (w 0x25cc4c086d716aa 0x63c38686e50d4a 0x27ec3c887870f1a 0xc3431e878916d6)))) (q (q (q (w 0x248a01ac33b0556 0xc343c481bf8c6e 0xb5c01a81ed8676 0x3e42f686b28d2f) (w 0x1ccc39886910e42 0x185c30884630e6a 0x2116116854e8db7 0x46402180450db6)) (q (w 0x1e443528a911502 0x1e3436b878713be 0x1c8242ec30d0c7a 0x65c36886d30bda) (w 0x1cd4059869090c7 0x59c0b2873b08c6 0x185c308809510c6 0x1e4437287870d92))) (q (q (w 0xc3431e878d0dae 0x59c42281148167 0x2cc14e82ad0da2 0x1b461e484888167) (w 0x2cfc3a486990e2e 0x217238bc6db053a 0x1a94018897316a6 0x1e1c4ef8b810f22)) (q (w 0x1532422c30d0c7a 0x277c422885d8902 0x2116186863d0f0e 0x2466224844f0c1d) (w 0x134c26784db108a 0x1e1c4c085af0c86 0xc3431e878d0dae 0x24e433b8948908b)))))) (q (q (q (q (q (w 0x2a6632184d314f7 0x46424280430791 0x2d4c0594ae79522 0x25cc3c886a51506) (w 0x18f43c389df1702 0x217642e80b3861a 0x1b4200fc01f0791 0x25cc38b46d18e22)) (q (w 0xc43c686d70f0e 0x1140218a811522 0x18f43c886a50232 0x5a41964717861a) (w 0x8b411581c495db 0x1acc39884630c2e 0x95435d85ed15da 0x1b5c3c281550e2e))) (q (q (w 0x2a0454880310f1a 0x1e443528119008a 0x1b4235dc30d0c7a 0x25cc35d86d18d1a) (w 0x4640218a910f0e 0xc3431e87910d4a 0x2b4c5a48ae68d77 0xed4241471796a6)) (q (w 0x2d7c388801e95cf 0x1b944dd868d053a 0x1134292429d8f22 0x2b4c14e4af38892) (w 0x1e443528a83090a 0x2bcc3c3897315ce 0xcb214ec78f0eae 0x1844431859702ca)))) (q (q (q (w 0x1a94541878502aa 0x1e3436b89190f22 0x185a2cbc30d0c7a 0x190a431c2ad012a) (w 0xa72541c4db0b6a 0x1a9447287170306 0x2bcc3c389730f22 0x176214ec78f0eae)) (q (w 0x21ac14e85d9817a 0x169c48687d91056 0x1a0434486430b5e 0x182431f851b09a6) (w 0x18f43c389811506 0x133c0594717861a 0x22fc2d788450c86 0x1e1c4c08a83116a))) (q (q (w 0x1aea594c30d0c7a 0x25cc5a98a83108a 0x133c3c686d71232 0x18f43c389810c86) (w 0x2cc54c46bb861a 0x190c48c84cf0d76 0x2604541878d0dae 0x2ca4186863d0f0e)) (q (w 0x2cc32084868167 0xc3431e878712e6 0x29ec45f40b3868e 0x2cfe2a688be94f7) (w 0x120459f854d1531 0x1e1c4c089df0c86 0x29ea54cc30d0c7a 0x1c5c0598a990b5e))))) (q (q (q (q (w 0xccc1a283470c6e 0x374075877c8167 0x2d4c36847179052 0x18dc53d46d18086) (w 0xd8c1b0881294f7 0x191c2698a7a9027 0x1e1c4c080b30f12 0x22e2059c30d0c7a)) (q (w 0x18fc4d24a7b870e 0x24aa4d2c8b90c12 0x22e44d289210cee 0x2a660348b34934b) (w 0x43c34b80b31349 0x24e433989488167 0x269631b8697928a 0x2d0e414836d10d1))) (q (q (w 0x246a5a4c5a91349 0x2d7e48489130ce6 0x2d9e154818f0755 0x2da63e988d71375) (w 0x1f7e3ef88e31375 0x2dae3f388eb1375 0x2d9c5b487df0ce6 0x133c5a48b5d16be)) (q (w 0x191432384d3085e 0x1c34186833b16aa 0x1f7e3c389810f22 0x2cfe2408637167d) (w 0x2d2645e8673118d 0x26043218b5f89a6 0x230c186863d0f0e 0x14940c183dc96db)))) (q (q (q (w 0x1ccc3a684650a56 0x2b4c4728a950e42 0x1e1c4b987910d4a 0xc3431e878f0eae) (w 0x7540e1832c8e9b 0x1fc30386ed0387 0x1682472c1550d6a 0x23643b285f304ba)) (q (w 0x119209cc13b0272 0x45c39080490e66 0x149c295816d0a0a 0x1b943c288e50306) (w 0x1e3c3ab87910d4a 0x334060830d0c7a 0x152c24148e58e9a 0x64429580970472))) (q (q (w 0x23413e88e5008a 0x1bc038812f0272 0x2f40b0815b00d2 0x1b9428d86850e9a) (w 0x1d5c3c389730f22 0x230c186863d0f1e 0x22dc3df88af116a 0x16e45a485a30f82)) (q (w 0x190431b88bf0b52 0xd1c42d881916da 0x230c31f8333068a 0x4e45af86468273) (w 0x1e1c4c087df1186 0x250209cc30d0c7a 0x1a1649e827d8cea 0x1a1433f867712a5)))))))) (q (q (q (q (q (q (q (w 0x2604321868589a6 0x1f7e186863d0f0e 0x582472c30d0821 0x20bc4378a959532) (w 0x1f8605e87e1122a 0x24744198a9510e5 0x1f8433a89158fd2 0x2f41a383450666)) (q (w 0x103e207876c8fc3 0x1bb415845bd8b7a 0x1f84472476d80fe 0x9f23efc7df0c82) (w 0x1a14323427d8cfe 0x1e1c4c081390fbe 0x24aa09cc30d0c7a 0x1f7e49086858ce6))) (q (q (w 0x260432285a9037d 0x22e419d863d0f0e 0x1cbc26687de8fc3 0x191c34d842f0fc2) (w 0x2d545ae8b670c8a 0x233c3e588b90676 0x26043c8870d1202 0x1f7e186863d0f0e)) (q (w 0x1f7c3f0c6751255 0x43c0598139124e 0xcec1a088768167 0x28c401a88768273) (w 0x18f43c8899f0272 0x19dc44847df861a 0x2d2626988e5910e 0x26042d38b5f8c86)))) (q (q (q (w 0x1f7c186863d0f0e 0x26045af4b6d8682 0x1f7c186863d0f0e 0x17643404b5f8682) (w 0xc3431e851b053a 0xa7644087b90c12 0x23922ecc0fb022d 0x2d7c2d78641053a)) (q (w 0xd1c42b881516da 0x18fc19983450682 0x18f43c389811506 0x191a14ec7df061a) (w 0x1f7c14e8a311692 0x1e1c4c08791133e 0x224214ec30d0c7a 0xd0409c888d0cea))) (q (q (w 0x19cc44847df853a 0x191c44684d3110e 0x260414e87df1462 0x18f43c88787133e) (w 0x74c303429d861a 0x2d7416f86b50fbf 0xaa414d870d133e 0x27ec3c880bf0196)) (q (w 0xc340c9863d14e2 0x2396385879c9103 0xc34360c5a70d81 0x1a144934b498682) (w 0x1f2c44089211692 0x1a161a08901119e 0x22e436087e1124d 0x1a161a0830d0d0a))))) (q (q (q (q (w 0x1ad405f80cb0fbd 0x2d745b38ac505be 0xd04386899f16aa 0x1f863c8863c8d83) (w 0xc9a360c8b90d82 0x10bc3488729097a 0x191405f80cb03a6 0x260456282df15a2)) (q (w 0x1e443c38155133e 0x18f425ec3410f0a 0x233c48088830d0a 0xc34059829d0f96) (w 0x18dc40340b3821e 0x260432285af053b 0x1a163fa833b0f0e 0x1a144058673101d))) (q (q (w 0x260432384d3100a 0x1a163fa833b0f0e 0x202a440c50d092d 0x1cbc40785a70ce6) (w 0x10bc2678699100a 0x31406981d309a6 0x2b143478ad10c8a 0x1a144cf89810fe2)) (q (w 0xcec31e87910f0e 0x1e9c3fb87f50612 0x7942a946858ffa 0x203a5a4c9df078e) (w 0x20043428b5f870e 0x1222059c10f0166 0x17b434d46858782 0x1ccc39c81810e42)))) (q (q (q (w 0x1a1436d84631502 0x185c4b986a516fa 0x1b243c686d70c22 0x2e043c886e50556) (w 0xc3431e878713be 0x1a64519872e8bdb 0x2e042f680c10902 0x277c3c886e50d92)) (q (w 0x1b5c15586110f0e 0x17b6186863d0f1a 0x17b436dc6371149 0x146c44d88950f76) (w 0x2a0c26787f31126 0x18f43c389810c86 0x182434487f3061a 0x88c2af45ed8c7e))) (q (q (w 0x22b2519c5830e73 0x2db626988a30ce6 0x17b445489810c86 0x1fcc186863d0f0e) (w 0x17b6059810f113e 0x22743de8af51159 0x2aa405e816100d2 0x190440b8859171b)) (q (w 0x1e1c087835306a2 0x1fcc44f830d0c7a 0x2e662f680b31126 0x16bc4548b6d0c8d) (w 0xc3431e87871302 0x227c0878b990db6 0x2e662f680b30fe6 0x21640c4836d102d)))))) (q (q (q (q (q (w 0xccc15585b70756 0x2e745b688a8973b 0x17b45cc83330c8e 0x1e44386810f1126) (w 0xc3431e87871302 0x17b605987f3113e 0x2db645186771159 0x1e1c4c0864309a6)) (q (w 0x22b25ccc30d0c7a 0x16bc36d4b9d8cea 0x2e86097815a973f 0x2e645cf8b9d1151) (w 0x1fcc44f810f0bda 0xd3451845ed8166 0xc3431e8791133e 0x22a40a78b6c9733))) (q (q (w 0x2e64449830d173a 0x227c2f688750fe6 0x29da059c10f0166 0x18dc594414f8a1a) (w 0x190c59f84d3068e 0x277c4c086450676 0x17b6186863d0f0e 0x144446c807111a1)) (q (w 0xf6c24f4a778a16 0x1cec1f78b2981ee 0x11cc25a88b30092 0x29dc29e853b08b2) (w 0xc3431e878f0db2 0x29f415a8a5a896b 0x18dc45f42b58a7a 0x1241f883c114ef)))) (q (q (q (w 0xad422c84731166 0x18f43c786d9096a 0xad63e088b7061a 0x2cfc2f688c3118e) (w 0x134c42d8819117a 0xccc19d8345068e 0x43c05986450c86 0x18f43c3898113be)) (q (w 0x16bc53b44b5861a 0xd616b80350bdb 0x16a459fc6371271 0x133c269890916d2) (w 0x5541924b6989b6 0x19045cec59516db 0x11cc13389049747 0x25cc24483c111de))) (q (q (w 0x99e186863d0f0e 0x99c5d2c63704a5 0x1e4435287b31226 0xc3431e878712e6) (w 0x1b9c12b832884cf 0xe4dd872f0006 0xc46587c30809 0x26ea001c15b025e)) (q (w 0xc12bc7ab1036 0x1f2420288208007 0x99c05e8003088e 0x133c26e80351746) (w 0x2d545ae8b6909b6 0x19043c8870d16ce 0xc3431e878502aa 0x19045ce82848007))))) (q (q (q (q (w 0x95a133c4db099e 0xc1b68821173a 0x2d9c5aa8b5d04ce 0x18f43c8870d0f0a) (w 0x133c26e8641061a 0x2d8c15a400389b6 0x206445e885b06da 0xc45b87c11186)) (q (w 0x137425a80350166 0x2daa001c10f09a6 0x2d545b384db099e 0x18f43c8870d16ba) (w 0x246c3208ba3061a 0x231c186863d0f0a 0xe08784b50006 0x2d9c5aa8b5d1749))) (q (q (w 0xc3431e87910e1a 0x46454886d084af 0x1943484267861a 0xa5c13380c1019a) (w 0x1ac4394869b032e 0xc9a032c72f0daa 0xa16133816582ca 0x334348824d0649)) (q (w 0xa1639482850182 0x9940ee8b5b0d31 0x114151842b0472 0x1efc397828500ca) (w 0x16b412b88b5115e 0x133c26d80030b76 0x55432084dd09a6 0x1a9437286e90f0a)))) (q (q (q (w 0x18f43c389730f22 0xe08784b5061a 0x75410b82510389 0x2aa406080cd0d22) (w 0x22f2032c97315ce 0x2b9c463874d056a 0xc3431e878712e6 0x70a0eec8c3116a)) (q (w 0x3040ad8691025e 0xac436481dd017a 0x1e44372878502aa 0x1bbc394885b0f7e) (w 0x25cc57388b50e5e 0x70e186863d0f0e 0x4642a580930471 0x17620eec045090a))) (q (q (w 0x334348842b0126 0x1cc02281dd0182 0x1ca436180650386 0x1e4435286e50f0a) (w 0x18f43c3897315ce 0x1963df88b5061a 0x231c039c5f30ca9 0x4bc46c84bf0a06)) (q (w 0x2f40b0815b00e2 0x16e403284b9090e 0x216c31b88bf0b52 0xd141a388c31032) (w 0xc32383330676 0x43c05984b5006a 0x18f43c3898112e6 0x21744224003861a))))))) (q (q (q (q (w 0x134c322834713be 0x260432184db099e 0x1e3436b89190f0e 0xeca01ac30d0c7a) (w 0x218c2cb8295061e 0xd1c199839d0d76 0x136c26784d30c8a 0x1b5c3c389810c86)) (q (w 0x102c186863d0f1a 0x24343ec8a9480cb 0x18dc41541c38c6e 0x21aa0e1c1c303bb) (w 0x70e05e81c30c6e 0xccc1ce803500ca 0x26043228347068a 0xd6186863d0f0e))) (q (q (w 0x1cec231847d0c1d 0x1dbc0cb807902ce 0x1c8443186d30e66 0xd1c4b98b530d76) (w 0x136c26784d30c8a 0x24643c389810c86 0xc3431e878d0dae 0x12042a681c280cb)) (q (w 0xe744ef803500ca 0x19141a383450666 0x18f43c389810c86 0xb144a94035861a) (w 0xc3c1c383b310e6 0x1cec0b38a9080cb 0xd403241c3861a 0x26043228333068a)))) (q (q (w 0xd6186863d0f0e 0x1c440cb81c30791 0x1c8434682670da6 0x18dc48541c396a6) (w 0x65c0b3811484a3 0xc3413381c30086 0x65e5a987210da6 0x1d4156847d0c29)) (q (w 0x99c3b78197012a 0x1b5c24482510e42 0x1e44352839d0f1a 0x18f43c3897316a6) (w 0x137426984cf061a 0x121c2da85af0b4e 0xc3431e878712e6 0xeb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4462655055601273933253487398715433),(1,164642911466772278387249503819332895348032340383571993),(2,14942159955973048942596),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,1080952980809744496),(12,89464347826477860678582277),(15,441055131074998500295708946842028263940121),(20,3570132465858263824716229956337717),(24,1261038684137005063),(26,23386479541994349351676140785061318486436285325337),(27,2670663),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(48,900803498022609028),(49,900812294115631236),(50,77378373745324965554421804),(57,1153061708514549982),(58,262728063642827075948761067648472957788180),(63,14942214005766452543494),(72,12101532526851584983057),(89,42705912019646023690968055298904621097),(91,7822230220408129495172),(106,1703885825068828578298268649308164),(125,152834129715218),(127,999917878961709203),(129,995364242830393397),(133,963857191877664914),(135,544757697216952384430357348476),(137,84628312547162811229478932),(154,138550612820068),(156,864790092890742843),(166,121506639339669),(167,77380661308244735919988896),(170,3383611),(178,1414163272302862367),(185,1004400035360940166),(195,84626873593023827017891857),(223,116560380067924),(226,1860009738398629923),(227,8707903660212067082409),(228,584378427639960483573290868876),(232,633898145495674338618786447494),(238,99516272115740),(246,4300319008051476642992257610620953),(261,14794640053176776130566),(264,328068427353351332450657435274670035501196),(268,161631296610338),(275,126455112851618),(297,564532698138107373520033136656),(308,4787158756095587361631035393810566),(309,116556554731572),(314,77077913344507013819007129),(318,141303418986592),(334,99516003680280),(348,1058441031329284259),(349,8892258491165993844870),(364,207264116547604),(371,55617081717386495296413829),(407,596747853952022052270171693201),(431,9335110950025413558412),(439,1085498367583903945),(442,113261577248902),(444,77378373745322217379725465),(446,7600927855912634654854),(447,68009493651589786521206920),(453,9408924958364718735494),(455,209460992106522),(461,574474001664461016664517189785),(470,8154384221869138354346),(475,126457260597382),(476,887298196832829572),(477,109412279795844),(489,1026937276964864197),(490,1026932878649892996),(491,1026937276696404100),(492,1026937276964839556),(494,192420910940190),(496,117661167575174),(497,126458200121478),(498,89070240825423),(519,13466600604851732316226),(520,4722834907814131335188),(521,923326993851793540),(524,8523395679932774949014),(525,986377388634980484),(526,1058434982672908420),(528,1049456374277546118),(532,186922681606164),(533,89464347826477860678557704),(534,9335119983066211524720),(536,12953387048),(545,8892258482369632387206),(552,1008921229187940496),(559,99135754568056224639754248),(561,12396644407632368042000),(562,12396716465226405969936),(563,12396716473473078755344),(573,4722929479556069236765),(574,201218077835310),(590,999917878962077849),(605,1531276106215890964),(606,4203864715266223545368669314891140617033949190),(608,131956697014313),(638,1135030266232471708),(639,37782510914145869040623641),(640,89465565527763905669283876),(643,109962370818149),(647,139650326143129),(652,9371954915622247915718),(665,99135643833548586854195208),(666,837765198806908986),(676,1148541614534877334),(683,12953288732),(716,1860047126492176426),(719,1581200),(728,65305546110558776927524043133746167844),(734,2271899778577775274351287710793772),(754,1144041311294373928),(758,7084364944564082810944),(759,1044941228167471240),(766,105563384709184),(768,1080995317913796782),(769,1144046262788374702),(770,1144046262788341934),(771,14499438098204019703812),(780,6936768500367971164203),(784,1040442028197363770),(808,9408852908468805959840),(824,1135035763589218428),(834,1531279404348022804),(837,7600855791170697281670),(838,14352044320389790793794),(839,1387144423317872676),(840,14647012050793696116740),(841,1582191371073917402547305542893572),(842,14794766178158820032578),(843,1157550456076796000),(845,15089787958356128956422),(846,1445714860993978404),(847,1391681011582730300),(848,3481897),(849,3514709),(850,3547417),(853,3252489),(854,3350793),(855,77380144799411771899715744),(857,14351918195407746891782),(858,14462598659850004201478),(859,1914052933927075875),(860,122059683840150),(862,11274813480),(863,3481929),(864,158654773169511348359607421739575145811079468691955718),(865,3252503),(869,3514649),(870,169883137278008),(871,3350811),(875,3481969),(876,3514697),(877,102266728906810),(879,3350823),(881,2531625),(882,3547433),(889,18135953568264067204939784),(890,774708206148550700),(893,68009789020197737504948358),(894,8634089657920746111004),(895,8892235968219517862033),(896,193140408490553001469529890820),(897,756693807639068712),(901,231455788433464),(902,3547457),(903,1139541009463378020),(905,3219781),(906,3252549),(907,8264956585624875040796),(909,3252551),(910,71333560125763489279221905),(912,14499618272979467206722),(913,3318097),(914,1040453574210543817),(915,139648849559684),(916,14610298737421724516418),(917,96718788228419618752274473),(918,1026909785281298532),(919,15053020595190753755202),(923,8634058124478226071580),(924,130857454854307),(925,4722695268184109531156),(926,34155991763765506775162905),(928,4169401060404647886880),(930,126454710026372),(932,316944085264566042436741308435),(933,117658617004164),(936,954852191243370580),(939,3514721),(940,810737003167514676),(941,1697914240901873700),(942,3394583746320766631961),(943,3121509),(946,864780198695960640),(947,729666712316706840),(950,2271823013599736708748040867020806),(952,402930214835841725045671472385083341873188),(953,222108798763054),(957,1134996176338190460),(958,1008895386771816544),(961,31435797858563760620740644),(964,563012082606768184),(965,5172611206156332458233875595272326),(969,1053962173800874068),(970,8412471988114417819676),(972,105557411561496),(973,62870636635070970534658181),(978,139649185104004),(982,72845197015620544632070284),(985,31060032041904160412696564435997506873484902563856),(986,1148547663124029610),(995,109962438172777),(1002,71333523232275341860118673),(1007,973040820109872077192202076164),(1008,237503102386232),(1020,1393950400650569263106893410370587686361759750),(1033,869298644078395420),(1038,56523776100114064710279313),(1055,1026943871617933408),(1071,1148547113166889158),(1085,12348350487),(1088,1148541614534877382),(1099,5192893615759615162255549444726960),(1112,33253131950722045235819658856919021496438337339427),(1126,8634058124478226317370),(1128,4462669911486872444990746554245260),(1130,153825244086824920865670534109678828388358),(1132,1053962173263904832),(1134,1053962173263806516),(1136,732894658104826098746225098777),(1138,209465555877944),(1140,1153060607593250925),(1142,9445872508950931800237),(1155,544755883865138966982951075974),(1162,628940037998341961406059216924),(1195,96718788444595699669467181),(1196,131956832239721),(1197,1531279404817883209),(1198,8855464037671833509925),(1199,8892371076208808763528),(1200,5192928280800945839005349337890950),(1201,8301962670360853979270),(1202,3416373),(1203,3088693),(1204,3088741),(1205,3121529),(1206,3449141),(1207,13134536690777708634148),(1208,2150158270771006118228631549427716),(1209,3416405),(1210,3481957),(1211,2924853),(1212,1391671665465532452),(1213,3088705),(1214,633898146602641110428921700497),(1215,77380144799411771899379857),(1216,3416445),(1217,3121473),(1218,1445725857519468604),(1219,316950432568003024739411361817),(1220,14056995480657136648224),(1221,3121461),(1222,11363649245956555579433),(1223,77379554490088964238868637),(1224,9445746397716004733009),(1225,8301962680807086891142),(1226,123314344747336099095494722),(1227,11363464596172608741417),(1228,1026938374327705637),(1229,14020102025496744132637),(1230,2793781),(1231,3547445),(1232,1531277205324406809),(1233,792320313167218020418461081625),(1234,1157524617553543264),(1235,1071983720276500646),(1236,3449209),(1237,96718788228413570431582233),(1238,3121521),(1239,2892117),(1240,3121505),(1241,14056995498251604688928),(1242,11843386209406458495008),(1243,115154906977543263422382112),(1244,7896035217148791111814),(1245,2150158270771006118235229424582662),(1246,77380144857964063808299177),(1247,12147720276),(1248,833265447134036008),(1249,1153045214162182304),(1250,1157564205340819520),(1251,837758600931737658),(1252,3449189),(1253,77380144799410672119652512),(1254,954858789118541908),(1255,3088725),(1256,64382716314343088936083592),(1257,2629941),(1258,797230050293841964),(1259,7121258459103539544200),(1260,1044962121573015718),(1261,4722875425365424414752),(1262,963871486468358293),(1263,3416421),(1264,3023205),(1265,7600927850414539522182),(1266,732916117681822387135441985544),(1267,13134568226422339772457),(1268,7600887309220524982406),(1269,544759510679549847462586015884),(1270,2924885),(1271,5192928280800945829995401304080518),(1272,623994323614019179416045093024),(1273,250093207523047756379608817689),(1274,31435797858558812415623188),(1275,101166412488854),(1276,1715930838636208196),(1277,38689463443202430063738912),(1278,1040450275608436886),(1279,8560329682881567031432),(1280,110514274500632),(1281,72846340749793457857699976),(1282,110514274631720),(1283,93394242224479938277670944),(1284,62266616528186768629039238),(1285,1135001668459929653),(1286,9297843596031196307480),(1287,1148531167630327942),(1288,837764093053476917),(1289,131956428775489),(1290,2924873),(1291,846779545894019226),(1292,55617081735402543207702664),(1293,1148531167227674758),(1294,9297996750854388424749),(1295,113262248198278),(1296,31435797881084508140503048),(1297,3449173),(1298,1535797850066878524),(1299,725165861937872960),(1300,1693423833534890025),(1301,31435797858561011640344612),(1302,7600900826616946598022),(1303,13873095583087851020344),(1304,11363577188362517651481),(1305,1085498367583789219),(1306,1697927436652216380),(1307,92369177747509),(1308,2271892346101135253292025345753104),(1309,11363487115820214427684),(1310,1040450275608436889),(1311,1148541614534877337),(1312,140198202048540),(1313,206718655463452),(1314,72845492298656254203773062),(1315,130857454854313),(1316,105564458917952),(1317,72845381487569829492818054),(1318,1071984270166909129),(1319,9408924972660920344777),(1320,127558852591785),(1321,11806641357087226429496),(1322,72846082657525256311808153),(1323,1013430327178879174),(1324,77380587593335932066791632),(1325,23295191482364529195977744414300965562619775918214),(1326,77077913371533560996495553),(1327,93393356740225405496360968),(1328,105563384447016),(1329,11363757330148387823652),(1330,96718788372538105631539225),(1331,1697890048626040868),(1332,5755654397764904976412),(1333,309517654397435780977037541401),(1334,38688319745069859333283872),(1335,69823915520289693616095396),(1336,4722834890219999109140),(1337,1040457422434017446),(1338,118209849376921),(1339,105565263790144),(1340,1693422186348159032),(1341,140201960308800),(1342,77380661380310575825158317),(1343,6003873047657843363565381251047449),(1344,38689463402654638174027796),(1345,14020102025498623385677),(1346,71334187369106840803901597),(1347,139652406780057),(1348,1531270607113986073),(1349,38689463443201880307965988),(1350,32644834507258870775586852),(1351,66498041368780108373065868),(1352,84627500849882925092773908),(1353,1026915276597567525),(1355,102762421346442267177951261),(1356,7600927848214710820998),(1357,107598567396306945705582628),(1358,118761685827737),(1359,2924841),(1360,10957852425724612870180),(1361,3837377677627759034388),(1362,9335119953372283437108),(1363,118209849376915),(1365,38688319745069859534610464),(1366,11400664334042961215536),(1367,633887566915114844499362447494),(1368,34155991619647569920262169),(1369,4722834888020774387732),(1370,628930365964487648478820671589),(1371,14020102025498623516732),(1372,64684320512399743386796166),(1373,316950433158370914133973893168),(1374,1144039653234778149),(1375,209463139803156),(1376,4612172457770383540244),(1377,1445688469493293092),(1378,11363757331797856657428),(1379,1531292599292960788),(1380,1013431976379097286),(1381,10330559516384881221640),(1382,7121271974300132548756),(1383,14020102025498287677499),(1384,14020102025497213886517),(1385,1531277205727518740),(1386,8301994210404001357972),(1387,864785694038827049),(1388,732894659137843769623208861704),(1389,25691887528330433447272456),(1390,17047134308),(1391,1144019866857480245),(1392,1144019868937855029),(1393,7121289988698977632404),(1394,14020102025497549439005),(1396,3394583748519991353364),(1397,1148550411701772486),(1398,1414162721406181399),(1399,3088753),(1400,58492847021109628928128247370734632976),(1401,1585337444088905807),(1402,140201558147206),(1403,633901772273133180306750439558),(1404,842268249215500451),(1405,4722929483406306148372),(1406,38690238328050715803951124),(1407,9445818464106203160752),(1408,139654083911805),(1409,9298154428528259072029),(1410,12953460909),(1411,14899929223),(1412,127005942423702),(1413,8412471985915394564120),(1414,12953534522),(1415,140202765713472),(1416,4612122918172334858281),(1417,231453372358724),(1418,209463139803204),(1419,15033966688),(1420,1080989263283986477),(1421,111229994015636605253779536),(1422,8449577152597792981016),(1423,1603343596999450660),(1424,9408924972660920205478),(1425,140202833797273),(1426,1053962173263708200),(1427,6936804533563640938629),(1428,122060219670551),(1429,140197933613080),(1430,126457260343401),(1431,77380144857950869467300013),(1432,130857454854279),(1433,37782916774041237798166564),(1434,113262650851462),(1435,8560284664479895593158),(1436,1387141674136084521),(1437,6789122479188067115144),(1438,77380661380308376802107568),(1439,123157449834592),(1440,56825896815999337094086801),(1441,8264992624863697272860),(1442,96718788228417968478035985),(1443,17047724132),(1444,15385052987366054371333),(1445,139101106634816),(1446,77077913394053208803385520),(1447,539807145985594446414204797064),(1448,89467041267289802433413156),(1450,96718788228420168508104745),(1451,8892375604548789969060),(1452,8892375604547246391365),(1454,96718788228420168507973657),(1455,12953255960),(1456,1585337444088799264),(1458,1414189110826131482),(1459,792320313167218020417991286801),(1462,227053178150954),(1463,141304224292960),(1464,58492847021109628928119240171479891984),(1465,106390194929469984516341791),(1466,732891938021731961982089986073),(1467,96718788228420168508088361),(1468,435610613691051215563112932005624942895125),(1469,96718788372538105564430365),(1470,84627205701977745270145041),(1471,6863004036023486423098),(1472,13134568226422339739683),(1473,93096660083167395827752980),(1474,139100301328436),(1475,16979361844),(1476,228707009364024),(1477,9335119948974236925996),(1478,69290471875923219447813386792812060730),(1479,77380144799411771899748512),(1480,96718788444595699669467177),(1481,4722875425365692973097),(1482,76473302901278406085574720),(1483,732891937394493123879929782280),(1484,316950432826225916573483606041),(1485,139102448812116),(1486,1860046576668868667),(1487,6863004015679568191546),(1488,8117414157133615890459),(1490,448166334445281627679515459600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369359,get4 s2369359 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369359 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32440983871229 0x1d62db8075017a 0xd42dd881300c9 0x2561a3899a80cb) (w 0x65e14382830465 0x1e1c4c0809500c9 0x2b72032c30d0c7a 0x1d403281c3870e)) (q (w 0x43c0598003006a 0x24ac4f7891e8007 0xd649087cd1206 0x233c2d489bb099a) (w 0x1963e58901085e 0x1d607580dd0ea1 0x19143238065037d 0x2d9c5aa87871302))) (q (q (w 0x18f43c8870d16ba 0xc3445c833b124e 0x2cc08788b903da 0xc3c55740658006) (w 0xccc1a28865037f 0x18f43c389810c8a 0x7b648187cd061a 0x16dc4328361037d)) (q (w 0x7b60f689030f9a 0x742128c5950649 0x95e49387cd1206 0xd8c32384d91049) (w 0x1e1c4c082570666 0x249c01a830d0c7a 0x43c001806503da 0x16a414e40038166)))) (q (q (q (w 0x1960b283a4806b 0x26ec0b2c2a90745 0x1fdc1848b550f4e 0xd418480650ffa) (w 0x1e44386878502aa 0x191c26d84cf0c8a 0xc2431e87871302 0xd640087f50676)) (q (w 0x7b60b3816d0a4d 0x43c0018b5f0069 0x2d745ce89ba8007 0x133c26d8b6716aa) (w 0x1edc43c887f10ee 0x260451886470c8a 0x1e443c3870d133e 0x4e4186863d0f0a))) (q (q (w 0x24043608882806b 0xc3401a87cb119e 0x95e1c38890806b 0x43c00180350682) (w 0xecc1618a0e84cb 0x994518825684cf 0xc3431e8791133e 0xd60878003006a)) (q (w 0x191212bc5a70c89 0x12f40aa898104a2 0xd0431e87850f0e 0x1f2c46789011106) (w 0xc087830d006a 0x169c4f7880a806b 0x2014394880f1006 0x134c26784db0d22))))) (q (q (q (q (w 0x191406280d303a6 0x260456282df15a2 0x18f43c88787133e 0x1ffc3f88a370682) (w 0x20043fb87a70ffa 0x43c00180350f52 0x143445040038166 0x228c29e88a3115a)) (q (w 0x2cc087864309a6 0x185c22c87871302 0x1e3436b88930556 0x1fcc186889f0c7a) (w 0xc0878b9f0006 0x1e1c2698b8c806b 0xccc3f9830d0c7a 0xd4442c8353102e))) (q (q (w 0xe5c52d42519126 0x1ef44b0889d0f7a 0xc40b80b3113a 0xc42c88ad04cb) (w 0xccc44f82511146 0x43c449835106a6 0xd600180351152 0x2262128c06902c1)) (q (w 0x6fa141c8a514e6 0x22a20dfc89d0f7a 0x2c3401a428583a2 0x1e2436d40358006) (w 0x137445682651152 0xd432384d31146 0xc3431e87871302 0xc087889f0fe6)))) (q (q (q (w 0x21642dd86da84cb 0x260401a864504ca 0x1fcc186863d0f0e 0x2162132c003021e) (w 0x205c132836d16ee 0x2604087864709ba 0x1e4438688930f0e 0xc3401a889f0c7a)) (q (w 0xa12132c0030fe6 0x19140df88590b6e 0x1e1c4c0889d0f7a 0x205a0dfc30d0c7a) (w 0x9940df83631336 0x2604059810f006a 0xc3444f863d0f0e 0x22b201ac0030fe6))) (q (q (w 0x216401482c3141e 0x224c44e87bd06aa 0x28c2059c7f31732 0xd443a80b3061a) (w 0xc3431e8791133e 0x43c001889f0fe6 0xd619d8a768007 0x14ac241842308c9)) (q (w 0x27ba059c19309a6 0x2cc41f81bf8ce6 0x2d545ae86b30e62 0x1f5c4a4892f16ce) (w 0x242c4a2890d0fb2 0x288c3ab8637117e 0x1e8c3ce87a10e1a 0x15c42bd8577006a)))))) (q (q (q (q (q (w 0x18dc4a24265861a 0x11cc2fa8622850b 0x159c47b8943107e 0xa144d286371292) (w 0x191c32284d30b46 0x15ec2bb803504ca 0x293c49d40358ae2 0x19cc132c92d11ea)) (q (w 0x43c01a8002850b 0x25244f7892e806b 0xa5e48687d9107e 0xa7647a83df1259) (w 0x189423c828905a1 0xa262fa855f0c46 0xa8e4078a0115d5 0xd43fd88091016))) (q (q (w 0xc2bb857b0ace 0xab658a8642806b 0xc01a85710385 0x2bac1ef891e806b) (w 0x249c49288f11256 0x15ec2b380350387 0x121201ac0030aee 0xa5a15ac79d1446)) (q (w 0x2c1dd42978d2e 0x23cc357850b0026 0x173c2e1845313de 0xa245758b310e72) (w 0x53c49842898bea 0x99414482c3965a 0xf3400942898ace 0xfdc2f880250772)))) (q (q (q (w 0x88c2ae83ff14ae 0x11cc2538a7307be 0x1fa448e88ff126e 0xa8c3fd42d1929e) (w 0x202c2b388090af6 0xf7c44042a38aee 0x24cc1e4c4a70653 0x2bf44a984d3127a)) (q (w 0x23ec4a580cf0682 0x27bc4794405911a 0x2cc4311845308e6 0x174416185f515d6) (w 0x159c14282650512 0xa261688940850b 0xa1614b8567050a 0x222c4488a4f1109))) (q (q (w 0x2cb2161c4ff10fa 0xb0c142440b94ba 0xc342b3857b080a 0x1e2a142c5710aee) (w 0x53c22a89310fa2 0x102c33a84730d5e 0x159c144856704ca 0x10141618297050a)) (q (w 0x15ec2b88567061a 0xd40e182a30aee 0x15dc2bd8567021e 0x188457540358006) (w 0x226445388a9115a 0x159c2bd8577006a 0x134c4c340038006 0x70e4e4854c806b))))) (q (q (q (q (w 0x1cfa142c2ab1345 0xad432142898d7e 0x41c4fe429789a6 0x21a41b388288547) (w 0x99e1b08266856b 0xb0e2678b150c8d 0x165409b86cf0e5d 0x153209bc325064e)) (q (w 0x279a202c3c10ae6 0xd841d9440b8b76 0x288c4ad4447858a 0x134c32384858f3a) (w 0x12f64c582de896b 0x12fe2d781e30c8a 0x13fe4ba879f0c89 0x185a2cbc40b0b76))) (q (q (w 0x26b430845d98dae 0x19064db864a8c43 0x1a5e1638471165d 0xbda34cc4590c4d) (w 0x16ac4f346af8626 0x150428886fa8b57 0x11b42a046b18a76 0x11cc20046bb89d6)) (q (w 0xc040f189f48d7f 0x1b261668a4a8d83 0xbf41d289d31461 0xe9c4c186448d9f) (w 0x2b6a368c2a70b6e 0xb82369c19305fa 0x69407a46d5933a 0x21d207ac12b0252)))) (q (q (q (w 0xe9236dc34d0676 0xaac47046e7830a 0xc4455c46e9860e 0x1b0606786c08ddf) (w 0x1bee2a689ed0905 0x1c460d582c90765 0x1842397c1931355 0x274c170474d8b66)) (q (w 0x11742bc86148edf 0x1e7e23088d48f17 0x1e860208295047d 0x15323d4c04107dd) (w 0x78c45247ab93c2 0x26bc24147bd90ea 0x1f2621d83d88f87 0x14a23e6c3c11149))) (q (q (w 0xf0454447d988ba 0x204e1a883a28fff 0x149240dc3bd0a99 0xfc2410c6431362) (w 0x167413042898512 0x7f4037827b04e2 0x21764cf82de908b 0x191a431c70d0749)) (q (w 0x1fe432248819366 0x78c27f85548ff3 0x22de1e086c089ff 0x2d62465c0cf15f9) (w 0x6ac59a48d5839e 0xaa40ca83aa9207 0x10bc26687288553 0x191a486c6470c8a))))))) (q (q (q (q (q (q (w 0x73c1204915899a 0x153450a83ea9233 0x304066860692c3 0x16a40ea8970930f) (w 0x64c269852683ab 0x1a543a783dc9317 0x64c33183aa8d2b 0x16b62d686449347)) (q (w 0x131a4d2c2c10c49 0x19cc32a413b8276 0x15f457549ab8a1a 0x69e0d38378935b) (w 0xde659e83991489 0xa0a0cdc19b0119 0x20e2141c5750ad2 0xa0e2bb82830442))) (q (q (w 0x2264110857b1071 0x26be2b38a4d0abe 0x22b414188a90bea 0x157a141c8a71142) (w 0xc6c12049b38be2 0x17c452649b78596 0x66e0d5819a93a7 0x9ec13885c704c1)) (q (w 0x27862fa89aa8357 0x18f433488ad1146 0x27be0ec869093db 0x27b645389ed1141) (w 0x27d64508b231159 0x18f44f686671151 0x27fe18c89fe93db 0x1932500c9690a9d)))) (q (q (q (w 0x31c57e4a158992 0x136432d8357060a 0x414252849a948b 0xb261648b349497) (w 0x79c31e896714c5 0x296e2d4864492cf 0xc9a4e5c4ad1395 0xa3c0e643438686)) (q (w 0xd1c419428d851a 0xf7c2b14a5d915a 0x5bc3454a638b0e 0x1a2e332894082df) (w 0x2a5615582fb0745 0x1f0c2924aa9869a 0x1cde41187368f87 0x2242411c96505bd))) (q (q (w 0x252447f892b152e 0x7cc1dd8560952f 0xbf41d24aaf840a 0x2b6e26c88809573) (w 0x2b9e06880c71001 0x91612080a10489 0x2c36331866b12a1 0x22da367c3350d9d)) (q (w 0x2cb649c88b78ae6 0xa7440289211096 0xf6601283d8965f 0x2d4e17d83010fe9) (w 0x2d4c41d82fd0fd9 0x2d66269864696a7 0x2d6e09380210255 0x42a5afc22305ed))))) (q (q (q (q (w 0x9fc349410b82ea 0x1a4e0ca83250382 0x16663cf860b0b31 0xbba3cfc05d0491) (w 0xa9c4354b6386da 0xa9c4324b69917e 0xa9c4334b6b9172 0x8043934b779176)) (q (w 0x2e40854b8d83e2 0x14c0fe82488173 0x8c123410b857e 0x9141694b998482) (w 0x26c432542d38482 0xf417b49b18a56 0x26043234b9d8076 0x13640c689b09747))) (q (q (w 0x27e64fc86489363 0x20343f8834d0fe9 0x2ea60bc82f6974f 0xefe1df83c312e1) (w 0x57a5d5ca5b1219 0x127a0afc35d027a 0xa242414bad820e 0x21403085ee8513)) (q (w 0xf8601f83e0975f 0x9024dccb9d1371 0x87c15b8baf0046 0xc1441b42b78bde) (w 0x2ebe2c085608bdf 0x722388c7111669 0x161c4ec407180e2 0xb9a5d9c2211763)))) (q (q (q (w 0x8845d742e783fa 0x9a61b38268976b 0x2ede1b985cb0c99 0xa1227fc5af09fd) (w 0xd344654285860e 0x16625dcc66309a6 0x4c39345998c1a 0x154a5ddc91d002a)) (q (w 0x19221e1c3c303d2 0x97c1984bbd8ebe 0x1b8e37182de977f 0x2b860da81a915c1) (w 0x2f061a68b4712a9 0x247648e800b1775 0x56c037813d0e4d 0xeda5ddc35d02c2))) (q (q (w 0xfc1f143b7807e 0x108601f842087c7 0x2e2a44ec89d1199 0x2dbc4e2470f8e1e) (w 0x10b62e5842c919b 0x274a03ac0ef00e9 0xc342f749c58b06 0xb9e15f82e68bdf)) (q (w 0x2d9a4e9c30716f9 0x198c4c54b67860e 0x2dbe1a38ae49317 0x2aba15bc315056d) (w 0x12ac51e4aaf8b02 0x27a65ce89e896fb 0x276a000c2290001 0x4437749db8612)))))) (q (q (q (q (q (w 0x211600488448ddf 0x26c2388c3150e21 0x198436849b186a6 0x1ac64e186b08da3) (w 0xefa01ac6630069 0xd3427f43b5876a 0x13fe2248598877f 0x1fe2059c6630165)) (q (w 0x105c2f44599855e 0x199c4ed45e18bc2 0x1bbe00786ee8bd3 0x1b423fcc6631361) (w 0x19841df46d186a2 0x16663308598877f 0x26c619080590245 0x17542a781e710e5))) (q (q (w 0x17c42d049c38b46 0x19c24edc25f0b8e 0x2be25c5c5d70b8e 0x81c3bd4af983de) (w 0x12b43284bc383ea 0x74c348465189de 0xc2431e4bc583c2 0x208e1a68822978f)) (q (w 0x2f262dc84d70c95 0x1b1610586c501f5 0x253a1e9c3d3005d 0x18925e5c5f10be6) (w 0x26043214bcd8ace 0x16ec1e089f8979f 0xe2e1c583b297a3 0x18925e9c06f04f5)))) (q (q (q (w 0x9c221bc62b086e 0x27242a74bd584b2 0x277c2a64bd78aee 0x3042434bd98f0e) (w 0x2f76067848697b7 0x285e1ae8141142d 0x2382023c04708bd 0x2d4c2b985af1542)) (q (w 0x21dc46288bf1076 0x117e46187f51166 0xb722aac5af0aa9 0x277c2aa8889069a) (w 0xefc47b4aa192ca 0x2a8437086e910fa 0x12452f82dc8dd3 0x1ba444688fb069a))) (q (q (w 0x201c1df880a8dd3 0xc1c37443bf8fe2 0x15cc47d43bf877e 0x15e447b46e9928a) (w 0xefe1df86e90ada 0x15ac2aa897705b9 0x21344288b53069a 0xb761df88371082)) (q (w 0x8421dfc5db0029 0x52108c2770bae 0x2322aac5dd0b96 0x2074198828d02ee) (w 0x96c007835d03de 0x15e60078a2c851b 0xcc21dfc5c9077d 0x20da374c25b06ba))))) (q (q (q (q (w 0x1fc4446887d11c2 0x212c155893c903b 0x110c146821091c3 0x5dc2bc800f142e) (w 0xa3612d835d0662 0x25de1a68ac30745 0x28b644682ab106d 0x7de0fb83bf04f1)) (q (w 0x253a1dfc4ef0a71 0x25ec54a4a5f8722 0x21444ae888c92f7 0x222c0f1894292bb) (w 0x2f7e1c888549543 0x297a57cc21d15f1 0xe444aa4be18446 0x20725f2c63117c7))) (q (q (w 0x1e444cf86e505c6 0x28dc43b481d8c7a 0xf7c40e4a378612 0x26e424685410a32) (w 0x123619180bd0d06 0xef41e582dd08bd 0x12343da8015088a 0x2f4071814d146e)) (q (w 0x5dc0e681cf0022 0x231c4bb8890829b 0xc24181887685bb 0xb743da801488bf) (w 0x73c0a6816109ee 0x230a0a6c45f039a 0x13040a6865d0cb2 0x198434e8a94829b)))) (q (q (q (w 0x2f9216ec34d0ada 0x23422180a9029a 0xdd414586e902ee 0x7dc14a837d04da) (w 0x18e41ae800f142e 0x2be42bc8bdf0c62 0x96c52f8be1039a 0x252416e88c6829b)) (q (w 0x9dc2d1837b0722 0x2f840e681cf029a 0xd7412d8a1703ee 0x297c57c857917be) (w 0xb741c8889085bb 0xe444a942dd8c72 0x53410882dd091b 0x15e452f8af90c72))) (q (q (w 0x5361ae8a1704b6 0x199c462838112a9 0x18c40a68be28423 0xb762aa8954829b) (w 0x15e41be84f784ee 0xd740078a1704b6 0x9e234ec8c70d07 0x285c12d857905ba)) (q (w 0x7bc42a42dd86ba 0x2a1c49b46e985ba 0x58422280f307ae 0x3ce004801109f2) (w 0x1ed60b080bd05c5 0x1e2c47f8b7d126d 0x13d43ae8941101e 0x267c36b87b50992)))))))) (q (q (q (q (q (q (q (w 0x1d7618487910f1a 0xc243c5c5770c79 0x16842f586050eba 0xb5405480f3002a) (w 0x255444883750516 0x7bc0e786830c12 0xa5416e81f504da 0x285c12d857903ee)) (q (w 0x1ba40a6835d001e 0x13dc0a6892b0d3a 0xd7450b825b0af2 0xa3424640f38722) (w 0x15e41ae827903ea 0x2542136c0f304b6 0x3cc13685551716 0x15545c540f3942e))) (q (q (w 0x9e40fa828c84db 0x96c50b835d04da 0x284c461426d8af2 0x193413b84f506fa) (w 0x195c1ae8951085a 0x13d41be88bc8517 0x199c2aa864d04ee 0x9b414582110cca)) (q (w 0x285c1ae80f30cae 0x3ce2bc825b001e 0x248a108c34d097d 0x18ea136c8470ae2) (w 0x3cc31f814d03ee 0x88c0e681f50af2 0x3ce1ae8a1704b6 0x24f20a6c3c11545)))) (q (q (q (w 0x249c446880b1772 0x248c067880683ef 0xa3656183aa8517 0x20da16ac1051261) (w 0x297a16ec8890ae2 0x13fc307442d81e6 0x260c409448d8c22 0x13fe17a856489ef)) (q (w 0x2f4a2aac1fb15c5 0x134c51a457983fa 0x18160ca869a8b43 0xbda31dc4c902b5) (w 0xd442cb468381fa 0x1a760bf810e8d37 0x1ba648680bf1789 0xab61e085af0559))) (q (q (w 0x1ae23aec5b70c89 0x244222ac45308aa 0x114c22b845509fe 0x11562da864a88a7) (w 0x1600286dd03d5 0x7ae0ca82af0755 0x2ac222bc34912ad 0x1b0c07d44ff8326)) (q (w 0x149c212852881f7 0x21c42e88950884b 0x78c42e45b58e1e 0xd2c3b782848d73) (w 0x8e2142c301018e 0x22dc49346c38dc6 0x160c23983f68dbb 0x1c3e1ed83ec8dc7))))) (q (q (q (q (w 0x1ed62d9856d13cd 0x1b764a286dd11f5 0x20764a188b711f1 0x23cc48f88b7125d) (w 0x1a844f2811490bb 0xb8c37c86f70d96 0x25e417143018602 0x24460f1856d0b5e)) (q (w 0x76c19e82a50d85 0x59c049876c867b 0x91a049c1150232 0x28c20b3c0a30152) (w 0x26743ff476d940e 0x25de010849092af 0x960fe8243004a 0x28c24cecaaf14dd))) (q (q (w 0x11e42a0495792ae 0x279e1de849093cb 0x153a503cadf12a9 0x255250bc1e30b5e) (w 0xab251bc87306aa 0x114c4b142ad89a6 0x236229808c92c7 0x282250fc453143d)) (q (w 0x114c4c94a0988a6 0xaee22982ba9327 0x27a2483c453120d 0x114c22149e988a6) (w 0x283e2298a0e8887 0x2bd250dc4531435 0x114c1ba4a5f88a6 0x2b0e2298b3486eb)))) (q (q (q (w 0xdf200ac4530029 0x114c009437d88a6 0x2e229800a8027 0x74256fc45315ed) (w 0x114c0df41d188a6 0x2a662298a98837f 0x99a364c4530d91 0x114c0cd426788a6)) (q (w 0xde622983788337 0x1c42481c4531205 0x114c164471188a6 0x5be229816e8593) (w 0xe2a134c45304d1 0x114c4f1438b88a6 0x3ce22980f293c7 0x2b92216c4530859))) (q (q (w 0x260448644538cc6 0x29ac4d185a70e0a 0x78c146490d8556 0x2b964a889470556) (w 0x1f5c46d86911219 0x78c0e9895d1216 0xb8416f80cb017e 0xaac3b6490d85ae)) (q (w 0xb823b6c9511252 0x1c144b289810dd2 0x29ac4d1828d0b4e 0xaac48087cb119e) (w 0x64c3b681f71772 0x211a0fbc10d05ae 0x7de0fb88531772 0x169e304851b0cd6)))))) (q (q (q (q (q (w 0x1c1c0c9866b0749 0x157a374ca3112da 0x198425f476d8bea 0x2bd633183a49347) (w 0x78c1d288230e09 0x23ea57bc8471246 0xbf617e88f10dd2 0x1ba64a084f51065)) (q (w 0x2cd649084f51049 0x21544a488b71255 0x33c2698ae89717 0x2f7e4aa892b17a7) (w 0x2f4e4628bd31171 0x2ada0fbcb0d03ed 0x2e2c47f4b0d8cc2 0x2cb659689209717))) (q (q (w 0x251c494895711f9 0x25143ff88fa97c3 0x198c0c98af697c7 0x126a57bc34d1772) (w 0x2d1a5f2c03b007e 0x208c4aa4be78ae2 0x15c431e86310f0e 0x19a431a894903c6)) (q (w 0x2f9c4aa4be99282 0x24ac0678bb91502 0xf7c24d80f717d2 0x64c3348937129e) (w 0x218a24dc8c71282 0x2b2c4958631140e 0x2f1c02487910d4a 0x19a424d88ff0af6)))) (q (q (q (w 0x126e46389410326 0x2ace0f185711565 0x33c5dc8955168e 0x19a449b84a31256) (w 0x18c45038ab897cf 0x15ec5e387910e1a 0x126c5f388ff096e 0x4344a086690326)) (q (w 0xf2c48e449b918e 0x129c1ef89c50dc6 0x2fa631a894897cf 0x19745f38953097e) (w 0x231c3188955140e 0x253c1ef84a714ae 0x2f045384beb926e 0x33c33385771566))) (q (q (w 0x25242b886c09783 0x254c371862f077a 0x129c4a783df1782 0xb444a946c1926e) (w 0x2acc2b385771292 0x2554503865d14e2 0x2fac49580cf0d82 0x2af2360c8c707ce)) (q (w 0x1e444cf82df0c6a 0x2554503865d1452 0x1b0447f88c70c62 0x19745384abd8936) (w 0x33c3178955140e 0x15ec55e892b1716 0x215424d86c111fe 0x15dc4fd449b918e))))) (q (q (q (q (w 0x15ec2bb88fa8d83 0x15c45458898957b 0x2f0647b839103c6 0x171646185c51729) (w 0x18f25cac3351071 0x1242117c2df045e 0xe444554beb879e 0x2fbe1a6833517db)) (q (w 0x2fc62b888231711 0x19a44978bf383c6 0x293e2c18a4e97eb 0x1302572cae5126a) (w 0x2baa5fbc56715d6 0x267c4868aeb8b06 0xf7c5fb863d0f22 0x64c3348ae517ea))) (q (q (w 0x2a845f88942921b 0x2b9633482d7129a 0x2b9424d8bef1219 0x78c5338a28921b) (w 0x23da533c94711fa 0x2ae2572c66917e6 0x2b9451487910e1a 0x64c4868bef14ce)) (q (w 0xb7a486c49b0cd2 0xd3455cc1e30d9a 0x24fc49c883f0cba 0x243631a8631121a) (w 0xd04572c3911125 0x1e444cf82df17e3 0x196c0f185710c7a 0x243446288bf117a)))) (q (q (q (w 0x2436318849b0c6a 0x260441189ef1755 0x1e1c06580bf1047 0x15bc31e8bab94e2) (w 0x21442fa836f1082 0x212431a884d0f12 0x212c32e834d109e 0x210c41e87af10a6)) (q (w 0x126c318890d1076 0x24361c8889e86df 0x26b2360c2ab0d81 0x247c4938bf387be) (w 0x8c611883aa97eb 0x33c3698a710ede 0x2292369c1930cd2 0x33c5598bf98722))) (q (q (w 0xcd424d836f121a 0x2ff60678ab297f7 0x9b448681e31515 0x18bc5fd86d31246) (w 0x2a2e334836f0936 0xfba5fdcbef0935 0xa5436c85d10d32 0x29b4555878f10ca)) (q (w 0x23c42bd80491452 0x17d42be8bf507b6 0x169c3698925135a 0xdbc24d8bfb03ee) (w 0x7de54581930cd2 0x2bdc4a38bfd1251 0x19a41b78a8b03ee 0xe44367883883ef))))))) (q (q (q (q (q (q (w 0x19a40c981f7108e 0x230a0fbc36f0936 0x169e4598665149e 0x18bc45f88b71566) (w 0x1a6606788bb1182 0x1a644628bf117a5 0x126c0fb88b91076 0x8545a841f786de)) (q (w 0x2cc42b1839706f2 0x1bdc2fa85830d42 0x23d417186571426 0x20fc59781e31566) (w 0x4343178939165a 0x2484067893b1096 0x15dc132893c8d33 0xd3453885670af6))) (q (q (w 0x33c34c893f0cba 0x7dc490884b117a 0x188a0fbc49b06de 0x26e2132c5f50b06) (w 0x18d4494436f8446 0x2fbc4c646998c5e 0x18f43c8899f128e 0x247a369c6670aee)) (q (w 0x1164328498d8c62 0x18540bf8925105a 0x19542f585e90792 0x1b4c337898d0a1a) (w 0xaac0fb849b0d32 0x18f43c686d7050a 0x23f2328c6670aee 0x2432369c94714fe)))) (q (q (q (w 0x2a544c6c3350c62 0x126c32886990da6 0x1e44372870d0556 0x2aa433385770c7a) (w 0x15dc31e87910e1a 0x19cc4a846518cce 0x18d448f46998cde 0x18d45fa89248da7)) (q (w 0x24c44d689329373 0x17d44934a6d87c2 0xbd42af4a7f924a 0x12842be85f50932) (w 0x18bc494894d12a2 0x26e64dc8a6d0a1a 0x2cf429b8b3102e5 0x11cc2fa89cb072e))) (q (q (w 0x24cc25684ed0b06 0x29fa0b9c91f1262 0x13b628686550c62 0x12b4194417382e6) (w 0x24a44a689350653 0x21720b9c69902e6 0x2542276c4ed0c62 0x13b44a6893513c2)) (q (w 0x126c34c89b902e6 0x252a0b9c65103ee 0xca649989270652 0x168c0f185711519) (w 0x24c43698265125e 0x13b619484730ce6 0x267c4d4822f0755 0x191c3d1879d0e1a))))) (q (q (q (q (w 0x14dc29f84c902fe 0x11cc276850d094e 0xd3432e83290ce6 0xb7c31a895c845f) (w 0x23ec5148791133e 0x1e42194c2d7124e 0x28a449784ed8d72 0x249235cc8f314da)) (q (w 0xeda4dcc63513c2 0x1434250849713c2 0x9b455c89229397 0xca435c89b91396) (w 0x5cc32e834d045e 0x5ce0fb849b0ca2 0x137c30b840d0b81 0x1ccc3a3876b08c6))) (q (q (w 0x7e00f87130e2a 0x12439d887b046d 0x2f745448429003e 0x1b944b986d713a6) (w 0x1e341a683490d4a 0x18f453887910f0e 0x199c2bb82851566 0x1d2a00fc0cf0556)) (q (w 0x142c2e980130016 0x1ce452c865504ca 0x24cc2c185f508e6 0x8be34c89351262) (w 0x18bc4a68bf312a1 0x11d402083f8850b 0xec1de808d0602 0xf7c20c83991546)))) (q (q (q (w 0x252c260894512ba 0x146c0b9801f019e 0x143408682d70646 0xc060fb84a70936) (w 0x13d4574834b1059 0x11cc2fa85370992 0x33c32a82930602 0x129c24d850d02e6)) (q (w 0x293c4a8430183ee 0x8bc1428301129a 0x146c0b9801f0d32 0x7dc08682d70646) (w 0x29b442e42858936 0xca631789508603 0x18bc1fcc9e11299 0xca623f83010652))) (q (q (w 0x1b7432a85f51039 0xa14180850d0652 0x7c23f849b0d32 0xc8c0fb851b02e6) (w 0x1c92142c10d05ae 0xf244a54329894e 0x9921e4c6731266 0x1036498893308e6)) (q (w 0x1032118c2310de5 0x6fa1e4c3c9029e 0xf241808abd0f8e 0x19142d1823102fe) (w 0x29c4264896d0f3a 0xd3457e876f1462 0x33c00f82850cba 0xb5c191817308fe)))))) (q (q (q (q (q (w 0x7dc28d849b021a 0x13bc4f383ec803f 0x31c3c788190db2 0x15ec39d8a29017a) (w 0x278446141738092 0x18c446281730cb2 0xf6c1ef80f71166 0x230425084970932)) (q (w 0x14da0b9c8bb0a1a 0x295c46c84f108d2 0x2d2a118c3df094e 0x17ec11888b3116e) (w 0x1434460866f0caa 0x8c60b988b91176 0x22ec28683291181 0x15ec5f88a70850b))) (q (q (w 0x5fc09c86f28603 0xfc1c881bf1126 0xc0432c88c3135a 0x22cc02488b7117e) (w 0x8c44628103050a 0x22ec0b988b9019e 0x126c16b801f1182 0x18d4426401f83ee)) (q (w 0x18c4429834d0f12 0x214201fc01f1076 0x213c01f817393c2 0x7dc24d801f1092) (w 0x1b3c264869c807f 0x214419a866715d2 0x19541c885f51072 0x20ec08688530cde)))) (q (q (q (w 0x126c424850d109e 0xfc42380cf03ee 0x281456441bf803e 0x15d40b942319092) (w 0xd3453882311082 0x211c06781bf0cba 0x213c424850d007e 0x126c0fb801f1076)) (q (w 0x277c50b8be8803f 0x196c2bb863d0f0e 0xfe4a0863112aa 0x2acc3d280bd17d5) (w 0x14644a4856109ce 0xf7c31a85830546 0x196c49b894f0946 0x18c44aa8a451066))) (q (q (w 0xfe01f89531282 0x5ce1a0837b1159 0x18d44a481e305be 0x23fc5148791133e) (w 0x18c44aa865b007e 0xfe4958941003e 0x4c00a800b0e89 0x7de1c3801e837f)) (q (w 0x541dc403f807e 0x15c447b42318026 0x1e5453442858af6 0x8d414080928603) (w 0x28545ee40938d86 0x254c35189751386 0x195c34586f90dee 0x78c2b88ab305c6))))) (q (q (q (q (w 0x25541b5862f1292 0x7dc01f80cf003e 0x25040b98bde86d7 0xdac1c3863f08fe) (w 0x2e0a1b5c01f007e 0x26843a1899f0c5e 0x33c4a089551066 0x7de0fb836b007e)) (q (w 0xf2626a833f15d1 0x4c00580150ef9 0x168c1b4864c88d3 0x2b1c4e78a4286d3) (w 0x2ba224dc0cf148a 0x20a426fc4dd06ae 0x33c1b581f70936 0x18bc4aa403f807e))) (q (q (w 0x4c00a874a83ef 0xe1c0fb436b8016 0x13241b488728937 0x254c5ee87b50a9e) (w 0x1bdc37186a312ea 0x129c17183bd0df2 0x2e2c0678aa307be 0x15c449b86311256)) (q (w 0x25544a4867d03c6 0x7c01f849b129e 0xa21b4c01f070e 0x28dc0d788ad06fa) (w 0x11ec53888330682 0x15dc31a892b019e 0xe7432b867f12a6 0x2321bec7e90c7e)))) (q (q (q (w 0x11d65398475044a 0x14242f885cf1239 0x11e44bf862b0c5a 0xc580857d059e) (w 0x6bc3f4837b1586 0x33c08184df1066 0x4341be86351256 0xda401f801f073a)) (q (w 0x7c1c38937129e 0x254c1de86e286fb 0x129c1ef89111546 0xfc4958b8b019e) (w 0x15c40f1894f06d2 0x126e49b837d1292 0x285c4a9867f13c9 0xd0416f86f712ea))) (q (q (w 0xdec56188ad036e 0x12842b881e30fd2 0x12404944e7926e 0x1b2c35085bb11fe) (w 0x1be437b869f17ce 0xd5c48882e312a6 0x13842648833018e 0x24dc24d84e709de)) (q (w 0x253c4a481e30ae2 0x7c1ce87e71236 0xfe1be8369007e 0xfa049c659097d) (w 0x7c218801f070e 0x24ac5dc81f6803f 0x255201fc8c70c6a 0x15bc5d543698c62))))))))) (q (q (q (q (q (q (q (q (w 0x246c47587e7145e 0xd3401f89490cd2 0x276447f437d918e 0x1e244a9858506fa) (w 0x253c1108369069a 0x25244638937003e 0x24da1b4c941007e 0xdf64a7801f1766)) (q (w 0x23fc51789cf0ffd 0x25241b4892b06fa 0x25044638669007e 0x161448c82de807f) (w 0x259c4a989d5133e 0x28bc2b787890f22 0x196c1a086351292 0xe744a0863112aa))) (q (q (w 0x22b449b8bb311fe 0x253c110831506f6 0x2d1a1b4c03f003e 0x18f43c389730ffe) (w 0x2ecc47f868b0aea 0x24ac00f894f126e 0x15bc0a6437d86d2 0x9044ce81cf1292)) (q (w 0x25520a6c5850596 0x15d41be8a710682 0x33c0a689530d16 0x23fc45683691256) (w 0xc545d98aa706f6 0x253c1108937007e 0xa9c146403f803e 0x1c1c1d2414d83ce)))) (q (q (q (w 0xda6170896d0597 0xdf6331834d0326 0xb2e33181930595 0x2282218c5950655) (w 0x12fe19a849b8722 0x7a273c6311269 0x18c44a645199766 0x15d42b488f68b83)) (q (w 0xcd43188bec8be3 0x18c449f4651807e 0x25142b788fa8d17 0x18342a6469d8be2) (w 0x18f443187908d73 0x284c31a85190d3a 0x19442e0868b0326 0x16143b644e789ce))) (q (q (w 0x1704345c2210ca3 0xf8436483788d87 0x19b42b18399072e 0x17d459889350442) (w 0x84c12146cf8b0a 0x10dc05185d50016 0xb34289862b0c4a 0x84e3368a5f0caa)) (q (w 0x139c00f86c3007d 0x84e39c821289cf 0x139e27386311189 0x24bc3c486511265) (w 0x7c11086350d87 0x1b76273834d007e 0x24e2371c34d14c9 0x1b8c49e86f38f12))))) (q (q (q (q (w 0x1a7431e87910e1a 0x197400f8bb30c6a 0x1b7627386dd069a 0x1b8e121804107d9) (w 0x17d400f8585148d 0x1e1a36ec03f0dba 0x19742b7863d1046 0x26243224713869a)) (q (w 0x26a416f863d0a8e 0x18d44a182cb12da 0x24ec0c9834d0cba 0x1e22165c4e70dba) (w 0x22fc32888c317e2 0xb2c46082210c6a 0xb2e01f801f09ce 0xb2c273c387007d))) (q (q (w 0x151e25f88ba8597 0xe4454487cd1131 0x1a7431e878712e6 0xfc33483350c5e) (w 0x1c563ff8b4a8dbb 0x15d431e878712e6 0x1b7446188b30cca 0x224c19f88188dbb)) (q (w 0x22e419a889e8e8f 0x18bc4d982128ed7 0x146436e85850bea 0x7c110854705ae) (w 0xb2c01f83910ed6 0x1b7619a89c68427 0x34003800f0eca 0x84e01f83910426)))) (q (q (q (w 0x1dbe45c834d1251 0x22aa3cac5671501 0x20765dc87cd866a 0x207446281391125) (w 0xb5c109876f0722 0x229a109c2cb007e 0x230419a881d8722 0x84e01f82131047)) (q (w 0x15d44918a7305f9 0x247c558814d05fb 0x64c33482cb124e 0x247c2b482fc829b) (w 0x19a453242fd924e 0x2176518896d0e0e 0x18f42b3876d05f9 0x64c1d287071352))) (q (q (w 0x84c16588b90cd2 0x1db601f801f0442 0x84c42e85191175 0x1a8c38a88b30eda) (w 0x1db4518885d0df2 0x1e2449345198426 0x29cc53189230bea 0x1b643d482428edb)) (q (w 0x27ec0ff878f052a 0xbf422e886514f2 0xf6c2fa8927029a 0x248c2c08baf0abe) (w 0xdf406580bf0e26 0x233c3e5876d11e2 0x2174494891f1202 0x14645e986690326)))))) (q (q (q (q (q (w 0xb2c01f801f0442 0x217446040bf8426 0xb2c10980bf124a 0x32e1c888a2817f) (w 0x23d20a6c8bd066a 0x15a42ba893914e6 0x194449e8a1314e2 0x248411080cf029a)) (q (w 0x2fc45e893b125a 0x139c165803f003e 0xd7c237891c807f 0x4f439381fd0f36) (w 0xafc034815d0282 0x22b457c8a1f035a 0xcd441986e910e6 0x1fa4463834b0692))) (q (q (w 0x2da05fc3330a36 0x178c0b0815d108a 0x14f423780a9013a 0x13d44b1864d0c5e) (w 0xd2c19a8816816f 0x2dc52f414d8e8e 0x2c1c1cb83910cde 0xe442fd85f5029a)) (q (w 0x151c28686310caa 0x43416b80bf0cde 0x2de199803f003e 0x28c1dd81ef0485) (w 0x258c15f83bf004a 0x13bc2ff855b011a 0xeec0518a18804b 0x258c15f82e7077e)))) (q (q (q (w 0x41c1cb8a5f05e6 0x128424b82210932 0x2fe2508be50a1a 0x224a109c7cd1189) (w 0xb5c1098139069a 0x281c109c3910273 0x208c4a740b7816e 0x1ffc47f40b7816e)) (q (w 0x1a8c3178bb31292 0x18c44958a310df2 0xb2e49b801f016e 0x29c42b4862f125d) (w 0x247c49980cf0cce 0x2dc00f88bb0d9e 0xdcc0ad42f38c7e 0x115c0d6812f10ca))) (q (q (w 0x1c3459a8825064e 0x1e4405e80c702aa 0x15d431e8a710f0a 0x22e449388f10cce) (w 0xfc28d89cd113e 0x199c5f142fd816e 0x17d4317869d0c7a 0x14345d8866f0caa)) (q (w 0x1a8c00f803f0442 0x28c44b287870df2 0xd7c38a88b286bf 0xbf451886f90d46) (w 0x143432a85f51762 0xe441cb863105e6 0xfc165866f0732 0xb2e00f8221016e))))) (q (q (q (q (w 0x73c2a583db0dc5 0xb0416f864514a2 0x260436c88730b0a 0x1e3c4b38953133e) (w 0x15bc3c487910f0e 0x18d41108949145e 0x7c1108bb111fe 0x3ec39442f3926e)) (q (w 0x2b42d681150302 0x2abc43983e906d2 0x29cc2ac81c711fe 0xef42d185451292) (w 0x1a8c3ce8a890c8a 0x136c26785670d96 0x232c53886f912da 0xbcc49580cf1462))) (q (q (w 0x231c4aa865d126e 0x88405b88eb1236 0x2c8207dc2cb003e 0x1e2449982f38b0a) (w 0x16143c488c285fb 0x8844d3855f117e 0x1594210855e86bf 0x7c361893486d3)) (q (w 0x115c05f887086fb 0x1e44063870d1062 0xfc4a8863d14e2 0x2fc5b443bf803e) (w 0x31c386882b0746 0x159c31e8a710f22 0x143432a86570abe 0x884165863506fa)))) (q (q (q (w 0xfc07d80b7003e 0x195432b83bf0f12 0x26ac2af85670a1a 0x88431a837d007e) (w 0x2dc16580fb003e 0x31c05f882e8843 0x2fe4b38a7110de 0x195c1df8421128a)) (q (w 0x157c4d586550ace 0x18d41be803f0a1a 0x3ec05b82210596 0x79c43843bf803e) (w 0x267c41882df004a 0x18f45388791018e 0x7c4a389510cce 0x10862fa869d007e))) (q (q (w 0x19140128b1910d5 0x1e1c06389811056 0xfc00f863d14e2 0x2fa012c5f50d3a) (w 0x108432e80250f12 0x4241df85f50d3a 0x126424b8be5020e 0xdf428684a11766)) (q (w 0x7c11080b7007e 0x9631a80fb0596 0xd7c3c485f51185 0x18d401288c5117e) (w 0x3ec16580b7003e 0x219c2db8932804b 0x24bc4d381c70bea 0x19141de85a30a8a))))))) (q (q (q (q (q (q (w 0x25b4351879d1512 0x33c5188a710df2 0x7c49a891f0cba 0xd7e4d5869c817f) (w 0xa2e086828b14e1 0x29c43c480cf124d 0xd7c32e828b8516 0x2ec44d389ab17c2)) (q (w 0xd7e00f803f017e 0x199c1bec57514e1 0x23f44948951019e 0x16dc0e38860877f) (w 0x2a2432283bd0b46 0x1be44b686a30f3a 0x71e00f88f11462 0xfac088860d0755))) (q (q (w 0x168c2ac83bd07da 0x1b6416f8645039e 0x1e3c386899f1302 0x18f453887910f0e) (w 0x160432e81c70aea 0x4dc45441c7803e 0x6045578391015a 0xfa42d18acb0ab2)) (q (w 0x1e745448645077a 0x133c0aa86cb0d46 0x1bc437c896d09b6 0x28c4574847b14e2) (w 0x244c47188fb019e 0x2ebc1ed81c7124e 0x197400f82210b02 0x2b434e828a815b)))) (q (q (q (w 0xd7c2fa83bf0cba 0x7c11080bf1762 0x230c32c837c815b 0x1ffc45f89a70bea) (w 0x1be45d886a31166 0x22ec46280cf1462 0x3ec01280ad1172 0x2dc00f82210596)) (q (w 0x2b63378654804b 0x156435f823d0c59 0x122c32483bd0b46 0x129c23985370992) (w 0x252c1db86730b16 0x21b43a285b7175a 0x156410281ff03e6 0x2a2432283bd0b46))) (q (q (w 0x25b42b386a30f3a 0x33c5188a710df2 0x253432e8635124a 0x143405b801f0c5e) (w 0x230401f894f1262 0x2b5441640bf804a 0x153405e80c7077a 0x1e744cf89c905c2)) (q (w 0x256458685af0f46 0x250c46080b71296 0xedc318894d017e 0x24c428684a1092e) (w 0x31e012803f129e 0x1b2429b84e1112d 0x31c339858d08e6 0x2f9424c83b70212))))) (q (q (q (q (w 0x143400f84a1092e 0x9401f894f1262 0xe94333894a818f 0x53c29b817f08e6) (w 0x3ee253850d0cde 0x197453885450c89 0x2a2447c80fb129a 0x1a8c383879d0ffe)) (q (w 0x2ba437c896d0992 0x31c49280cf1462 0x253c46080bf1286 0xfc05b80251262) (w 0xd043c48948804b 0xebc4a98955133a 0xe7428d867f119a 0xdec4568937154e))) (q (q (w 0x2de18a894f0442 0x160455782451585 0x2fe18a8221154e 0xccc19f87111065) (w 0x255c47f40c78fd2 0x2dc06380bf1292 0xfc49b87e91766 0x944a7837b115a)) (q (w 0x18c449540fb803e 0x28c29f413781f6 0x278c4af8b9900c2 0xc5411084990212) (w 0x2ecc2c282b71326 0x1aec284891c80c3 0x26cc15b899300c2 0x25543c489530b0a)))) (q (q (q (w 0x3ec49584a1026e 0x2dc05f8949018e 0x8845d9837b115a 0x4343f4894f126e) (w 0xe1c012803f003e 0x287a00fc305004a 0x1fd2012c8ad034a 0x15cc515403f941a)) (q (w 0x251c47e81e30782 0xc6458440619252 0xd2c0c6828c816f 0x202c4d18806817f) (w 0x1fb45a9880d007e 0x188432240c7803e 0x186030885281f7 0x1a4a09bc05b0119))) (q (q (w 0x2e7452f414f830a 0x78c1e08a2a838f 0x7406287de83e7 0x2a7200ec2e105be) (w 0x88c2b041ff876e 0x95c5418728840b 0x25b43838a94847b 0x1892145c2fb05be)) (q (w 0x297c054c6230152 0xade2fa857d0b9a 0xb2e16381a5065d 0x2d5403281650d69) (w 0xb8618c81c682cb 0x25ba197c6c912bd 0x198c5ac433f953e 0x122416d855286bf)))))) (q (q (q (q (q (w 0x23216dc97313be 0x4c3b3437d834a 0x191c267823c877f 0x1086289865487d3) (w 0x256a237c5851349 0x78c4b7448b8992 0x6c40cf808c89cf 0x10405e8122833f)) (q (w 0x1b6435183f10912 0x10ee21d84fa8a33 0x12f61a084bd15a1 0x293402d82910119) (w 0x2b62148c57f14e6 0x2f437281250082 0x41431e8ab30f22 0x15dc00f880f126e))) (q (q (w 0x156e54388fe8a8b 0x231c503835f12a9 0x173627389488b5b 0x277c4c085ad0c5e) (w 0x2dc42a45e38f0e 0x188631a892a8bff 0x2a54312c70b0e0d 0x15dc3178a070c5b)) (q (w 0x17fc463866705fe 0x7c4078937020a 0xbfc15585448cff 0x19fc2ff89490cce) (w 0x7c4078937020a 0xdcc4744545918e 0x256c419854d0992 0x18bc4a48a970782)))) (q (q (q (w 0x260422b85ad10e6 0x1e1c386897313be 0x25042ba863d0f22 0x12a449588ff0d0e) (w 0x199c2a284a50956 0x7c40782d70c12 0x115e46382ff126e 0x120a2a2c57b178d)) (q (w 0x288c43982df11aa 0x1e8c3ce8b11133e 0x18d449585ad09a6 0x231c17f8a0712aa) (w 0x1c3a33fc57d0c5e 0x191c54e80410902 0x2f44c086d9024a 0x18f453887870f1e))) (q (q (w 0x7c4078937020a 0x281c4aa865d0c42 0x2504168857b0c5e 0x15f405b88550cfe) (w 0x7c4078937020a 0x115c4a988c705fe 0x21cc1658a1e85a3 0x25bc1a488ad11fe)) (q (w 0x277c41982df0d1e 0x1e443c380d1133e 0x18c4495863d1566 0xbfc3f4801f101e) (w 0x25240f185710cd2 0x25943c38bc68c43 0x78c3108a0705be 0x19a44a482ff0ae2))))) (q (q (q (q (w 0x4144a085ff118e 0x188600f880f126e 0x1a1e49b89fd11fd 0x1ba443980f31775) (w 0xd244f680bd1066 0x25d43c68aa30696 0xf044b78a2b0f06 0x414318892b0d0e)) (q (w 0xbfc00f880f126e 0x254c310851b118e 0x25240f1857108ae 0x197436640f385a2) (w 0x3cc503895505be 0x231c17f857103c6 0x2da079c2d11292 0x178c31e42d1820a))) (q (q (w 0x23fc4a0857b0cd2 0x129425584a91256 0xbfc168885501e6 0x24dc00f880f118e) (w 0x24ac1e4883281e7 0xbdc3d280db01ae 0xc5c1bd88ad1282 0x7c4078937020a)) (q (w 0x1e9417b42d1817a 0x36e49b810501b6 0xcf62bb83030679 0xa21a4c67d15bd) (w 0x21cc1a489551602 0xe743f48609067a 0x4ac020837b115a 0x2d6c09380db1256)))) (q (q (q (w 0x203c18b8937020a 0x40c4aa4029803e 0xa44a9862f14aa 0xa4403180a10146) (w 0x24ac095839d0fd2 0xb441c2822901b6 0xc5c5ad81270606 0x203c49b80f3020a)) (q (w 0xe0c09b4029803e 0x1bdc4ba896f11fe 0xa44a481e305c6 0x4ac3f48303070a) (w 0x49c06d892b017a 0xc5c49b810516b6 0xa600f880f01e6 0xa442a80591585))) (q (q (w 0x24dc08287e90256 0x7c40780f3062e 0x134c51a8a788053 0xc0c32d83410207) (w 0x25040fb82918af6 0x24ac25588ff0952 0xdec4568029094a 0x7c407893701e6)) (q (w 0x256c290863c85a3 0x277c35185190f0e 0x78c1e0896f0ec2 0xc0c2bd82d11292) (w 0x24ac0798317020a 0x250425588ff094a 0x203c49b80290952 0x3cc18b85e5003e)))))))) (q (q (q (q (q (q (w 0x7c4078937020a 0x1b043178a068053 0x3ce46386690606 0x36e08f80e701b5) (w 0x5fc33f80f312a5 0x92079c9410052 0x2fc1468833066a 0x18840f189530556)) (q (w 0x250433480f31292 0x5fc3f4801f101e 0x9646383030052 0x24ac06884df03ed) (w 0x6a441983030c6a 0x7c4078029004a 0x14bc06d8490817f 0x36e49b81050932))) (q (q (w 0x36c49583c10ab5 0x15c40f18a2b077a 0x9457080bf1292 0xa400f880f126e) (w 0xe0c0cf40258606 0x260431785ac817f 0x15ec3348bc70f0e 0x250446384ab11fe)) (q (w 0x94252892b0952 0x1fa449b8029017e 0x277c2e6801f101e 0x15ec3348bc70f0e) (w 0x12a449588ff1282 0x231c01284a50956 0x1fa449b8029017e 0x4142ff801f101e)))) (q (q (q (w 0x9600f880f126e 0x7ac014c01d0d69 0xc0c19a806516aa 0xe443f940db8cd2) (w 0x1c344cf80db01e7 0x18f43c2879102aa 0x1ff418180250aee 0x19a400f87a70fee)) (q (w 0x1945aa8028823f 0x3cc014c303066a 0x1c344cf86d9008e 0x1e143c8878f02aa) (w 0xf6c3fd857b178e 0x17d42be89ad149a 0x18d4400811f1016 0x1ff401288050cd2))) (q (q (w 0x7c40187a70fee 0x200c0128549008f 0x1543b34065803e 0x89411183ff011a) (w 0xf7c2bf8a7308ea 0x15608481070076 0x28a20cfc62f007d 0x1543fd81eb92f6)) (q (w 0x200c181866700ca 0x202a02ac047003e 0x11c0cf805513c2 0x7c40187f5004a) (w 0x267c51d80f2808f 0x7c3fa8303004a 0x2014334863c80ab 0x1e442b887f50606))))) (q (q (q (q (w 0x201c1148b0b00aa 0x1fea032c01f008e 0x1543b1896f0e4a 0x11c40382291616) (w 0x200c01280650a1a 0x278406341f7803e 0x1940fb88010c62 0x7c3fa8803008e)) (q (w 0x24d2023c229004a 0x1dba032c34d0c5e 0x25ec5e340c79736 0xa36334857703ef) (w 0xb46313845907d5 0x168c5ab8443077a 0x265c32281cf10ca 0x1b642fa857d05be))) (q (q (w 0x1e3c493899f1302 0x2f1c14687910f0e 0x23c41ed85170af6 0x2f945be8a9d0932) (w 0x19a4063862f1252 0x1b4c31a8921020a 0x150c0238303004a 0x31c31a88b8818f)) (q (w 0x19603288ba818f 0x159c2bb8b571265 0x120c31e81cf077a 0x267c51189a905be) (w 0x2c443d1879d10ce 0x18bc49a84d306be 0x22ec496866900ca 0x18bc10940658606)))) (q (q (q (w 0x15dc316433d804a 0xade33682b68693 0xd2618186670691 0x174409280a30c4d) (w 0x21840bf808d0886 0x2c444408225017a 0x17d4269855f15d2 0x159c2bd8abd11fa)) (q (w 0x287a092c303004a 0x110c0b288ab0faa 0x245c4a888310c0e 0x16d443888e70fc6) (w 0x265c1af81cf03a6 0x1c344cf898105be 0x34c06880c502aa 0x29c43c287910f0e))) (q (q (w 0x140c28b81250c7a 0x19a41468be50932 0x18bc08285430606 0xb42092c02516fa) (w 0x12042d185170886 0x191c322849910d2 0x267c4c086d9132e 0x1e1c3c78b3107b6)) (q (w 0x17d42be89ad0f22 0x197449e863d14e2 0x23d449f83490af6 0xcf43178b7d024a) (w 0x11c1818025020a 0x40a092c0c700ca 0xcf431788c50cb6 0x22f45be88b30af6)))))) (q (q (q (q (q (w 0xc0c0638065024a 0x28ec24d40c7808e 0x78c31e8791133e 0x24b449786690ae2) (w 0x4960638303004a 0x2482168c98d0049 0x13b45e3433d8c62 0xc0c31883499246)) (q (w 0xcf45be82850cd2 0x494063804705a2 0x844575892685a3 0xf7c52589231252) (w 0x229219ec303004a 0x241c2de80af0862 0x242c3eb88db01aa 0x74c26484cd09ae))) (q (q (w 0x191c0f18a9303c2 0x260416f89970c8a 0x1e443c38155133e 0x2f1c5388a670f0a) (w 0xc0c00f80e317ca 0x52414682850cd2 0x19a4181834881c7 0x2b6c5334349850a)) (q (w 0x12641808503031a 0x19a419e834901c6 0x38e08283030452 0x24fc49c865d1571) (w 0xc0c11480e3107e 0x25943c38a7881c7 0x84c071430185be 0x31c023802505a2)))) (q (q (q (w 0x25bc5e040e3824a 0x1e1c4ef8bf903c6 0x945be82850c7a 0x32c33483350606) (w 0x2572168c025066a 0x1e444cf82df15d6 0xb5c1ef8bf70c7a 0xcf61818229004a)) (q (w 0x181c1e4c16517f1 0x74c48587d711b6 0x1c344cf82df03c6 0x3143c2879102aa) (w 0xa14538863d01a6 0x94334828d067a 0xa2c49e428d8606 0x23d414e8aeb1426))) (q (q (w 0x24e40f18a2b0782 0x94168828d107e 0x31c02383030452 0xd7a071c0e3024a) (w 0xa3631e812592d6 0xa7647a829d15d5 0x14940bf860d0ee1 0x1d5c2a784810a4e)) (q (w 0x2f437289df05b6 0x2acc3c887870f1e 0x2bac46186650c7a 0x941ef84190a06) (w 0x11c45d81050606 0x31c45f81e30ae2 0x1712168c0e3117a 0x230c32685f50842))))) (q (w 0x256c32b86650992 0x1d843c386a31452 0x22cc1e0896f05b6 0xccc31888b905a2) (w 0x22f445d8303004a 0x38c45f81e30ae2 0x2d1818e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544757697216916351233681227817),(1,544757697216952384430357348393),(2,1338767792904755849467804898082820),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(12,89464347826477860678582277),(14,7971749570991415178135974764158982),(15,434201),(18,17047543861),(20,29233534382863373090633618309133314925660083453958),(24,1261038684137005063),(26,37782510914149167843967001),(27,2670663),(31,9298023787845046935576),(35,8523368645136642121769),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(42,130874743233820356870742052),(48,5111731784858582974117802550951989),(49,900812294115631236),(50,69219268278158421209292841),(56,4787228084364564846807963481251997),(57,1153061708514549982),(58,815240603533221972),(63,14942214005766452543494),(70,95668115996806),(72,12101532526851584983057),(73,37783101282014371540017193),(74,14020102025496744124445),(84,9445818464107210014865),(86,1148557009174143198),(89,479174071629701361171314466984464421691408),(91,127004935659670),(92,117658147291287),(95,106113677860998),(99,69823915700455670486048809),(101,140202765713466),(106,1703885825068828578298268649308164),(109,29233534382860881031547771623056040055569708818438),(113,69823731196972933709209641),(121,140197933563928),(122,35893456212645044486814573693890527364),(125,316950433158379923533862502448),(127,999917878961709203),(129,38690238382114254243725368),(133,8560118007651766509701),(135,544757697216952384430357348476),(137,84628312547162811229478932),(143,571974241500392099467854520361),(146,13909408034862441963580),(154,138550612820068),(155,7416374830838089588870),(156,1135012671696379957),(157,999920078253449373),(166,864793393506000949),(167,28683051324940164433772900356454221709132165070852),(170,3383611),(175,66497819940297229112336524),(178,533615926820856459118620936668502991118342),(179,8560230603689764896913),(183,797232802361991302),(185,1144020416613294133),(195,84626873593023827017891857),(203,89464606297072073175277604),(205,869290396399935622),(207,8449473560454407561240),(211,77378373745322217379700889),(213,4888526236156368524870305942093964),(223,128658297274572),(225,1896074823731028036),(226,1860009738398629923),(227,17114267792),(228,584378427639960483573290868876),(232,77380144655277889508606086),(234,1393944954803470532306562123364968728857985028),(238,99516272115740),(245,316946804904978865374842232873),(246,12987084341976315977751),(249,257522056684579654858208354345),(251,38689795660238891350663209),(255,1035946675981058201),(258,127558852591779),(261,14794640053176776130566),(264,316950433158339367494494887977),(265,1148556456329977909),(268,161631296610338),(275,126455112851618),(279,9408852905169263755376),(280,8634058123378244501636),(286,65804493423953156501789388334552334396),(290,8560118005452542083217),(296,66497856833787026402869393),(297,564532698138107373520033136656),(299,14020102025498623565884),(306,77380661380311127124738249),(307,633902376256387107658975674502),(308,71333744593204226374738054),(309,116556554731572),(310,1026937274548166740),(314,77077913344507013819007129),(318,141303418986592),(321,12483108922),(322,125357748199465),(324,31435465893739874790965256),(325,38689795484595756634284068),(326,316950432826279970764933791800),(328,37782510914153565823344681),(331,38690238400128652753272852),(334,9408924972110693793864),(337,1040450275608436883),(340,792320314347832161333569462289),(342,38690238422648850718826569),(346,8265010643660253265948),(347,9408979020804251230342),(348,1058441031329284259),(349,1085473624947933318),(353,4722929482856550400060),(356,106114751733894),(357,8892235962171398496401),(360,626467483609599392032397631529),(361,4868352767089857845237123508388004),(362,15436292247),(364,207264116547604),(366,1026919682362122292),(368,140199075192976),(371,6789181034780523896965),(377,9408924972108949561510),(382,42373828132160821862637626840683348024),(384,37782769222606646258606116),(404,1040455223880638665),(407,72846303856298712361926790),(415,10957820890079981543460),(417,1414162721607491610),(420,4624914336659107885316395764195369),(431,14020088499304699273276),(436,1071983719269867686),(437,128657491935436),(439,8523359633540079878290),(442,11879587974),(444,633902378027486218912896761990),(446,6420192104062886551686),(447,68009493651589786521206920),(453,633902378027315074980767858822),(455,209460992106522),(461,574474001664461016664517189785),(470,8154384221869138354346),(474,2150185509078721673959301611405318),(475,15436677319),(476,887298196832829572),(477,109412279795844),(479,70730204146695338711875608),(481,13134550210372683866117),(484,35810358661275913015463610928581262722299026808838),(489,4624914337871834094543814398115973),(490,1026932878649892996),(491,1026937276696404100),(492,1026937276964839561),(494,192420910940190),(496,14362935495),(497,15436792007),(498,89070240825423),(500,8032775076166156799532088194252860),(508,9408974517204221091964),(514,13134568224771998818345),(517,13134644787616005070889),(518,77380661357787080533024880),(519,13466600604851732316226),(520,4722834907814131335188),(521,923326993851793540),(524,8523395679932774949014),(525,986377388634980484),(526,1058434982672908420),(528,1153061708313092311),(530,12987084341976450572320),(532,186922681606164),(533,89464347826477860678557704),(534,102815948365981),(539,9445818464106941358256),(541,9298167940976811344069),(545,1085464828586475654),(547,77380144655275690485457056),(552,1008921229187940496),(553,14020088499303357055005),(554,114852675792884723245228092),(559,105565196329001),(561,12396644407632368042000),(562,12396716465226405969936),(563,12396716473473078755344),(564,1053965472738410592),(567,77380144857966264374894761),(573,4722929479556069236765),(574,201218077835310),(578,1715926989540073545),(581,1531345376119529545),(582,309076906188503536853680909782413807514952707080437766),(589,17114513466),(590,999917878962077849),(602,38690238368603455361720380),(605,1531276106215890964),(606,38690238328050166048137252),(607,1148535557086224437),(608,131956697014313),(627,13134536690777708732457),(635,115154907247761989843681325),(638,1135030266232471708),(639,34155991763765507781926937),(640,89465565527763905669283876),(643,109962370818149),(647,139650326143129),(665,99135643833548586854195208),(666,837765198806908986),(674,1693423833534963753),(675,1148535565609050165),(682,7121289988699246108820),(683,12953288732),(700,71333560125763489614766213),(715,38690238382116451589136425),(716,4237311747681449916591401668566320081977720838),(719,1581200),(720,13909421561055292334140),(723,631419243434591398781965107264),(725,13134563722822712401961),(728,65305546110558776927524043133746167844),(734,2271899778577775274351287710793772),(736,15436783740),(738,9335119974268373172288),(748,128453091209503357958488112),(752,1135039063399366828),(756,62126769381408),(758,7084364944564082810944),(759,98967321255961),(760,125357748265065),(766,105563384709184),(768,1080995317913796782),(769,1144046262788374702),(770,1012664271464551554390421651462),(771,14499438098204019703812),(780,6936768500367971164203),(786,176480207044664),(797,6936696433977169444957),(800,2596457946921626782605488106635296),(808,1148550411634155686),(824,1135035763589218428),(833,101166211080339),(834,1531279404348022804),(837,140203907670185),(838,14352044320389790793794),(839,1387144423317872676),(840,14647012050793696116740),(842,32040039506528530462162974),(843,9445818464105129156753),(844,1157565307067269232),(845,38690238382116451924680745),(847,1391681011582730300),(848,3481897),(849,3514709),(850,3547417),(853,3252489),(854,3350793),(855,99516943638678),(856,5192928275965058066074050271379590),(857,14351918195407746891782),(858,14462598659850004201478),(859,1914052933927075875),(860,107598567378292546927624241),(862,11274813480),(866,23575750718060684598444038),(868,1085464828318040198),(871,9408924972110023303292),(872,563012080190726176),(874,1535760462040702996),(875,3481969),(876,3514697),(877,837768495126552637),(878,56221028014758256244662325),(879,3350823),(882,3547433),(883,96718788372538105631539231),(887,963869837402333336),(889,68917036422390967108599864),(890,774708206148550700),(893,3984965149814021595204),(894,8634089657920746111004),(895,8892235968219517862033),(896,193140408490553001469529890820),(897,756693807639068712),(902,3547457),(904,9445602263832808628358),(907,8264956585624875040796),(909,3252551),(910,71333560125763489279221905),(912,14499618272979467206722),(913,3318097),(915,139648849559684),(916,14610298737421724516418),(917,96718788228419618752274473),(918,1026909785281298532),(919,96718788372538104826109977),(923,1053962173263609884),(924,130857454854307),(925,4722695268184109531156),(926,34155991763765506775162905),(928,4169401060404647886880),(930,126454710026372),(932,316944085264566042436741308435),(933,117658617004164),(934,911162558709727164258098479149),(936,954852191243370580),(939,3514721),(940,810737003167514676),(941,1697914240901873700),(942,14020102025498623180845),(943,3121509),(946,864780198695960640),(947,729666712316706840),(949,7822284280641524047925),(951,9298113881829370470453),(953,222108798763054),(957,1134996176338190460),(958,1008895386771816544),(961,31435797858563760620740644),(964,563012082606768184),(965,1693423836219244585),(969,1053962173800874068),(970,70424651611254192068542484),(972,105557411561496),(975,70125113957525223174865041),(976,6789163018732611969033),(978,139649185104004),(981,1661887643107762244),(982,72845197015620544632070284),(985,31060032041904160412696564435997506873484902563856),(986,1603343596529229865),(990,8412553066102185599013),(993,38689205319407381456224324),(995,109962438172777),(996,1026942225304035460),(1004,106390195001530327535001632),(1008,237503102386232),(1020,4612172460518827106333),(1033,96718788498638894929412141),(1037,1603389776487841893),(1038,17114644538),(1040,38690238400128653357449296),(1055,1026943871617933408),(1071,1148547113166889158),(1102,1053962173263855674),(1112,33253131950722045235819658856919021496438337339427),(1128,4462669911486872444990746554245260),(1132,1053962173263904832),(1134,1053962173263806516),(1136,8855446054062535483441),(1138,209465555877944),(1142,9445872508950931800237),(1153,106113677893766),(1155,66497819940297229447889030),(1158,140201960308794),(1162,14020102025497549692988),(1166,139653681987788),(1196,131956832239721),(1197,1531279404817883209),(1199,8892371076208808763528),(1200,32644834507269867032854596),(1201,1013405584475791494),(1202,3416373),(1204,3088741),(1206,3449141),(1207,13134536690777708634148),(1208,2150158270771006118228631549427716),(1209,3416405),(1210,3481957),(1211,8117540287062857556101),(1212,1391671665465532452),(1213,113945981374104165409005609),(1214,633898146602641110428921700497),(1215,77380144799411771899379857),(1216,3416445),(1217,3121473),(1218,1445725857519468604),(1219,118780098020886115820675078),(1221,106390084249006641368277017),(1223,77379554490088964238868637),(1224,9445746397716004733009),(1226,123314344747336099095494722),(1227,11363464596172608741417),(1228,1026938374327705637),(1229,14020102025496744132637),(1231,3547445),(1232,1531277205324406809),(1235,1071983720276500646),(1236,3449209),(1237,1148550412104376535),(1238,1148550411634647238),(1239,8781690628809652248634),(1240,58336906516562834594365585),(1241,1085496718383702182),(1242,11843386209406458495008),(1243,72846340790325854235574436),(1245,2150158270771006118235229424582662),(1246,77380144857964063808299177),(1247,12147720276),(1248,833265447134036008),(1250,1085496718316462281),(1251,837758600931737658),(1252,3449189),(1254,954858789118541908),(1256,64382716314343088936083592),(1259,7121258459103539544200),(1261,1085496718316232877),(1262,963871486468358293),(1263,3416421),(1264,1148550411634614487),(1265,869292046204256390),(1268,101165875511440),(1269,544759510679549847462586015884),(1270,13872789270139240923192),(1271,982954919004746136508650536964),(1272,623994323614019179416045093024),(1273,250093207523047756379608817689),(1274,123707541626938),(1275,101166412488854),(1276,37782916828106975731023932),(1279,8560329674634894188680),(1280,1697916440126726180),(1281,72846340749793457857699976),(1283,1144052856702607413),(1284,6936818033366131671174),(1285,1135001668459929653),(1287,140200685731974),(1288,837764093053476917),(1293,140200283078790),(1294,9297996750854388424749),(1295,12550537350),(1296,31435797881084508140503048),(1297,3449173),(1298,1535797850066878524),(1299,725165861937872960),(1300,1693423833534890025),(1301,31435797858561011640344612),(1302,8855247895676850700337),(1305,1085498367583789219),(1306,1697927436652216380),(1308,2271892346101135253292025345753104),(1309,11363487115820214427684),(1310,1040450275608436889),(1311,1148541614534877337),(1312,140198202048540),(1313,206718655463452),(1314,563003283292266521),(1316,105564458917952),(1317,118211795796121),(1318,1071984270166909129),(1319,1148550411634532553),(1321,11806641357087226429496),(1324,77380587593335932066791632),(1325,14020102025498220863548),(1326,1144016570403495997),(1327,17113940102),(1328,105563384447016),(1329,8781690628810659405990),(1333,309517654397435780977037541401),(1334,1148543813423792240),(1335,69823915520289693616095396),(1336,4722834890219999109140),(1337,1040457422434017446),(1338,118209849376921),(1339,105565263790144),(1340,1693422186348159032),(1341,140201960308800),(1342,77380661380310575825158317),(1344,38689463402654638174027796),(1346,71334187369106840803901597),(1347,139652406780057),(1350,32644834507258870775586852),(1351,66498041368780108373065868),(1352,84627500849882925092773908),(1354,96718788444595699669442601),(1356,869289846375555206),(1357,107598567396306945705582628),(1360,1035953270700711973),(1361,3837377677627759034388),(1362,9335119953372283437108),(1363,118209849376915),(1366,11400664334042961215536),(1367,8523427179288354660498),(1370,628930365964487648478820671589),(1371,14020102025498623516732),(1372,38689463605332016649117737),(1373,316950433158370914133973893168),(1374,131954817966121),(1375,209463139803156),(1376,4612172457770383540244),(1378,11363757331797856657428),(1379,1531292599292960788),(1381,10330559516384881221640),(1382,7121271974300132548756),(1383,14020102025498287677499),(1384,14020102025497213886517),(1385,1531277205727518740),(1387,864785694038827049),(1389,38690238350587405906739229),(1390,17047134308),(1393,7121289988698977632404),(1394,140200617967674),(1395,954846687443263509),(1396,3394583748519991353364),(1397,1148550411634417862),(1398,1414162721406181399),(1399,3088753),(1400,58492847021109628928128247370734632976),(1401,1585337444088905807),(1402,96718677692073663374229536),(1405,4722929483406306148372),(1407,9445818464106203160752),(1408,139654083911805),(1409,9298154428528259072029),(1410,12953460909),(1412,127005942423702),(1413,8412471985915394564120),(1415,140202765713472),(1416,4612122918172334858281),(1417,231453372358724),(1418,209463139803204),(1419,15033966688),(1421,111229994015636605253779536),(1422,8449577152597792981016),(1423,1603343596999450660),(1425,140202833797273),(1426,1053962173263708200),(1427,6936804533563640938629),(1428,122060219670551),(1429,140197933613080),(1432,130857454854279),(1433,37782916774041237798166564),(1435,8560284664479895593158),(1436,1387141674136084521),(1437,6789122479188067115144),(1438,77380661380308376802107568),(1439,123157449834592),(1440,56825896815999337094086801),(1441,8264992624863697272860),(1442,96718788228417968478035985),(1444,15385052987366054371333),(1446,77077913394053208803385520),(1447,539807145985594446414204797064),(1450,96718788228420168508104745),(1451,8892375604548789969060),(1452,14020102025497549643836),(1453,7969822190145161576581),(1454,96718788228420168507973657),(1455,127005942374550),(1456,1585337444088799264),(1457,6789217065776431997076),(1458,1414189110826131482),(1459,96718788228420167501291537),(1461,7822284272946888998961),(1462,227053178150954),(1463,14020102025497549430813),(1464,58492847021109628928119240171479891984),(1465,106390194929469984516341791),(1466,732891938021731961982089986073),(1467,963875884917202993),(1468,435610613691051215563112932005624942895125),(1469,96718788372538105564430365),(1470,127008023060633),(1471,6863004036023486423098),(1472,13134568226422339739683),(1474,139100301328436),(1475,16979361844),(1476,228707009364024),(1478,1144013822497169554),(1479,77380144799411771899748512),(1480,96718788444595699669467177),(1481,4722875425365692973097),(1482,6862945435895573422120),(1483,732891937394493123879929782280),(1486,1507463),(1487,6863004015679568191546),(1488,8117414157133615890459),(1489,1878071421747036220),(1490,448166334445281627679515459600),(1491,9298023803244316696600),(1492,12349391007),(1494,122060220711059),(1495,1040457421292904614),(1496,1040449724912836774),(1497,127008023060649),(1498,127008962560169),(1499,9445872505652396794013),(1501,628940037776913479627451900052),(1502,1607853793696514108),(1503,1058449279075852442),(1504,5172579010040103763021142516211753),(1505,9297974259800998035580),(1506,119988322805682997972582406),(1507,1693423835615338537),(1508,114852675792878126511005756),(1509,16175194347),(1510,9445818464107209556073),(1511,1878071421747167324),(1512,309516445619311729872514547757),(1514,56826007564026570526187660),(1515,15532667476201741557796),(1516,1697916440126726212),(1517,1531274456545304595),(1518,1531274456545533977),(1524,17047396452),(1526,140204644991034),(1532,140203034181690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369359 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e41e085a70c79 0x28ac4b287870c62 0xc0c01282d105be 0x78c2b888bd1176) (w 0xb4606380e3117e 0xb4446282130601 0x22f445f857103c6 0xc0c01280c701c6)) (q (w 0xcd451f849a818f 0x199c14540e3804a 0x28ac1e088f3045e 0x18bc497857103c6) (w 0xc0c0128631123e 0x11c06380e30c7e 0x31c0238025147e 0x24bc2b88ab881c7))) (q (q (w 0xd341818635045f 0x15dc119428b8cba 0x1ac433989330556 0x2cc42af8215044a) (w 0x17d454a893285a3 0xb7c4b68707004a 0x15fc16842db8606 0xb4451488f285a3)) (q (w 0x1e1c32384c905b6 0x25b44b286a10f3a 0xd3401282df0dee 0xdfa168c3030cba) (w 0xfd41dd80fd01ae 0x172439c855907a2 0xb6e2bf85fb10be 0xdac22c850b0a71)))) (q (q (q (w 0xc062d185db1576 0x88c263813f0e95 0x142c29c83f30ac2 0x15641e683d106d6) (w 0x24cc15585770602 0x15fc0d4865d04ea 0x13cc1b5427585b6 0x9d616d827509ca)) (q (w 0x3144c0869107d1 0x15ec31e8a710f0e 0x219c13a88f314da 0x73c0ed81e103a6) (w 0x24143e7802505a2 0x209c0d4834d11a6 0x1974145891f08f6 0x103447941db8606))) (q (q (w 0x25e41e086730b46 0x84416f8a2b1266 0x76c497857103c6 0xd3432e828b123e) (w 0x76e1818025126a 0x9d632e866712a1 0x31c0128a3f03b5 0x22ea071c04701c6)) (q (w 0x11c06380e3147e 0x18bc1174047804a 0x19a418180250a8e 0x29e2063c8bb125a) (w 0x23cc536857b12f6 0x94032891f0962 0x7c40180470606 0x24d41a6892d0cd2))))) (q (q (q (q (w 0xd3411788bb018e 0x24b433480c7126a 0x7ca032c8bb0606 0x7aa063c57b0606) (w 0x31c4978a6d0cce 0x12cc48f88f3097e 0x22ec4018065095e 0x11c1818025003e)) (q (w 0x9400f80f280cb 0x25bc45240e3866a 0x941c88bc10ed6 0x1e1c4ef84a5066a) (w 0x12ac31782850c7a 0xc0c032804701c6 0x38c0f18bf881c7 0x38e3178335004a))) (q (q (w 0x9407186690195 0x32e0128213066a 0x2c2c2b880550fc1 0xc0c114801f100e) (w 0x248c00e83c880ab 0x78c48587d711b6 0x554386899f05be 0xa1431e87850f22)) (q (w 0xc0c02a84a50956 0x940658065008e 0x31c47a40e38c5e 0x24e425284ab1242) (w 0x38a079c01f100a 0x11c31780f30cd2 0x202a071c0cb00ca 0x12dc08f83df15d6)))) (q (q (q (w 0x7c40286351002 0x47e0328047004a 0x227a0edc57b03ed 0x165459889070656) (w 0x249c2de85f50afa 0x133426b80af03b6 0x219441280d50992 0x191432381e103a6)) (q (w 0x260416f899708a6 0x1e1c05e8155133e 0x2f1c53887850f22 0x233c3e588f10af6) (w 0x7c49089291202 0x76e2a18303004a 0x1c344cf808f0051 0x1e8c4d78a5f02aa))) (q (q (w 0x17d41af83910f2e 0x1f1446488ef11fa 0x942bd8abd0f8e 0x2fb2014c0650452) (w 0x1f8c48b860702ca 0xb7c1af81d311ce 0x1e1c0aa899f1302 0x34c06287850f22)) (q (w 0xa4538863d0c4a 0x12ac0ed8303004a 0x38c08f8065094a 0x119a014c0470196) (w 0x8f401b83eb0122 0x1ccc21784cf0902 0x19143238bc50e32 0x260436c82df003a)))))) (q (q (q (q (q (w 0x1e1c3c780c5133e 0x15ec5148a710f22 0x235c3e9893f11ea 0x12ac0ed80291212) (w 0x11c181811f094a 0x7607180cb00ca 0xa632e8669127d 0x184142828d0691)) (q (w 0x3cc02a84a50956 0x32c0718029003a 0x19402383030452 0x18bc27388be803b) (w 0xc0c514878713be 0x12ac45984a51172 0x194023801f0fea 0x1a8c2454055803a))) (q (q (w 0x25bc19987610c9a 0x26b445f81e3018e 0x108432a85c50926 0x195c33288c30bea) (w 0x22e445e802500aa 0x1fd425588b3094a 0x740328047003e 0x23141488ae480ab)) (q (w 0x12ac45c88b300aa 0x743fa88bd094a 0x1940238025003e 0x28a419a897a803b) (w 0x202c1c886670fe6 0x1fd43fd830313c2 0x19400e84a9094e 0xe1c012801f008e)))) (q (q (q (w 0x541df401d804a 0x28d431e40478016 0x201432d880c80ab 0x24b432d893480c3) (w 0xf0c057814e80cb 0xc9c1d183a505be 0x554386899f13be 0x29c43c287910f0e)) (q (w 0x53c16f40c78c7a 0x1c344cf83a3074a 0x1e4406980c502aa 0xbfc31e8a710f0a) (w 0x17d453140cb866a 0x15bc2b487fb1016 0x200431788070196 0x941c887f30c62))) (q (q (w 0x200c3d387f70ffa 0x743f68221100a 0x9400f8b2b003e 0xa54556868e81c7) (w 0x161c4ff8247039e 0x88418c82ff00be 0x31c47940f3866a 0x18bc497856901e6)) (q (w 0x24cc1c888a1066a 0x24b442482ff0d9e 0x22ec3e7890511a6 0x38c31f801d004a) (w 0x47e3188846818f 0x15d43e382b710a1 0x2df442388410196 0x20f442180250c6a))))) (q (q (q (q (w 0x47a0b2c01d0f5e 0x20f442185690196 0x20e40b2884d0f5e 0x47e00e80250722) (w 0x159c2b78a4d1081 0x17d431888470196 0x594426811f10a2 0x20f43d7884b1072)) (q (w 0x38c00e883b1086 0x2dc0128391018e 0xe1c07180c7020a 0x19a43fa40c7804a) (w 0x24b2071c805070e 0x212a08fc8bb0cd2 0x41405b883b0cd2 0x47e1c3801d023e))) (q (q (w 0x9400f80c701c6 0x2ebc17e892e818f 0xe4445080f307c2 0x9445d82ff069a) (w 0x19449a801f1006 0x744248221018e 0xe92032c025070e 0x34c06283a3029e)) (q (w 0x2ba425e81550e1a 0xd7c26987970f46 0x352071c34d05fe 0xb7c1e180af0382) (w 0x277c193832516f6 0x1e1c0aa870d133e 0x18f453887850f22 0x2df442688410ade)))) (q (q (q (w 0x20e407188470c6a 0x9417f834d0722 0x20f4421801f0fda 0x20ea057c01d0f5e) (w 0x214c42580af070e 0x194063801d004a 0x26041af8800815f 0x15d431e87870c6a)) (q (w 0x269c3fd85f51016 0x2034402802514e6 0x35617f80c7003e 0x201c3c486511015) (w 0x1fd401f82ff01aa 0x31c012801f101a 0x356057822100ca 0x354082831905ed))) (q (q (w 0xe1c057822100ca 0x47c0304065804a 0x31c012801f00ca 0x196254849880c3) (w 0x7c3f68b231091 0x2be030801d004a 0x13d419383731741 0x209c0aa88670352)) (q (w 0x2f4068878503ce 0xf04538863d1456 0x12fc17f8631123e 0x2ebc49788f30aea) (w 0xe444fa80f307c2 0x7c4018061004a 0x2bc11088bb0cce 0x31c3c48934818f))))))) (q (q (q (q (q (q (w 0x3cc1f08baf125e 0x884333839113ea 0xbfc00f8803015e 0x9403088bb097e) (w 0x8842fa8368818f 0x24cc1c380c681ab 0x31e057802501aa 0x24411e86ab0095)) (q (w 0x191c24084cf07da 0x1e1c3c789810db2 0x2004538863d01a6 0xf6c317880d0c6a) (w 0x1ff400e819f175e 0x1fec2ba82ff0fee 0x2bc11080c71762 0x7600f87f50cce))) (q (q (w 0xdcc097817f0c75 0xc9c1d284830fd6 0x25cc05e8ae70fde 0x29c40f381550e1a) (w 0x1e0c3c287910f0e 0xf043f9863d066a 0x1fec31888010722 0x88406380251762)) (q (w 0x12e17f801f015e 0x12c406803f0f11 0x15d4333801d100e 0x8840638bb10ff6) (w 0x7c3fa82ff015e 0xe1c4f0801f1016 0x760128061018e 0x143400e810500c9)))) (q (q (q (w 0x760308025018e 0x1c344cf80db1039 0x18f43c2879102aa 0x243c46f87db129e) (w 0x213c2bb866905fe 0x8442e04025803a 0x9449286351286 0x74427866905fe)) (q (w 0xef42b38b56804b 0xb7c241863d039e 0x21b44cf8a231352 0xd7c58887a30f3a) (w 0x18bc4a6821309a6 0x213c33482ff129e 0x18d449280251296 0x2072012c01d1182))) (q (q (w 0x18f43c8899f1476 0x944a18aa10ae2 0xbfc4a782d7109e 0x9600e88c10cd2) (w 0x4a407389f70e89 0x292c1db805f13a2 0xfe18c8105094a 0x414094805f03fd)) (q (w 0x38c4a6404b8632 0x243c46f87db0c5e 0x253c1c888a70cd2 0x9401f89251182) (w 0x74498801f1012 0x17c07a81c680c3 0x20b447c80d701be 0x2ba453884d50ade))))) (q (q (q (q (w 0xbfc16b804b017a 0xe4445383350cd2 0x23044a781050632 0x2024012803f124a) (w 0x1844a18931003e 0x15bc065404b803a 0x250c02584ab11f2 0x229c01f892500c2)) (q (w 0x230433480250722 0x243c46f87db129e 0x74498801f1012 0x9600e894f070e) (w 0x202401fcb231261 0x24ec4a7801f0097 0x224400ec01d004a 0x96008836e803f))) (q (q (w 0x186011802d07f5 0x19609081a513d1 0x5c4091802300c5 0x2e5441b40638106) (w 0x1b6c09c888e8123 0x31e4b98482815f 0x1b743ac40cb8782 0x21d419b885681a7)) (q (w 0xd3442940d59422 0xd4442b40db906e 0x20da071ca0b111e 0x1d42073c2ff0612) (w 0x132c39040f380de 0x19207ac527084a 0x37c3ac4065823a 0x6341a98ada823f)))) (q (q (q (w 0x36407287648243 0x53e0a688748273 0x3409e8b410119 0xe601c813682cb) (w 0x1aba09bc44304f5 0x6641be4171844e 0x1640d281228333 0x23e42b78942833f)) (q (w 0x7c4100874a83a7 0x7c4100875083b7 0x7c4100876483c3 0x37c06b877c83d7) (w 0xacc15f808c83e7 0x27a20fbc1ef047e 0x49e0948127013e 0xce40a741ff820a))) (q (q (w 0x160455789fe829f 0x3f409442118442 0x130c21d412981b2 0x1bc0b08157005e) (w 0x89e15088128427 0x1812013c02707a9 0xd3c1d1422f830a 0x103c2df423d8542)) (q (w 0x7e41068744848f 0x6600c804c83f3 0x13609e8bbf0025 0x8361b8837310ad) (w 0x50a145c0e5164d 0xdcc476414382ee 0x91e213824682ef 0xa36438833b10b1)))))) (q (q (q (q (q (w 0xa460c683530749 0x12220a1c1430661 0x31606286d5018a 0xade06c80e50e4d) (w 0xea2168c0e116c5 0x13a16dc1190f42 0x14aa17ec6070d52 0x462180c4d108b6)) (q (w 0x8043b340438086 0x3ac3bd432b83e2 0xd260838498867b 0x1b12021c0cd0085) (w 0xc4442940338066 0xcf619e8830869b 0x1ad21b7c5c708d1 0x7d4381437d831e))) (q (q (w 0x1bd21bfc835040e 0xdfc0fd81f10402 0xefe267864686ff 0xb421e1c3531335) (w 0x20ac43583c983f6 0x47e06b811e879b 0x2321eac2a70e99 0xfa62c686c90f3e)) (q (w 0x1b241f4821f0481 0x260c1e1421f8b1a 0x1394279804c87e7 0x10360348a0887eb) (w 0x56a207c0bd03fd 0xcf2212c13d07ea 0x23f219ec83101ba 0xdcc326442f949a)))) (q (q (q (w 0x1774326443189ea 0xf042a6443b89e2 0xdf60c0837c88af 0xf0422dc56b0a99) (w 0x11d62d1862288d3 0x190a23dc3c3105d 0xf22245c4db0b72 0xabc1d443c9863e)) (q (w 0x12ec3d942af831e 0x42404644938226 0x109c23141098076 0x8da213c6110c2a) (w 0x16411f44638aee 0x12c62bb87ec895f 0x1552013c43f004d 0xe74057443f86c2))) (q (q (w 0x47e070811e815f 0x114a25dc1b11361 0x128c51e445386a6 0x1361ae804c897b) (w 0x15120a7c149029d 0xc4c09444bf8cd2 0xfd61ae83f48253 0xe6a1c5c6750715)) (q (w 0x3c0fb439b8956 0xa46331829083ef 0x10921e6c31f0799 0x8a4001442586ba) (w 0x130e2168bba8007 0x592031c17900c5 0x198c090416586ba 0x5e622482468243))))) (q (q (q (q (w 0x53a07acb6101e9 0x161c1cd414f873a 0xe6e2d78bd6848f 0x222c43e81050831) (w 0x15a45c24419910a 0x5360a68814899b 0x2c221dbc4a7076d 0x2c401944d78622)) (q (w 0x1b7c3ba40b182d2 0x10c62ea843082d3 0x137e0e7897512dd 0x21c21f6c54b07d9) (w 0x1cc423344e79786 0x133c57d44ed8d66 0x146600e88828a2f 0x1d9a290c05f1405))) (q (q (w 0x18aa297c00d000e 0x133c24145458b1a 0xd2e1a5888e8a8f 0x152644583df1109) (w 0x19e440a843110ad 0xc7c2c685208863 0xe7431b8ba68a43 0x15661a88a1c8aab)) (q (w 0xd4c1a5428d851a 0x10c6218888c8697 0x4da2adc67902ed 0x4de003806f040e) (w 0x3740af840d0849 0x7542a6415f801a 0x87a0eac5470aa6 0x13d42ad421f8622)))) (q (q (q (w 0x7ec18882ee881b 0x115626d8454884b 0x145e28b84291375 0x26ec26d85b90c95) (w 0x26ea2adc3bf14b6 0x2cfa2b5c8d30f9e 0x175c09b45958b76 0x9344c38516826f)) (q (w 0x13cc4bf424d849e 0x24142b5451792c6 0x21f42a48bb48ad7 0x15d444588371112) (w 0x169e31e85770ad2 0x16b649a86331109 0x12222dac6331269 0xf743ec87010036))) (q (q (w 0x82c3a78ad30232 0x15b40ef82328b7b 0x15bc217894c8b7f 0x15c409a442f8ace) (w 0x171622c85d88b83 0x2bc22e4c77907a9 0x14aa1eec3dd0852 0x19b40bb442988c2)) (q (w 0x1736319801e88c3 0x166622a83bf0b31 0x16622e8c4f3171d 0x16661d283a30302) (w 0x1ae279806b11a1 0x17665ce83110f61 0x19c2035c41500d5 0x25fa2edc4e514fa)))))))) (q (q (q (q (q (q (q (w 0x162431145e389ca 0x93419245e58b9e 0xe8c5ae829906fa 0x5543868a23074a) (w 0x19743cb87a30f3a 0xa663308b90849b 0x57e09e83f502bd 0x16621bec01d1115)) (q (w 0x1e443c3870d1302 0x21e444685a707eb 0x7432e887f0f6e 0x174403981be8b33) (w 0x169e00e8886837f 0x7444745d1806a 0x258c4c886128bff 0x142c05683970bd6))) (q (q (w 0x8844d9460589ea 0x18bc21082dd11ba 0x22142b3888b0bea 0xe9438389a90c7a) (w 0xe9216ec8870cd2 0xedc24c43f387e6 0xfce32e83f28c1b 0xfca24fc60d093d)) (q (w 0x26d41d243f38312 0xa7c3c482528c1b 0x63c4a5825708aa 0xe941d183bf0302) (w 0x1e443c3870d1302 0x6fa129c9590c7a 0x42441689630bc6 0x17e428689e10076)))) (q (q (q (w 0x127c1f986731356 0xfaa0dfc50d13c2 0x1c6c398803708ce 0x296c0c787290d1a) (w 0x1c344c086d9074a 0x1e443c3878f09b6 0x15bc31e82c3146a 0xa7412bc0350782)) (q (w 0x235c48489391276 0x18240df8029006a 0x17c214ec6370c66 0xfd431e89430652) (w 0x25143eb88db1216 0xefe1fa863c8587 0x238c489825711f5 0xb0c12983290f12))) (q (q (w 0xa7432e86370a1a 0xb0e2b483be84a7 0x235c48487d31272 0x19741298035127a) (w 0x18f2129c637053a 0x25344d485f5085e 0xa40c983a50e0e 0x18dc4a383f9127e)) (q (w 0x1aa14ec63304a6 0xcf42ce85df04b6 0x7ec177827104f6 0x24fc438836d00d2) (w 0x64c14a82a71062 0xe941d1817f0312 0x297c3c880830e1a 0x15a4429834d0c7a))))) (q (q (q (q (w 0xa744a882751726 0x18dc12987e5128e 0x6fc2e842538c66 0x6fe129859904a6) (w 0xa7612989e106f9 0x17d431e85670c45 0x174c238888b1352 0xe9416e870714be)) (q (w 0x223c0c986690cda 0x6fc12987b9110e 0x2c6a14ec01d053a 0x14f4056864d08b2) (w 0x13d4106850d0cde 0x64c1538815110e 0xe941d1817f0312 0x1e443c6870d0dae))) (q (q (w 0x18bc44485690c7a 0x74446888f0cce 0x6fe12981bf053a 0x4d65c38135111d) (w 0x110c433824d0c89 0xe441bc85a31142 0x21423c88f304ca 0x297c12b8399011e)) (q (w 0x24b43e886090ce6 0x1f3c32e8931006a 0xd60df88d3120a 0x24bc01a82c31265) (w 0x22142d686370cba 0x6fc3e7890511a6 0x250c31b888a806b 0x2534319888a811f)))) (q (q (q (w 0xc2c00e8034837f 0x60414d855a806b 0x26041d283a316ce 0x18f43c887870e1a) (w 0x23ac48d87e70ae2 0x23fa106c65d006a 0x24dc12b824d9766 0x23ac48d865d129e)) (q (w 0x252401a820d10aa 0x7c30480350c6e 0x932106c03512aa 0x18f44a789370aea) (w 0x254c5c983f510aa 0x1f9c4aa865d041a 0x173401a88eb1236 0xba01ac30b006a))) (q (q (w 0x127a029c05303fa 0x86c16d41fd8a1a 0xc4417780bd16fe 0x83601a833303f6) (w 0x1bf429a81ad0005 0x26ac03985f90732 0x228433981490a1a 0x20e42f4824d9152)) (q (w 0xa3423f810d041a 0x1e44352870d015e 0xe4419d82830c7a 0x452106c65d006a) (w 0x2ea407b81f70082 0x2f45bf821b13ee 0x94e0fd831105de 0x13245e78b9f0499)))))) (q (q (q (q (q (w 0x434106817f0006 0x94c41c878708fe 0xa0c31e87910d4a 0xccc057828d0cba) (w 0x83601a833b0722 0x1c82126c1ed0065 0x1acc5c085050b52 0x1ccc39883c50d22)) (q (w 0x12405984830e6a 0x2f6c0c985e91316 0x45a059c29b09a6 0x2294059c0b3049a) (w 0x10c5ed829b0c6e 0x228c0c984d30e5e 0x94c41c820d168a 0x1a944b989df0eae))) (q (q (w 0x1e443c3878f0e1a 0x225444d82830c7a 0xccc32e833b0f76 0xd41c880af051a) (w 0xafc2ef81c8841b 0xfe412e806b00d2 0x1bbc0e68ba914be 0xbbc4b1833d0436)) (q (w 0x7ec1888637072e 0xa340a48333021a 0x1f9401a8391015e 0x1ac2ed4253841a) (w 0x6b416384790002 0x254434c8a5f0106 0xdc1f642578fca 0x1ad41438611084e)))) (q (q (q (w 0x251c4c387190e66 0x2de431b842b046e 0x239c48b84110222 0x604155851b0fc6) (w 0x1b9438685e9031e 0x1b5c3c786d90f22 0x13242bb863d0f1a 0x95c2f4817f0002)) (q (w 0x11fc086825310a6 0xd4057828d0666 0x912000c391041a 0x27dc52f80f70f2a) (w 0xbbc05e833d0436 0x6063f281fb0622 0x1acc3a7873107b9 0x2a443c787570416))) (q (q (w 0x25cc56987910d4a 0x3d20c7c63d0f0e 0x1cd4399869116ca 0x44c268852908ca) (w 0x2c40c7874903da 0x1d5c3c281550bd2 0xa6c0218b450f1e 0x1a94548870d0752)) (q (w 0x64c540863d0f22 0x168c0e7871c8163 0x43c2a685530376 0xcc264848102c6) (w 0x712019c47f049a 0x1da43038b811162 0x154a07ac6b30d6a 0x95435b410f8902))))) (q (q (q (q (w 0x153c39a81790d22 0x120c282842308ca 0x3d408785270a56 0x304116822b0092) (w 0x3d4019811681eb 0x2c40608637128e 0x2d1402182950536 0x25cc4ef87570752)) (q (w 0x1e3c3c6870d0d4a 0x18f43c287910f0e 0x60442985e90b82 0x434000893f0326) (w 0x98c0a48333073a 0x245c01a80af051a 0x83445587e311ce 0x142c4c740018722))) (q (q (w 0x11e40358a7d0ce2 0x297c04181ad058e 0x432b802904ea 0x2bc146820d0fca) (w 0x601a83330722 0xce1a9833b102d 0xcc45583391061 0x601a80010722)) (q (w 0x140c03940438c66 0x1ae44388dd0a4e 0xbf2058c0310b79 0x1224171801b03b2) (w 0x2c407c816d0fb2 0x103419a88a88163 0x35413181490862 0x228c19a888681eb)))) (q (q (q (w 0x2f72089c669021f 0x5dc3c384c912e6 0xa0c45489ed0cda 0xe4402180d510ea) (w 0x18f20b1c0350002 0x5f44d48443179a 0x1ac2f980730eaa 0x132427c84e911ba)) (q (w 0x223433685d502ee 0x3540b183350f72 0x41c8804301ea 0xd407a8113006a) (w 0x1ae02183910002 0x183a089c01d10e9 0x1b5c2f589631322 0x142c3c680ad072e))) (q (q (w 0x13343dc88dd0c7a 0x19342d18113066a 0x19bc27a843b176e 0x2b633380d50666) (w 0xa7c31780b11149 0x1d5c1d482af1596 0x1c344cf86a512e6 0x2a043c887870f1e)) (q (w 0xa0c45180cf13da 0x1eec43a88951136 0x2bb2058c5e90cce 0x3e430385b10382) (w 0x6c02787010d52 0x55454081190912 0x25cc3c886a50f0a 0x6e31e878713be))))))) (q (q (q (q (q (q (w 0x182c246816b0659 0x14293852b0382 0x3342a6854f0902 0x237425c801b0182) (w 0x1edc13185a30b96 0x1e140aa887910fe 0x1e3436b878713be 0x1631e878f0eae)) (q (w 0x1c646e85dd00e1 0x1e3c3ab87d90035 0x18f43c3897315a6 0x1694234801a819f) (w 0x17a456980cf0926 0x1e1c4ef89730d4a 0x1e3c3ab8301055e 0x1e4438683a9053e))) (q (q (w 0x1c200dc6670c7a 0x145409d4071872e 0x724034808c819f 0x12089c39701f3) (w 0x33c08985a308d2 0x277c3dc8071082a 0xa5431788890f0e 0x14a2002c8870c7a)) (q (w 0x7b40b684810d72 0x932038c3011376 0x2212038c0710996 0x1f6425b85030692) (w 0x6f402780d307ce 0x1edc34689710d4e 0x13e443887910fe 0x1d0429385050e01)))) (q (q (q (w 0x1c408b804f0996 0x4342c885cb0af2 0x24406a833308fe 0x1e1c4ef86a50bd2) (w 0x1e3c3ab8301055e 0x1c341d4829f052a 0x304333863d0f22 0x21e4443801b019a)) (q (w 0xcd426687b710fe 0x237200dc0b1006a 0x6c00284f909d2 0xabc14f862f1112) (w 0x18f43c8870d0752 0x2b40588335099a 0xccc03586670bd2 0xd402180d50002))) (q (q (w 0x171429e40058722 0x22744f6850b0f1a 0xe7c1d0817f0506 0x18f457786048037) (w 0xcd426687b911ba 0x2edc32685a30036 0x19bc27a843b01ea 0xe7c1d080d50666)) (q (w 0x10c0028193021e 0x61c88001006a 0x4021814f0299 0xc2c01a839d0722) (w 0x28440d802e8003 0x97c13c82710b46 0x13cc3c3891d13be 0x55c261863d0282))))) (q (q (q (q (w 0x287c42a81ad0ae2 0x18dc17789490622 0x1c9c103806f01d6 0x1621687e902be) (w 0x6e07580dd0e4d 0x2d145ed829b0165 0x277c5a487570e5e 0x1e3c38686a512e6)) (q (w 0x15c431e87910f0e 0x18dc4a4842510aa 0x25040c984d30036 0xd44439842d000a) (w 0x1f9c01a83330cba 0x1600088eb1236 0x14021c63312a9 0xd4c02140058002))) (q (q (w 0x401a80051066 0x22b419d8042800b 0x160008035000a 0x7a01ac1e913dd) (w 0x61858001000a 0x1649485bb1245 0x248a027c22105e5 0x13943c9406b8b5e)) (q (w 0x2460c98af480e3 0x6b428b807112fd 0x2eb426b83b680e3 0x7f2056c1070692) (w 0x844f0823f05ea 0x2b40f082ef01e2 0xb341c8807106ee 0xe5c2868a5f00e6)))) (q (q (q (w 0xe74086891f0622 0x25f400240718002 0x1c3404840ad8b46 0x13dc32240918f46) (w 0x249c5b585b70163 0xd4432e839d00e2 0x1c6000892910ca 0x19142db80ad124d)) (q (w 0x297c03889210122 0xd4432e83110bb2 0x1464000892910ca 0x197405840718002) (w 0x16dc1ce8b6b06a2 0x19cc0008865124e 0x191431b8004815b 0x24a41a8865d0122))) (q (q (w 0x248400e88830002 0x21944948071015a 0x16dc53540058002 0x162c1244071854e) (w 0x1d7c2a840918406 0xc2c18487ec815b 0x20ec18687f48163 0xd1444940b38162)) (q (w 0x30614688c510b6 0x942069c65d044d 0x16ec32240d586da 0x22fc462885b01eb) (w 0x1c144c08452820f 0x44e10d81f6821f 0x16fa08bc5730815 0x107c2f34119854a)))))) (q (q (q (q (q (w 0x27243da413b882a 0x53e00e8876829b 0x26820afc01d0fe1 0x190a0b1c4dd144a) (w 0x824168416b8b52 0x58e1a3816282db 0x22120bbc01d0f71 0xf2c1184179803a)) (q (w 0x16ec5de4181879e 0x18e443b4117822e 0xf040ea418f803a 0x25c11c41bb8916) (w 0x25e0c880450a56 0x2b4c39a811116e1 0x8e410b89710d22 0x64604b8bdb0466))) (q (q (w 0x14ac0888ad30d29 0x1d5c3c389730a4a 0x1adc34841bd8f1e 0x8d40de84650e6a) (w 0x1e40c8827f0502 0x1e1c4b98bdb0f1a 0x1b943c78757012e 0x196c269863d0f22)) (q (w 0x1c8c0c18b7080f3 0x64637586ed0d66 0x1d5c29581830379 0x4445b941838f1e) (w 0x28e43988ad30d66 0xac411c818308ca 0x152c04b80790322 0x277c3ab8bdb03aa)))) (q (q (q (w 0x1e1c3c786e512e6 0x196c2b8863d0f22 0x1fd40598a7709a6 0x8a43df88b5115e) (w 0x98c0c788b9118a 0x297a03cc01d10ee 0x1e404bc2cb0f82 0x1e646188b3118e)) (q (w 0xf1c3fa80cd1545 0x63c45c81e5012e 0x16e403c40978ae2 0x230c53b85a9012e) (w 0x231c00e8877118a 0x21dc46285ed1166 0x18dc43b4079803a 0x137c1684097803a))) (q (q (w 0x29e44ad82f90e7e 0x15ec26980cb0f0e 0x2d245ed81ba819b 0x1e1c4b989df1302) (w 0x3343fa80b30c7a 0x1e42bd8097117e 0x8a43df88b5115e 0x134c32d801d10ee)) (q (w 0x1e6462818f1172 0x1e442d85bb14ed 0x1e600e8877118a 0xf7c45f89ad1185) (w 0x18f445985710aee 0x230445d89a91452 0x231c32d86430f3a 0x8a4059809789a6))))) (q (q (q (q (w 0x1e4462818f1172 0x7fc25588b28223 0xbe44e488bb080a 0x196c32180970f3a) (w 0x23140c788b909a6 0x21dc08880e100f2 0x7443b8a77003a 0x25e4c0864880f3)) (q (w 0x253a088c5af08b5 0x18e41be403f807e 0x60c1e189248307 0xfc49d41838cba) (w 0xe940c4818d1012 0xc2432e87a30e1a 0x102a01fc18306a6 0x1c341d1418393be))) (q (q (w 0x170c2e7800a8323 0x6f625583e28377 0x1d120e0c659156d 0xb820e2c20703ea) (w 0x75618c80fd033e 0xc6410d84af05c1 0x1a24319837c83b3 0x7a64e4811083cb)) (q (w 0x39406c81d90e89 0x4ec31341ed85da 0x1abc32781450476 0x3f405d84590722) (w 0x8042dd87450ff2 0x1094177886d03e2 0xb8404182cd03da 0xc4c0a4803f109e)))) (q (q (q (w 0x18dc31980011012 0x7b616b81bf011e 0x7540f882010e89 0xb2c52f41f781c2) (w 0x153c47c85bb10da 0x18f43c389df0196 0x7dc42783090ae2 0x20b407082ef039e)) (q (w 0x6fc34484d303da 0xb5c3ee8633011e 0x202418986690a36 0x5c20f6c8c10002) (w 0x2e220b8c01101fa 0x250a0fbc5710306 0x71443681f703f2 0x20b41b6886c838b))) (q (q (w 0xb5c047803f03ee 0x19b44a6808f8612 0x19a428d884f03ca 0x2520f2c1ed1182) (w 0x229c41688f9090a 0x134c1ad836d0a42 0x7e618980911286 0x1f741f4895b11f1)) (q (w 0x192c3ce8a2305d6 0x250c0fc886d0b76 0x134c34482cd0122 0xccc334851b0c7e) (w 0x20c189839703da 0x440482e100b2 0xb5c0df81e51182 0x6fe31c89248123))))))))) (q (q (q (q (q (q (q (q (w 0x26141d340918122 0xdda0ecc1d9052a 0x16bc4fc41e58722 0x159c029894b077a) (w 0xafc085806703f2 0xbbc31c892503ca 0x7644a1874501ca 0xb8402c81490c6e)) (q (w 0xd4c26c803f109e 0x19a44a68313031a 0x180432a40539182 0x5bc20f84c503f2) (w 0x48c4928377028a 0xbbc31c83910176 0x1f7402980d901fa 0xe5c0a480910cd2))) (q (q (w 0xb8402c80830626 0x23044a6803f109e 0x74c0de83fa80a7 0x2724589854f077a) (w 0x1abc3ce84590476 0x3f4094864b0ff2 0x21b43a289250b76 0x7c410086391286)) (q (w 0x14c0e7820303f6 0xfc42782e100b2 0x2304334835309b2 0xb540cf403f929a) (w 0x14e070831305c2 0xc240e2808f05dd 0x384029884f02e2 0x19a4189803f105a)))) (q (q (q (w 0x6fa01fc94d1182 0x230401f88090002 0x2cea01fc94f0c66 0xd4407a405381b2) (w 0x2494000804a8107 0xfc49d894f0c72 0xe1c4a7403f9182 0xd143ae403f807e)) (q (w 0x8e01180aa8097 0x27c201fc03f06f9 0x265a047c367057a 0x11f2048c5bb0d3e) (w 0x5413040f582d2 0x431c89cc8217 0x2e74297830f0eca 0x1c01d800d0d5e))) (q (q (w 0x21c040803d001e 0xfa003c1770112 0x15a430a400d8bea 0xee2678486801f) (w 0xab201ec5c30c45 0x15f401f40818cbe 0x2264af803e810f 0xfa0b4c55d007d)) (q (w 0x157c01f416f8ac2 0x5de2b1803e82e3 0xfa0cfc565007d 0x15fc01f41bd8b06) (w 0x7162c3803e837f 0xfa0e9c581007d 0x88401f41d98b0a 0x7b62fd803e83cb))))) (q (q (q (q (w 0xfa0fcc5f7007d 0x88c01f41fd87be 0x82610e803e8407 0xfa105c225007d) (w 0x29bc01f420d94e6 0x87659e803e842f 0xfa110c85f007d 0x2d3401f42239466)) (q (w 0x8ae151803e844b 0xfa116c9ad007d 0x271401f423193fe 0x8de526803e846b) (w 0xfa11cc379007d 0x276c01f423b96fa 0x9465d9803e849b 0xfa129c369007d))) (q (q (w 0x91c01f40b7816e 0x816102803e848f 0xfa12aca4f007d 0xcbc01f425795d6) (w 0x986237803e84bf 0xfa132c9a7007d 0x2d7c01f4025804a 0x9fe25e803e84f3)) (q (w 0xfa108c211007d 0x135c01f4281976a 0x13e027803e8507 0xfa146c651007d) (w 0x1a7c172403f8d16 0x34626e80d106ae 0x1d4400e86390eb1 0x18cc3ac429b8002)))) (q (q (q (w 0x128c24b429d803a 0x1ae0358926853f 0x232151c01d1119 0x1c50f408d800e) (w 0xa9e00382ba854b 0x283a156c0070885 0x1c50d42af800e 0xaee0038a5e8563)) (q (w 0x104a161c00706e9 0x1c20e42cd800e 0xb6e003841a85ab 0x74216ec0070771) (w 0x1c54c41d1800e 0xb9600386c885c7 0x66a133c00704cd 0x1c11c419b800e))) (q (q (w 0xbae00389028473 0x9a2176c0070e21 0x1c1c54269800e 0xbf600389e285e7) (w 0x97a05fc007017d 0x1c164425f800e 0x87e003821e8593 0x66207cc00701f1)) (q (w 0x1c0c04199800e 0x60613185e0800f 0x4412d842d0285 0xb3e167859e8287) (w 0x167a180c3170766 0x2fc180431780b2 0xca605482ba8603 0x24fc00e8633110d)))))) (q (q (q (q (q (w 0x5de0ec8176865b 0xcbe00e8639110d 0x24b219ec0011242 0x3432a434d820a) (w 0xda625281fe86af 0x85447a833f0465 0x4140ff82f70956 0x2f4219fc92d0ae2)) (q (w 0xd04322437589ba 0xde61c0894086ef 0x79418a86ff0b3d 0x97c02f83e0862b) (w 0x167a12fc319009e 0x1c34113437d8976 0x21a41a886450f46 0xc24196863f0052))) (q (q (w 0xcb42ca8b17117a 0xa6434801d110e 0x212a113c637107d 0xbda014c1e50052) (w 0x221c1898029069a 0xa9c11c4029803a 0xaba11cc3890732 0x221a179c2f30362)) (q (w 0x7da1a6c01d0c6e 0x18e40784381861a 0x46004801115c6 0x18e44908001161d) (w 0x201400e88871282 0x2c5c45e40298052 0xa36104828c81e3 0xa0a1c4c1fb0b4d)))) (q (q (q (w 0x74443892d020a 0xcf619e88050717 0x1324097838f15a1 0xe3e1a0816102ae) (w 0xe3c03482af1281 0xe3e196802906ce 0x1e74192861906ed 0x7bc378896d02aa)) (q (w 0xe3c05e81f3158a 0x195c1bc88a30682 0x289c1e481a7110e 0x22f41b382bd065a) (w 0x2f520d3c029067a 0x5461b3819b02a2 0x52438b82090399 0xcf445e81fb087e))) (q (q (w 0x3dc4fb419b8052 0x18f43c886a5022a 0x275c12080410ace 0x2f438b819b0396) (w 0x221c0fd843f0636 0x52415e8657003a 0x2014014833d117a 0x22f41b382ed034e)) (q (w 0x10fa020c029067a 0x22f20cdc0290e2e 0x72e19e81a786f2 0x22f401482bd0449) (w 0x11420f7c941067a 0x7640f741f38872 0xcf415788bc83df 0x187405543419282))))) (q (q (q (q (w 0x6c402c826f0492 0x6aa0d8c2bd05e6 0x99c008809b8136 0x6c400e888706c2) (w 0x72c0208029057a 0x250419e88bd0cea 0x6ae1a0808503de 0x22f40d5831b0b4d)) (q (w 0x6ae0148389067a 0x6ac49e834d0de5 0xcb40e588a3068e 0x275a020c0411052) (w 0x221c18588bd03ca 0xa40208805060a 0x1df405a82828357 0x10fc00881ab0042))) (q (q (w 0x221c45e81fb06c2 0x10401483050616 0x222010c8050292 0xe2c0104089862e) (w 0xafc159808c8043 0x23c30d8268816b 0xaf4176824102a2 0x7ec1b68acd0336)) (q (w 0xc141858887117a 0x20a41c5880503ca 0x18fc02082f90042 0x3c2010c029065a) (w 0x106010884b0612 0x894210843706dd 0xa4162892d001a 0x445e89410cea)))) (q (q (q (w 0x18a404e81f2811f 0xa416281bd001a 0x23d20a8c9410cea 0x250455183c104aa) (w 0x3240478567125a 0x9ea0cdc6371272 0xf044fc85a302a2 0x66c0e781bd11ea)) (q (w 0x23c2b386371272 0x445e82c506c2 0x23e19684dd0052 0xd840a8c31d05e5) (w 0xa4196865d117a 0x15ec4a080550337 0x104010884b11ea 0x13745d141ab865a))) (q (q (w 0x23c402819b065a 0x1e1c113863c8363 0x66c02080210362 0x8da047c08f100a) (w 0x23c443419b801a 0x23e4a08921003a 0xd1c1a981a71145 0x3c2047c32d011e)) (q (w 0x3c649088050002 0x98c15a81511281 0x3c404785a70052 0x81c028821282a3) (w 0xac40cc81650efa 0x18fc21683950726 0xa41318b43065a 0x250400e888701c2))))))) (q (q (q (q (q (q (w 0x666078808f1052 0xb2c06a84c90355 0xcec18981c7034a 0x221c07081991146) (w 0x54445e8941003a 0xcb4047882901e2 0x73c19f408f8052 0x3840b682d11272)) (q (w 0x104010884b0052 0xa600088050626 0xa441488e50129 0x1964490804111c2) (w 0x23c49e8577065a 0x169c58780211096 0x16bc5e740219282 0xe444a040299712))) (q (q (w 0x8619780211146 0x10618282ff0fe9 0x2bca047cb6b124d 0x5ba078c4d30cb6) (w 0x2c1f2415183fa 0x3a0b6c0150026 0x2f2c52c400f8556 0x666256802082df)) (q (w 0x820d3c1af0041 0x19bc01041ab8cee 0x6c633c8020835f 0x820e5c4f50041) (w 0x6a401041ad835a 0x7be27780208353 0x820f9c6730041 0x13cc010421389e2)))) (q (q (q (w 0x89e2758020844b 0x82124c46d0041 0x142c01042558a1a 0x9be288802084cf) (w 0x82159c52d0041 0x11e401042b588e6 0xafe2988020857b 0x82179c4b30041)) (q (w 0x12a4010431b894e 0xcb62508020863b 0x820dac1b50041 0x138c010432f89c2) (w 0xcfe2728020867b 0x821a0c5090041 0x68401041a38346 0x6760ce80208343))) (q (q (w 0x820dbc1b70041 0x150401041b38366 0xdbe29b8020869b 0x821bbc53b0041) (w 0x14e401043798a7a 0x8629f80208713 0x1a221c5c51b09f9 0x146c27d438f8a36)) (q (w 0xe8628d8680873f 0x2221d3c46b0bc9 0xd4403840898642 0x306060810680e3) (w 0x23415381f90c55 0xa9e12a8654820f 0xc8600e863310fd 0xede45a80010ff9))))) (q (q (q (q (w 0xdba1dcc2550ad5 0xa7a1dfc377014e 0x18e443f429f83fa 0x89c1b743c5803a) (w 0x1cc0b643cb8492 0xf3e1868a9082db 0x1ec03b83b91235 0x1024203840300fa)) (q (w 0x16bc2b4860e8773 0xc8448b844f0892 0x245c2d787ab07bb 0xc3451443df8642) (w 0x1dc4ad8ba487c7 0x101c201807d00f6 0x134c00e887f0812 0x245c078875312e6))) (q (q (w 0xfa61e289010642 0x7fc13c80e507c9 0xc74189810501fe 0x6ac45a80010ffa) (w 0xfa41dc891b0ad6 0x1ec03b801d10fe 0x1024203840300fa 0xeda07fc3c51202)) (q (w 0xc6c1dc81ab093a 0x7f448d83c51202 0x1ec20184070ad6 0x6ae204807700fa) (w 0x246c1908257071d 0x100c203856b03fa 0x102403b807d00f6 0x16bc48542578356)))) (q (q (q (w 0x95c33a89130c6e 0x246c0d584d31042 0x1134224801d10fe 0xc8448b83c51202) (w 0x3fe07f88ef0cae 0x6ae00e863710fd 0x95e0fe831b07ed 0x1dc48d819b0ad5)) (q (w 0x101c201807d00f6 0x125a03bc1bd0812 0x1f0a03dc1fd0636 0x113422484d30cb6) (w 0xc8448b83c51202 0xde4161862880fb 0x246c2d184c9001a 0x25cc1dc89610906))) (q (q (w 0xf041f5807d0e3e 0x11242b381bd11de 0x3fc1e289010896 0x25820cdc1ab1216) (w 0x342b783c108ea 0x112403b891b11de 0x3fc1e289010896 0x66e0cd81ab1216)) (q (w 0x3fc12a842102d9 0x66c03e8249001a 0xf1448083c1120a 0x6ac485807711de) (w 0x1ec47740779236 0x3c41dc83df0782 0x15a43bf8757120a 0x1dc489865907ba)))))) (q (q (q (q (q (w 0xc8448b81ab1216 0x8fa03bc3c51202 0x2ea42cf82fd00ba 0x1f618881f10436) (w 0x3c63f7800110b5 0x3e207fc65d0005 0x9740a9810b019e 0x9cc13d8a8504b2)) (q (w 0x10b40fa880f06da 0x407580dd0ece 0x96404640cf81c2 0x3fc0e680a5033a) (w 0x191c5ac84c90406 0xcec23f87051302 0x1974000842d0fe6 0x7d419d865d0746))) (q (q (w 0x3743b3842d0fe6 0xc24067829501d6 0x203400080e10fda 0x29600080e10c66) (w 0x33c05283990169 0x2960708001101e 0x19743228b6d0f2d 0x80c0e6824b0676)) (q (w 0x1d9c21687f303ea 0x38400080eb01ba 0x2032052c0a50b46 0x405280cf8c66) (w 0x231a052c0e101e2 0x27aa07fc8c3051a 0x27c2ef84150882 0x2d408980f900d2)))) (q (q (q (w 0xc441418ba90576 0xae40e68259118e 0x182421681f50412 0x29dc1b680ff0a86) (w 0x37407587650c66 0x27e07080a501e2 0x22ca07fc14702b9 0x941e0825500f6)) (q (w 0x2f44b98489118e 0x230c12a835680f7 0x195c32c88c7004a 0x15c403d87870c7a) (w 0x231445f80b300f2 0x20ec17486330c6e 0x3840528765013e 0xeca012c0dd01d6))) (q (q (w 0x3fa03dc2eb160a 0x9742ef84150882 0xe142cf806904e2 0x167a04fc42d04d2) (w 0x79413240a5836e 0x42e03b872881ff 0x26ea03fc07700fd 0x1dc4ca414780ee)) (q (w 0x5b603b83b482a7 0x13b20cdc077045d 0x1dc4b841ab80ee 0x1de03b8a38839b) (w 0x81c400831305a1 0x136216804d0ea2 0xc24117c65d00a9 0x227c19d863704da))))) (q (q (q (q (w 0x1362648229009a 0xa8418484f70c8d 0x926494865d06a2 0x1324124804d10c9) (w 0x72c4948225067e 0x1ca026c1ef1106 0xe8a039c25503e6 0x280431e4249852a)) (q (w 0xf65e5803c8497 0x170c04380a90b3d 0x2c0408b8bcb1292 0x24da054ca290cae) (w 0x25241c08b01046a 0xc3405488ff0c6a 0x45e31c892a8153 0x95c11583d10f49))) (q (q (w 0x6fc49b831b041a 0x6dc0d18106837f 0xad40df410784fa 0x254c580878a8347) (w 0x18dc44841bf861a 0x2cdc1ec420d803a 0x41c12b834d07fe 0xad40de831b03fa)) (q (w 0xd8c0d381d0820f 0x2a440bf844684af 0x1d0c0ef86a510e6 0x137406484831546) (w 0x23fc1e082571066 0x224449b830f020e 0x18f400e86570cb6 0x231c10689490ae2)))) (q (q (q (w 0x6fc186892b0002 0x89c054891c820f 0x841a683410992 0x7441998937065a) (w 0x2244187844710e6 0x197446380a5003a 0x2a632b81bf020e 0x2a4106c2bd0b3d)) (q (w 0x2a60df865d118e 0x15c447f81a31291 0xc34054863d07c6 0x15c45f440a9837e) (w 0x41c054865b0c7a 0x3643d240a9861a 0x29d408281ff16b6 0x12d44a441078626))) (q (q (w 0x4fe09f8a5d0c6e 0x18dc10780cd1291 0x2ec09f8145159a 0x196c11487a501b2) (w 0x2a1c47f827914ea 0x24ac189838506f6 0x41405f8107094a 0x33649b801d1122)) (q (w 0x394091c0510245 0x231c2cf80bf019a 0x41454388ff097e 0x7444889370626) (w 0x2f1a05fc0a9101e 0xc7408340cd8cba 0x41e00e8891126e 0x6cc189810513d1)))))))) (q (q (q (q (q (q (w 0x740838891126e 0x2a440780bf020f 0x4fe1b88824817f 0x56c0b0813d01e5) (w 0xbec04940f3885a 0x68e172862a8127 0x1e4a0dfc05d0485 0x247a107c5d70b8e)) (q (w 0x95448f422794ea 0xe6c3ce86428487 0xe4449542598b5e 0x9a6156862884cb) (w 0x1ee1b6830f00f5 0x442cf83830135 0x7ec1b0830103a2 0x108448f40118582))) (q (q (w 0x26e107892b001a 0x2004107c1e514e9 0xbe41858847123e 0x9c62b48789019a) (w 0x1e744d482739246 0x26c49386610c8a 0x29ec132889f0676 0xc2414c409b9256)) (q (w 0xcec32287a30e1a 0x18dc04d428d8cb2 0x85c139409b937e 0xc440f28ba9016a) (w 0x384547421783f6 0xae61c3892a84e7 0xc2431b826d0c79 0x19143ce89a90452)))) (q (q (q (w 0xae445c865d0676 0x99444f86331252 0x24ac00682608587 0x26e16188470136) (w 0x249c10b828d108d 0x19143ce89a90136 0xae445c833b0cba 0x99444f86331252)) (q (w 0x76416082408137 0x85e0fd831103ca 0x9bc13482bd0575 0x3432a85030242) (w 0x48604d85a31256 0x26c090863700d5 0x6f41944121904a 0x1d40b04241801a))) (q (q (w 0x9dc20f825d073e 0x1a5c15e80a701f2 0xaec1348397013a 0x24ac0068399055a) (w 0x26c2d1826500d6 0x22e4090836d0c7e 0x1d64df82b90c6e 0x13fa04dc2b91171)) (q (w 0x2194400809b066e 0x249c491856900ea 0xbbc0ea81e0813b 0x1caa053c0e1063e) (w 0x3e6184814d0e0e 0x29e41280a7108e 0x29c0c686d1137d 0x27415c88b91256))))) (q (q (q (q (w 0x248c03a88650cca 0x90c32a409d924e 0x26fc49580fb0bd6 0x199c49185690b66) (w 0x29e03a8865066e 0xf5449585eb054d 0xeac48f87090dae 0x199c2b4830b0312)) (q (w 0x23c05340fb866e 0x27449380751172 0x4fc002409d8572 0x1d4432830b01f6) (w 0x79411340a7908e 0x48640080fb863e 0x22e4047892b014e 0x249c49180750572))) (q (q (w 0x482047c847013a 0xdc445c88250e7a 0x15a4432892906ca 0x26a053c9271246) (w 0x12c3ce89a904e2 0x248c03a8865014e 0x1994423809d0666 0x165a047c927011e)) (q (w 0x15a41b289290cb2 0x199c07c409b8666 0x274047809b1172 0x249c491807510ca) (w 0x23c132889e811f 0x26e10a8a74811f 0x97a04ec3450c89 0x24ac1cc8283020a)))) (q (q (q (w 0xc2418588471002 0x8d421e85e6814f 0x2004120891f048e 0x9b42b7800511e2) (w 0x24ac491863f0ae2 0x26fc15c88b9014e 0x26a07cc08f00ea 0x1b84119891f0626)) (q (w 0x26e0ef82a10306 0x29c04d80fb108d 0x3e403a8865011e 0x248c15c88b9137e) (w 0x1611480048137 0x20040028381108d 0x29c32e892b0136 0x26fc31f82b91172))) (q (q (w 0x1d44328923011e 0x99c1ab40758c6e 0x2dc07e8210811f 0x29e03a85188137) (w 0x24e45c876f0125 0x2de1ff843307f9 0x3e606c80fd06f9 0x143a07dc369126d)) (q (w 0x2b344194121863e 0x15441ba80bd039e 0xf042dd83450d0a 0x15bc22b413f8ade) (w 0x78613e844683ab 0x26da108c09d10e5 0x7940ec8aa7171a 0x89e4a98311126e)))))) (q (q (q (q (q (w 0x197c31c81631255 0x58e090880f044e 0x2f426e85af1581 0x18dc21f892b1292) (w 0x5b447f42278c72 0x9440998131049e 0x24dc1a183250a9a 0x25242b48b1f03ae)) (q (w 0x5542db87e70c6e 0x12c3ce89c90f2e 0x12e32c822710e6 0x25242b78375022d) (w 0xc5431b88ff10e6 0x12c4a9827d0022 0x20cc4568a5d02c6 0x18cc4aa837b118e))) (q (q (w 0xc544a94011918e 0x272409f8b1f11fe 0x16ec04e879d1446 0xc440e781fb10e6) (w 0x18dc4a4863312aa 0xbb432b86391256 0x441bd88ad06c6 0x27c108404b918e)) (q (w 0xa5c0e1827d0f3a 0xf042b78099156a 0x23fc1d783b1047e 0x37403e821b0b3e) (w 0x12c56680bd0036 0x25544a48657115a 0x18cc31b82ed06f6 0x4431c83631256)))) (q (q (q (w 0x45a008c311118e 0x48440780110002 0x12e42a801f0023 0x200203cc0791031) (w 0xad4311407d8c72 0x27e15a834c8133 0x8240a841218332 0xe540d281648263)) (q (w 0x35e06b82b10726 0x4ce0d981a10119 0xc640f28a751265 0xb543018252827f) (w 0x58e1c3801e82a3 0x80453a838702a1 0x2140b180f903e2 0x2240f283190b3e))) (q (q (w 0xc5c11f40858592 0xc640f282c9010a 0x22602c82e0810b 0x26a07cc3e10501) (w 0x5e202fc0f900be 0x794118868303b6 0x24dc17080590632 0xb9c089874a80b3)) (q (w 0x1a0c04482e11752 0x2260f289370632 0xe8c04e82ff0b59 0x1e043bb870d1302) (w 0x199c12985eb07aa 0x7941c888a10b66 0x24bc02c8567126e 0x2ddc43388bb00be))))) (w 0x2fc0850112 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,66498742336049359281455145),(2,631425590184373861138412535833),(3,1053962173867958469),(5,128657491853445),(6,17114734831),(7,911162558709727162607421890601),(8,17047134377),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(12,402938189067800922036604726386664038072329),(13,1144013822027341973),(14,53),(15,2080948),(16,9445732883617782431840),(17,62870636617056572025176197),(18,7084364962158684577836),(19,125357748953229),(20,38690238422650500254761016),(24,1261038684137005063),(25,837755300987019325),(26,119989614136321549866778630),(27,2670663),(28,905319193217540233),(29,1531292598890307604),(30,9445818462457674113232),(31,17114734761),(32,105563317280821),(33,17047134332),(35,1053962173263577112),(37,2080808),(38,547216951244711155959071055896),(39,140203907399849),(41,6789217058628868137096),(42,4722929490003845677112),(44,127557711503513),(47,963863239258415164),(48,8560226109437932511365),(49,60453080139246041629401236),(50,119307817427097),(53,8855464092652247294036),(56,37783101264002721809539097),(57,1148550411902967904),(58,140751716917332),(59,277330608654923735874344075280),(60,9298023757608678400028),(61,1153027619627049117),(62,99516003549208),(63,1823983139865886726),(64,4612194980717128228937),(65,14020102025497817915437),(66,12953395353),(67,16175145189),(70,11678236816),(71,1153061708514418784),(72,309515538592761494441524830249),(73,5111692164729929484554181194194985),(74,14020102025496744124445),(75,1878069771338743868),(76,77380144857966264442232928),(78,14020102025498287628333),(79,77380144776890473952575584),(82,12953329760),(83,17181605972),(84,1693493106256977945),(86,14056905430107817541668),(87,1135009372758876221),(88,92369177813049),(89,105564391800889),(90,97318390276254),(91,8560262140434176327816),(92,117658147291287),(95,206725232697385),(96,940910600596104821567476727872),(98,3136252770294392332307),(99,229254349103172),(101,1878056576125411401),(102,1693422186347896873),(103,99516003876888),(104,4612172453919945162781),(105,11806479192865420714025),(106,66497598579369994469146769),(107,9408681745840482754707),(109,9297969753445880012840),(113,1135006073687121981),(115,98967321321529),(120,864785696656367660),(121,4462655056206437877886798097711188),(122,162185415049262),(125,1144031415689748628),(127,15973785769),(129,38690238382114254243725368),(131,17046904928),(132,118209178165392),(133,1783483732595408962),(135,1445724206372757533),(136,13134644792563807625284),(137,6789181034780322676872),(139,17047134292),(140,89464680070537568997154854),(143,729669461565677620),(144,77380144776888824685133920),(145,55616491349509745386070149),(146,13909408034862441963580),(147,972878684850667668),(148,972877035583201416),(152,1044953324540207267),(153,95668317397088),(154,8322318388),(155,596749063320599560612287324293),(156,7084364964907732607040),(157,1135037413527871660),(159,131952737984624),(161,981888085410554019),(163,262470491963644309505084358662),(166,1896077572308312105),(167,12886376512),(169,15053020599040051159106),(170,3383611),(175,12080840728),(179,8560230603689764896913),(180,15973810374),(181,14020102025498220863580),(183,9445872508951938793680),(184,15973810342),(185,1144020416613294133),(187,1085498365368934566),(188,1753268),(192,1135039063399366701),(193,15385147564608570368041),(195,84626873593023827017891857),(199,14295760960),(200,15975456864322930016304),(203,89464606297072073175277604),(204,119311307448416),(205,15089873537195483340806),(206,88521357631584),(207,15973531814),(209,77380144857964063808102558),(211,106113677893728),(212,88521223381088),(213,277327586008310771481005129734),(214,88521223315552),(215,141304359002208),(216,141304224686176),(217,88520954880096),(218,106113677860960),(219,106113677795424),(221,1085497817693896837),(222,16175145161),(223,70125113921492577663877265),(224,1711436585461653564),(226,15638012073),(227,17114267792),(228,584378427639960483573290868876),(229,139103053258848),(230,262470491963644302907209203716),(232,9445818439364976746656),(233,15638241449),(234,1603340847750488137),(236,16175145129),(238,99516272115740),(240,72844901903755708512600160),(242,1384615),(244,15532721522146049335364),(245,7084364968756828586048),(246,17114718443),(247,121510330343520),(249,141304358903904),(251,4722929488352162193449),(252,16175194287),(254,14430052551),(255,972895729361297556),(257,1368227),(258,15570878627),(261,1433767),(262,132505178480736),(263,118209849401497),(265,139103053652064),(267,132503299268777),(268,161631296610338),(270,9445881516149381341360),(271,8892235966570250403998),(272,140203505025222),(273,132507124703395),(274,121509793472608),(277,118761685852307),(278,140203907653830),(279,4612154443370531881016),(283,130857454723273),(284,1153061708514271425),(285,14430052505),(286,96718788228417968746602525),(290,8560118005452542083217),(292,11806713414681264357432),(293,4722852928810784325668),(294,132506923262125),(296,14430052521),(298,140202699579488),(299,9445818439364506787936),(300,38690238422648850382921764),(304,9445818464107209531561),(306,14228611156),(307,140202699612256),(308,77380144857966262831390878),(309,116556554731572),(310,1026937274548166740),(311,140202699120736),(313,66498041368793302781075596),(314,138554572283969),(316,12349366422),(318,141303418986592),(319,118211795820697),(321,12148088982),(322,125357748199465),(324,31435465893739874790965256),(325,6936804533563640979589),(326,4612194984563271229481),(328,11806479210458210828317),(332,96718677764131257412157481),(333,729663412841750553),(334,139099093745796),(335,122060220833993),(337,16107602032),(338,1532048),(340,792320314347832161333569462289),(342,132503030833310),(343,17114341520),(344,17114292368),(345,122610379268192),(346,132505178546272),(347,1144013822027309205),(349,2089104),(350,132505178087520),(351,122610110832736),(357,8892235962171398496401),(358,112710814679172),(359,16174817457),(361,4868352767089857845237123508388004),(364,207264116547604),(365,120407396073604),(366,108312768168068),(369,106114483200141),(370,132503030800542),(377,119310501748832),(384,1153054008711544985),(397,119311441666144),(398,119311441272928),(404,9445881516151394894056),(405,6678482553739794333720),(406,119311441764448),(407,121510733455456),(414,139103053766752),(415,121510732996704),(416,122610245099616),(420,122060287959187),(421,1135006066506440733),(422,9445723876418527690848),(427,140754603090142),(431,14020088499304699273276),(436,968391030222299284),(437,128657491935436),(439,9445732885817342951520),(442,309516445619280198077180649501),(443,9445732885817342558304),(447,815242252061605928),(452,8191345279406278180960),(453,1135028616360591457),(455,1157563658807017569),(461,15532721522146049073188),(463,9298154428528259072097),(464,1157564759124344929),(467,9445818464106740031689),(470,8154384221869138354346),(477,109412279795844),(479,9445732885817342435424),(481,14020102025496744173597),(484,815246651652546713),(485,77380144785897674012991584),(486,68915450200581002192322588),(487,10330505466592283009044),(489,4624914337871834094543814398115973),(491,1026937276696404100),(496,14362935495),(519,972895729361297429),(524,8191327245212867690548),(528,1153061708313092311),(530,846776247359185044),(532,106390195001530327400448017),(534,102815948365981),(553,1711436584387616797),(559,105565196329001),(560,9408979020803512574109),(561,89464679867871187450511368),(563,12396716473473078755344),(573,940906971162026567150493933633),(581,14020102025497818079309),(589,17114513466),(600,756688307866116120),(602,38690238368603455361720380),(607,1693406791104733225),(608,131956697014313),(627,9297974255401676275756),(639,34155991763765507781926937),(640,89465565527763905669283876),(643,109962370818149),(652,14228553812),(665,99135643833548586854195208),(674,77380144857950869198864553),(675,1531292598890307652),(676,110514274730036),(682,9298190421031528144920),(683,12953288732),(684,1135009365041324077),(719,1581200),(720,13909421561055292334140),(725,13134563722822712401961),(730,14362779772),(740,1039908322795406712847607537709),(742,2081021),(756,62126769381408),(759,98967321255961),(766,105563384709184),(767,16912908412),(774,316941969976585257892931108896),(800,2596457946921626782605488106635296),(824,1135035763589218428),(833,101166211080339),(834,1531279404348022804),(843,9445818464105129156753),(845,38690238382116451924680745),(849,3514709),(850,3547417),(854,3350793),(862,11274813480),(875,3481969),(876,3514697),(877,837768495126552637),(882,3547433),(883,96718788372538105631539231),(890,774708206148550700),(893,3984965149814021595204),(897,756693807639068712),(902,3547457),(909,3252551),(917,96718788228419618752274473),(918,1026909785281298532),(923,1053962173263609884),(925,4722695268184109531156),(928,4169401060404647886880),(933,117658617004164),(936,954852191243370580),(939,3514721),(940,810737003167514676),(941,1697914240901873700),(946,864780198695960640),(947,729666712316706840),(953,222108798763054),(964,563012082606768184),(972,105557411561496),(982,72845197015620544632070284),(990,8412553066102185599013),(996,1026942225304035460),(1004,106390195001530327535001632),(1033,96718788498638894929412141),(1132,1053962173263904832),(1134,1053962173263806516),(1158,140201960308794),(1162,14020102025497549692988),(1197,1531279404817883209),(1204,3088741),(1207,13134536690777708634148),(1209,3416405),(1211,8117540287062857556101),(1216,3416445),(1228,1026938374327705637),(1231,3547445),(1232,1531277205324406809),(1236,3449209),(1246,77380144857964063808299177),(1247,12147720276),(1248,833265447134036008),(1251,837758600931737658),(1252,3449189),(1262,963871486468358293),(1263,3416421),(1268,101165875511440),(1273,250093207523047756379608817689),(1283,1144052856702607413),(1296,31435797881084508140503048),(1297,3449173),(1300,1693423833534890025),(1302,8855247895676850700337),(1306,1697927436652216380),(1312,140198202048540),(1313,206718655463452),(1314,563003283292266521),(1316,105564458917952),(1321,11806641357087226429496),(1325,14020102025498220863548),(1326,1144016570403495997),(1328,105563384447016),(1338,118209849376921),(1350,32644834507258870775586852),(1357,107598567396306945705582628),(1362,9335119953372283437108),(1363,118209849376915),(1371,14020102025498623516732),(1374,131954817966121),(1375,209463139803156),(1378,11363757331797856657428),(1379,1531292599292960788),(1383,14020102025498287677499),(1384,14020102025497213886517),(1387,864785694038827049),(1390,17047134308),(1407,9445818464106203160752),(1408,139654083911805),(1409,9298154428528259072029),(1418,209463139803204),(1422,8449577152597792981016),(1426,1053962173263708200),(1428,122060219670551),(1429,140197933613080),(1433,37782916774041237798166564),(1435,8560284664479895593158),(1436,1387141674136084521),(1447,539807145985594446414204797064),(1450,96718788228420168508104745),(1452,14020102025497549643836),(1454,96718788228420168507973657),(1459,96718788228420167501291537),(1463,14020102025497549430813),(1466,732891938021731961982089986073),(1469,96718788372538105564430365),(1472,13134568226422339739683),(1481,4722875425365692973097),(1483,732891937394493123879929782280),(1492,12349391007),(1508,114852675792878126511005756),(1509,16175194347),(1511,1878071421747167324),(1516,1697916440126726212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369359 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16402f81d91265 0x209c1e4886680b3 0xcd419c8337110a 0x21445d80590936) (w 0xc641074059926e 0x2160d9812a80bf 0x205202cc05f00b1 0x794553405f803a)) (q (w 0x198c58a8b588113 0x3e625589368137 0x2552095c399020d 0x18cc1998949096a) (w 0x18c47f82ef0c6e 0x9e449b82b70476 0xe64080812b0cd2 0x18e1cc81170626))) (q (q (w 0x10a080c313024d 0x12fc3c380cb09a6 0x41449b4127820e 0x9e415b81008257) (w 0x23fc07c83130256 0x21207cc855024e 0xbd4147808d0072 0xc243338b92810b)) (q (w 0x4ae0828278824f 0x7fa07cc0f915b9 0x3ea0a8c313063a 0xc4c07c892b01d2) (w 0x3ee1b4893481f3 0x3c20b1c175098d 0x80c37a416580b2 0x54453a80e501b2)))) (q (q (q (w 0x32a0b6c8670626 0x18dc438886b09a6 0x5b425f87870c66 0x216c4308165106a) (w 0x219a0b2c85701e2 0x212078c0f10476 0x3c40b2408585e6 0x4c60e2813081e3)) (q (w 0x215c078863910c9 0x5960f9821c81e3 0x2dd2078c01d01e1 0x3c20b6c57b061a) (w 0x118a078c873070e 0x65421440198032 0x686006832882eb 0x2720e1c32d092d))) (q (q (w 0x134c5e7409d8b76 0x76e16280f083af 0x220c0f8c0010fe1 0x15cc1e082888403) (w 0x7a43ce42098092 0x83e099802083d3 0x66617981990401 0x24082811f0245)) (q (w 0x19642db86108013 0xb3416d839e823f 0x200c000891e8247 0x84600088068403) (w 0x5400580130775 0x89e33a8238843b 0x2234552866d0341 0x8ce02c80e68463))))) (q (q (q (q (w 0x6c41ab82551109 0xc2c11987f0846b 0x223c11a888c8467 0x197433486671122) (w 0x8e611982358c7a 0x15ec446803f106d 0x25dc05b423f8aea 0x23740038759166e)) (q (w 0x144c11082050456 0x21f414f85490946 0x159c4488179047e 0x8ec3f840078472) (w 0x220c11f800110fa 0x8d44488179000e 0xad410740078466 0x11dc02d8400816f))) (q (q (w 0x83e4c0848a840b 0x13c40385710fd9 0x1fb2027c80f045a 0x15bc2bd880701fe) (w 0x3402781fd0ff6 0x201a027c803101e 0x15a42588575163a 0x13e401804f1016)) (q (w 0x2a9c12280610ecd 0x4c40e282bb02ce 0x1860fe831103ca 0x18cc406833b024d) (w 0xe1c3fa83910fe6 0x203c40180610fda 0x1722030c01d0fe2 0x91207fc667029a)))) (q (q (q (w 0x132402a41318656 0x7041e081e8829b 0x2a9c09881d3100e 0x49c3f6831103ca) (w 0x1fec401801d0fe2 0x1fd419d82bb00c2 0x203c1c887f3070e 0x33c00e87f100fa)) (q (w 0x1fc2030c01d0fe2 0x8da03ec01d0c72 0x15544034131837a 0x18fc269835f12b6) (w 0x1cac34b80f082cf 0x108415d87f3008e 0x59c03981f30722 0x1e1c38689731302))) (q (q (w 0x197405880cd0f22 0x1fec01f87ed009e 0x202c407800d0262 0x1f4400880300c2) (w 0x1fc4067880f1656 0x714122403f803a 0x73c0df404783ca 0x18603a8882809f)) (q (w 0x281a03ac1e101e1 0x96203ec63f02e6 0x4fc40540b18cb2 0x223431c89270002) (w 0xdda067c8c3003a 0xe1c4a94131863a 0x1e1a067c0cf027f 0x4fc46141678306)))))) (q (q (q (q (q (w 0x6fe493800102e7 0x24ca022c045172d 0x21440e9cabd0476 0x38423d41e1819e) (w 0x7f618481f683d3 0xf04017805711f5 0x81c0378483077a 0x22a421680d7002e)) (q (w 0x16841a9833b105e 0x18dc4a281fd01e2 0x1e1c4b9898103d2 0x21444a981e1019a) (w 0x134c32d880b019e 0x134c063401792a2 0x5c0b9402f8f0e 0x31e1c38106802f))) (q (q (w 0x21444a881d30199 0x31c4614107819e 0x54449940c7820e 0x230c13a898103d2) (w 0x202c0638787027e 0x6fc319801712a2 0xd840784017924e 0x41e1b680f0818f)) (q (w 0x3c209fc35d01e1 0x7ec078417386ce 0x74e10380f0837f 0x3c20f0c1f501e1) (w 0x175407841e986b6 0x7ee2eb80f083eb 0x3c2103c5c701e1 0x1774078422184f6)))) (q (q (q (w 0x1b603680f08457 0x3c2116c27701e1 0xdcc07841c98392 0x8e612d80f0846b) (w 0x179a037c06f01e1 0x172c078423f84c6 0x90e12e80f08483 0x3c2122c2c701e1)) (q (w 0x1a4078406780ce 0x91e15680f080d3 0x2b5a127c3ad01e1 0x98c4cc425384c6) (w 0x96e17180f084b3 0x3c212ec26305a5 0xb2c078425f885a 0x38e13180e284e3))) (q (q (w 0x3c209bc13701e1 0x1094078427588c2 0x30613180c084ef 0x3c206ac0d501e1) (w 0x98c09d41138226 0x98613080f08277 0x3c2126c24d01e1 0x50c07840b5816a)) (q (w 0x9ee14580f08287 0x3c2002c2630009 0x1ec0784217842e 0x3ce07980f080f7) (w 0x3c206bc0d701e1 0x9440c40f184d2 0x84445f4025812a 0x2c14d87668423))))) (q (q (q (q (w 0x84449142638026 0x7a406388928423 0x30e061848684d3 0xae247802b0f91) (w 0x2142131c01504c5 0x2ce44484281819e 0x1364419817306c6 0x1e444cf83330c8e)) (q (w 0x5ce05f87871302 0x2f4264812f02b1 0x2b14568832700d2 0x55403e83031672) (w 0x26043c8899f0f0a 0x58203ec0bf0f0e 0x107c121839f0036 0x168c0e4822d082e))) (q (q (w 0x134c1a2864300d2 0x224431c892b16b2 0x22b45b7883300fa 0x5cc1c1859f06f6) (w 0x255405f87871302 0x19ec13e804b0037 0x2c92025c3870cae 0x4494407d84ce)) (q (w 0x16ec068412f901a 0x32426e848681a3 0x2554054878712e6 0x224400888550b9a) (w 0x95c4194155803a 0x4463827d02aa 0x18e400e88911256 0x2a20aac01d1122)))) (q (q (q (w 0x4442a857102ce 0x2b7400e88910086 0x6a021c01d1122 0x20cc0ed807b0762) (w 0x24ac00089a1118e 0x196c3c389730c72 0x21542e689550152 0x55400e88910022)) (q (w 0x16ec04b401b8086 0xc3c1bd807514ba 0x1d614981328087 0x164031808514e9) (w 0xe4441940858626 0x14e18980528153 0x55600080590fd5 0x20420b9c63300bd))) (q (q (w 0x1fc3b941c980b2 0x954529837680ff 0x1cda116c1f3063a 0x1084039822d15fe) (w 0x4940f98249104e 0x43f587910e1a 0x19744178833001a 0x1ce0b988311486)) (q (w 0x20c403980a90065 0xf5a019c81902e6 0x111411081bd005a 0x914238806d0c4e) (w 0x32c40f402d83f6 0x5cc41884d3044e 0xcc3c3882f1066 0x60c418406d9486))))))) (q (q (q (q (q (q (w 0x15c4521878702e6 0x1cc06381d080e7 0xabc419407384fa 0x20bc0368073036e) (w 0x774019801d102a 0x2062019c01d102a 0xce01983090aae 0x20442ab81551031)) (q (w 0x2adc0ee40338066 0x20c401986590676 0x260400e881502e6 0x155c40c8a430f0e) (w 0xcc1c888168067 0xc240e440339066 0x20cc01983871032 0x1fac0008a408067))) (q (q (w 0x2092019c8330066 0xce02f80330c72 0x191a02fc65d0139 0x3d410c406d868e) (w 0x4640cb85ab1702 0x1e443c386e513be 0x9ca039c5b303be 0x190c264800304b6)) (q (w 0x1ec1bd83a1034e 0x255405f87871302 0x13745e7407b818e 0x18242d7807b0066) (w 0x15c40b3878708fe 0x12a03dc955017e 0x6c40783010762 0x31c03d895303b6)))) (q (q (q (w 0x255405f857102ce 0x10c56e404b95ba 0x203c01981b509ba 0x2c0432d801b04ae) (w 0x2fc3c3804b0cae 0x3e4407401b92aa 0x4431c892b0002 0x215400d81168087)) (q (w 0x69c01940118022 0x231c31980108037 0x7bc01940118086 0x46008801e8087) (w 0x34200fc1a90065 0x174c03e404b83ce 0x1f6047801080f7 0xd5a047c2b502c9))) (q (q (w 0x6c400881a100f6 0xad42b381b102de 0x15a4140856f1082 0x214c32e881280f7) (w 0xd34015812c813b 0xbcc0d980a1040a 0x27417c80b3038e 0xa5402f87a30e1a)) (q (w 0x7cc1c8808f1072 0xad403d88530022 0x15a42b782811082 0xae1ce85430ace) (w 0x36408d82790e05 0x1ee0ff884880bf 0x2cc17c805100be 0x4202fc0e7073a))))) (q (q (q (q (w 0x17e17c805f038e 0x1c0c13c81051091 0x23c072807a811f 0x2cc17c805f0252) (w 0x39a02fc0e7073a 0x18cc429407b8c6e 0x20e419d809a811f 0x21041e080110722)) (q (w 0xc74255884709a6 0x18cc429805f094a 0x2134073839d0166 0x212202fc84900f6) (w 0x19b41ab407b894a 0x43c28188530137 0x1d041d2860d0502 0x19a40c684d51082))) (q (q (w 0x17c424831d0956 0x276008807b108e 0x23e04e8353011d 0xf0418e802f0c79) (w 0x18dc42688490a0e 0x1a0c0e3805b1082 0x1c0a04ec85300a6 0x71c53a80090406)) (q (w 0x214c32e809d1092 0x23c019863300ca 0x211c16b805f0022 0xe1c008400980f6) (w 0xc4c004840e80cb 0x288c00087ed090e 0x1ec3ce83c280f7 0x1af4429865d09ba)))) (q (q (q (w 0x36414e407b9092 0x29d40ff820301ca 0x43f683130012 0x1ee35e807b1092) (w 0x384189800903fd 0x1fb4424807b0066 0x211a004c6bd0002 0xca004c0090c72)) (q (w 0x1e441d407b81de 0xa8412988c280f3 0x2760d88356811f 0x27412a863302f1) (w 0x20ec0008846813b 0x2fe00e88368153 0x22ea068c2150a01 0x27400840e582a2))) (q (q (w 0x39e15a862a813b 0x4c2077c1f90c51 0x4bc46240f58682 0x43e12a801081f3) (w 0xa8a08bc1af0021 0x3f43964119802e 0x9f405281d08237 0x4a619d835e814b)) (q (w 0x16e02d81b30259 0x16a0aac1610065 0xf6c0b4405b85e6 0x227c09f80f282c3) (w 0x5960f9801081e7 0x26a431e821704d9 0xc2c19d83a50e0e 0x7cc0c988830cba)))))) (q (q (q (q (q (w 0x243400e80610022 0xcec3c441678022 0x59c08c8265113e 0x220a0b3c30b1246) (w 0x24a40b7c01d0c66 0x63633680a682e7 0x20020b3c16702e5 0x6860b3817380b2)) (q (w 0x19a432e809d1251 0x9c409b83d2834f 0xe54028806f03a6 0x35c12f87510562) (w 0x146441810701c2 0x71c0d2814d01a9 0xcec28c80e10626 0x227c053866d1252))) (q (q (w 0x29e0d383090022 0x44053801d00a1 0x211c13681671002 0x136402a40518342) (w 0x19b40f9892906a6 0x144019801d00c2 0xc241368011034e 0xa62028c1a1108e)) (q (w 0xc2456787a30e1a 0x1ac1a9890d0cce 0x68442380111252 0x29e0b780510232) (w 0x6a4026828d01e5 0x220c03080e1071e 0x5bc494806b0126 0x14408c80a70066)))) (q (q (q (w 0x59c40081a1108e 0x9aa026c923073a 0x15a4333801d0d36 0x5ca028c04d1246) (w 0x5ca035c011000a 0x211c0b7806b0616 0x12028c04d00a2 0x164400830b031a)) (q (w 0x14408c804d0022 0x1ae0c68010800b 0xc2403581f71251 0x4640d38005108e) (w 0x16026892300a2 0x1600286370a31 0x8ca026c13f0065 0xe4436d405185fe))) (q (q (w 0x443c3898106be 0x1ae002801d000e 0x20da049c3910021 0x43f880590e56) (w 0x1c3c8870d00a2 0x1404988750cd2 0x149422c80f0814f 0x1324281865302fa)) (q (w 0x2dec01982750136 0x1e3c3ab87910e1a 0x19a40fa866d000e 0x164c30b409b80a2) (w 0x35629181530c2a 0x4d206bc1850751 0x1fc0cb84830a96 0x147c30a86170b26))))) (q (q (q (q (w 0x1b943db81750bd2 0x1e3c3ab878712e6 0x1c3406b878d0dae 0x19a402880070f22) (w 0x35e04d801080ff 0x1ac447807f0232 0x21d441b80a7000a 0x8c4008407f8126)) (q (w 0x3ce2b385710aee 0x29c03f80d71459 0x20dc079809310ea 0x46203fc06b111e) (w 0x1474008809b0bd2 0x29c049887500fe 0x1fe035888f106e 0xf9c1f5858f02c1))) (q (q (w 0xa1c2f5854b0032 0x66c30a8617032e 0x65406a85230d5a 0x431788890bd2) (w 0x1b6437287b710f2 0x3cc3c686d70f1e 0x1440038791106e 0x221200cc6090cd2)) (q (w 0x443e87f10476 0x1e3c3ab852508ba 0x223c00c8669000e 0x4404d8119145a) (w 0x14035888f00fe 0x164053809310ea 0x7400280010fe2 0x1fe000803e8033)))) (q (q (q (w 0x19a44a3809d1289 0x4204dc65d0cce 0x117c53040a784ce 0x35e10b88c281ab) (w 0x17a079c0051171 0x21c01e405f8612 0x35602880d4807b 0x2da069c30901a5)) (q (w 0x19740fe40b785e6 0xae2b8802a826f 0x242038c30b00e1 0x199c007409186aa) (w 0x4fe1ac8374801f 0x42006c00d0021 0xe5c00841538732 0x59e1ca801082c3))) (q (q (w 0x420b7c1ed0021 0x1954008417384de 0x4f609e80328023 0xca0a0c1410065) (w 0x37401940e181c2 0x5d61b1803281bb 0xca0c2c1a50065 0x3b401940eb81d6)) (q (w 0x37e06f803281db 0xca037c06f0065 0xcfc019406980d2 0x6561128032831b) (w 0xca0cbc1cb0065 0x674019419b835a 0x68611a8032833b 0xca083c1070065)))))))) (q (q (q (q (q (q (q (w 0x564019415b82b6 0x5760ae803282b3 0x512019c1570065 0x5241c541458292) (w 0x5260a481b882af 0x420d2c10f1175 0x196446181a5001a 0x15120d2c65b0cae)) (q (w 0x67404641a785ca 0x1d920d4c377077e 0x2aa0d6c0eb01ba 0x43c1f040ab80d2) (w 0x67e0b78011033e 0x15e02b80df0259 0x37e2f585030021 0x8e40a181410661))) (q (q (w 0x6f404c412d809a 0x1964461800d0133 0x1a40aa41438cae 0x1a40ae41af835a) (w 0xcb4087849882bb 0x15bc5ec863c8363 0x22fc1e085af0cb2 0x2cc04481ea8367)) (q (w 0x2f4199815105de 0x1a8c3ce86850c8a 0x44443b87611392 0x6cc17c801d1176) (w 0x16bc32c80810782 0x5ec0b14081917e 0x58e10e81688113 0xfc2f7830d0011)))) (q (q (q (w 0x39607080e48013 0x59403e86391605 0x117c0728441013a 0x26004805f1076) (w 0x220bdc16500f9 0x98c46c400980ca 0x6d60b280108367 0x58e0b2807d02c5)) (q (w 0x5f40d141b78b86 0x68e0ec80110566 0x26f2004c1650012 0x6e62c682b504fa) (w 0x6e00d81750765 0x292004c00d0011 0x340db40c7818e 0x5d405241b78882))) (q (q (w 0x76c0db813b1606 0x110404e820d0c56 0x29613e8639001a 0xad40de82cf0c55) (w 0x6a09dc27d001a 0x107c0cf8b0305e2 0x18e413e8441013a 0x6e09d80a50c3e)) (q (w 0x27400d823f018d 0x6e05280870882 0x2124052c10f0021 0x31e2cd81650346) (w 0x8fa09dc10f0385 0x31e04e8441018e 0x54009813b0e95 0x2e103821d0016))))) (q (q (q (q (w 0x31e1978441018e 0x2e19784410015 0x1c1400d80d31175 0x9645998097110a) (w 0x168c2648011021e 0x8fc2cd81650012 0xd6404bc09d0882 0x2e06380430016)) (q (w 0x166c063c0a51269 0x1104197800b0ce2 0x1bea005c09d02ca 0x18600e80610782) (w 0x2c0b285a30992 0x3405288f28017 0x2102005c1650016 0x15bc142800d0346))) (q (q (w 0x24ba005c1650016 0x340058165014a 0xc7403281b28017 0xdac10e810f092e) (w 0x110400585c302f6 0x2842cf81b28017 0xb741fb83fb05e6 0x87400a80130c56)) (q (w 0x11042e185890376 0x4e00582b502ca 0x2124048801b1109 0x2c00484c90372) (w 0x4c497809d126a 0x56220836b040e 0x8041d281890085 0x22c0b980b71006)))) (q (q (q (w 0x25c424401b82ca 0x1e8c386801b034e 0x22ec32e83510c96 0x24d41b58207002a) (w 0x168c264809d0026 0xad40b280090882 0x2940b2807d0016 0x31a004c00d02ca)) (q (w 0x2e006809d02ca 0x18f2009c10f0041 0x88200ac66700be 0x19c22084350046) (w 0x5a405283e08037 0x19e00481808047 0x27a203ec0e105dd 0x102045c11d030a))) (q (q (w 0x1ec108404181aa 0xb5c09a407b81c2 0x17c14c884c8123 0x1b43d1870d00b2) (w 0x844002809b09ba 0x213204bc39d0676 0xcec04b83cd024e 0x8440488093114a)) (q (w 0x1ec1774097873a 0x24c45240a1820e 0x53205bc0910676 0x1a43d68155050a) (w 0x584080808d0116 0x784123872d01fa 0x28402f884d00c6 0x24404d807b079a)))))) (q (q (q (q (q (w 0x9ec05b8097128a 0x22e1ce82110626 0x1e8c0da870d0521 0x22940a2806d098a) (w 0x3f4049800d0176 0x17c031872d01b2 0x251404d81bf03c2 0x844189827b012e)) (q (w 0x24404584dd073a 0x4ac497408b800a 0x22c17780d90e5a 0xe74108831304f6) (w 0xaf418e80128117 0x2dec04681650266 0x17c031892f02c2 0x1b43d1870d042e))) (q (q (w 0x41c0f484dd114a 0x84404b89450116 0x24404d839d000a 0x1b61b4892e8027) (w 0x22e046824701dd 0x232009c6390025 0x2860c2809782c2 0xc4c08080570235)) (q (w 0x14c105803880af 0x24ba05bc3130d06 0x88c05080570956 0x18c03d84c1001a) (w 0x25a02bc84d073a 0x40a02dc31300b6 0x2441a8805f0136 0x4c031805b00ae)))) (q (q (q (w 0x248a02bc39d00f6 0x1ec189805700da 0x5444974057873a 0x26c31c80050206) (w 0x4c048835100be 0x15c142839d00f6 0x84202bc059109a 0x15e1ce80570c72)) (q (w 0x164426805f0479 0x1e8c386839d0422 0x251c26e834f0c8e 0x26c31c80050c66) (w 0x22fa002c01300ae 0x2222002c00500ca 0x562002c005003a 0x23403480a3169e))) (q (q (w 0x5f400f80a702c2 0x6c11c81228027 0x50409e839f049e 0x6e03481550066) (w 0x21da019c1050361 0x33202bc01d01ca 0x15c443e83c117b2 0x16e00285af003a)) (q (w 0x15c454d89690199 0xa9444c406d8b5e 0x554567806900da 0x2c41cd84c90f3a) (w 0x1b608385af0cba 0x1ee0e7831305dd 0x16c070810700da 0x43c20c405b800a))))) (q (q (q (q (w 0xf9c00e806d82f2 0x4f43ac409185e6 0x24402d409b825a 0x7c02b847f0232) (w 0x2341c688a08123 0x11641c48173021e 0x554567861700d2 0xe6c264879d0ef2)) (q (w 0xaac2b8865d0162 0x41c03d81070b5e 0x16c179809101c2 0x11fc02b801f0232) (w 0x2b4567405b800a 0x2a3443e88750782 0x197431f8093015e 0x2b3c04988748123))) (q (q (w 0x78c06687871302 0x142b8865d0122 0xf043ad80cc8123 0x15c400e887d0147) (w 0x5e40878130814f 0x1e1c4b984830992 0x244053854b019a 0x5940028571003e)) (q (w 0x29e0a888f28123 0x1405385710145 0x41c03d809101c2 0x232048c09101c2) (w 0x3c40fc80390156 0x840048173048e 0x24417982b5069a 0x15c00f805b02ca)))) (q (q (q (w 0x11fc08881188073 0x16e00283c113be 0x20dc16f80c50069 0xd63d7883d01b6) (w 0x4407882bf0025 0x28d403184c9001a 0x38404988390676 0x168c2d4810b006a)) (q (w 0x151c02d816503aa 0x267c4b989df041e 0xf0431e87910f0e 0x1431f88410ade) (w 0xe441e80570cba 0xbbc05b837e8027 0x41c070831300c6 0xe4009801f017e))) (q (q (w 0xcc0bc401380ae 0x4c0798639006b 0x1e1c4c080828027 0xac32e863d0073) (w 0x4e00280570026 0x2314015c633029d 0x277c03d896e80af 0x15c447e80150f0e)) (q (w 0x16e08380e1000a 0x3a03dc0851269 0x8405284590bd6 0x1ec02d400f821e) (w 0x3d40bc405b911e 0x904115863311ba 0x45c0cb81a10c9a 0x7c23f811900b6))))))) (q (q (q (q (q (q (w 0x7e00e801300ae 0x18e402dc631111d 0x21600680c68107 0x20c079800b003d) (w 0x2fa00fc013003a 0x7c041c8530c66 0x1cc00a401f8026 0x246002857101fe)) (q (w 0x2542051c63901e5 0x7c00988c50122 0x17ac05281788123 0x11fc08c802b01fe) (w 0x45c31980050ae2 0x29c01a80f2814f 0x2c00f80910c66 0x2e00980830026))) (q (q (w 0xc09681af0549 0x66c04b4003820e 0x13240018013833a 0x11fc31e8787179e) (w 0x21dc2d786590ae2 0x230c00e88770146 0x22ea00fc00b000a 0x6540d98bcb014a)) (q (w 0xa048c165031a 0x24423f8013034a 0x7c00e88770146 0xe015800b118a) (w 0x5740aa80ed0135 0x59c04680690336 0x2b3c43a804d071a 0x334009c7871302)))) (q (q (q (w 0x10c2b882a30b5e 0x3cc31c801d0cba 0x14005800300fe 0x1a64df888e803f) (w 0x3cc318801f003a 0x7e005800300fe 0x124419680b905ed 0x10c0ad8155004e)) (q (w 0x3dc0d889dc804f 0x5b410a80bd0e76 0x5b410a80270fe2 0x3343c886e50cba) (w 0x21f400285710fe2 0x9e02181650242 0x1cec07b81b102f1 0x6ac1f84091817a))) (q (q (w 0x2d545ae85b90a96 0x2bc3de8b67159e 0x56c0aa806f0136 0x21f402480270122) (w 0x3cc31880430242 0x1edc32e81650c12 0x1e1c4c087910e1a 0x1fc4066878f0db2)) (q (w 0x142b8807f003a 0xe3405783a4804f 0x5fc0ce819b011a 0x19740798631004e) (w 0x1fc06687910e1a 0x5e2013c0050ae2 0x1241f783db0276 0x66c045406f8ae2))))) (q (q (q (q (w 0x21f409082b5033a 0x168c2dc81ab00de 0x21d45678b5516ba 0x9c199804d16ce) (w 0x1e3c38689810db2 0x1edc06687910f0e 0x15c432e801d0fe2 0x1403f80f30086)) (q (w 0xc8c2ff81650c12 0x3cc318801f0c72 0xe005800300fe 0x47c32c80730c79) (w 0x15c40ef839b0ef2 0x119a00fc08f1186 0x1141f8871b0e6a 0x136c37286d9006e))) (q (q (w 0x1843b187611442 0x77c02483c10aa2 0x22ea013c5bb0ae2 0x9c45981bd046e) (w 0x59430480f3001a 0xc3fa801f031e 0x7e02b800b000a 0xa8c003807301fd)) (q (w 0x18e400e80050ae2 0xc01f800101e6 0x1a2013c01f0016 0x740008027013a) (w 0xc00f8137007e 0x214a001c00b000a 0x18e441b401f8c62 0x1fb4013c01d0152)))) (q (q (q (w 0x2ca001c00b0006 0xc22f805f01ca 0xde179809e8017 0xc005805f1075) (w 0x29403a83768007 0x4e2005c117021e 0x11653a81ff0406 0xf3a014c6590051)) (q (w 0x1164363802102fe 0x18f2010c2090196 0x8445982d90286 0x2ca429940218ae2) (w 0x32c363871f022a 0x82024c10f0092 0xad418d836f0012 0x22ec08780491166))) (q (q (w 0x5942b880291186 0x137406480291186 0x2f2c05240218ae2 0xddc1df81488093) (w 0x1240d9832f0112 0x43c0d8832d0796 0x1fd401080a28093 0x14001814f0bfa)) (q (w 0x8431988c48043 0xc740224021829e 0x8417c80b31176 0x15c41174021829e) (w 0x3cc022c35309ba 0x5bc46e404d800a 0x2c0528213067a 0xc74026801d111e)))))) (q (q (q (q (q (w 0x2e010800302f2 0x152026c2fb0465 0x13407984dd0ae2 0x17fc08b834b0cae) (w 0xc026800b022e 0xda005c0050042 0x2414a864102fe 0x6f404c862b0b46)) (q (w 0xa004c2b5001a 0x140798021008a 0x18cc04988aa806f 0x1b5c00740698672) (w 0xa4c1d181330e12 0x43c18e80690022 0x1415586670b6a 0x18cc0428118801f))) (q (q (w 0x840018037001e 0x52c342400f8016 0x49c47e83c10906 0x15b400a878712e6) (w 0x11403d8005008a 0x45c0b28005002e 0x3cc0108003001e 0xfc01083090016)) (q (w 0x2e01080f30002 0x2d540a3400f806a 0x2c31c800e8023 0xd4c0268788801f) (w 0x5940248178806f 0x16a01bc0370546 0x1431c8037003a 0x84005800f0006)))) (q (q (q (w 0x3e02f87888017 0x24420402186a6 0x197402f80548013 0xdc2b78008806f) (w 0x1402f80210502 0x2626e865d06a6 0x240b280210501 0xcc4244009800a)) (q (w 0x20ec001800901e6 0x2600580830016 0x3c14080491091 0x243f680a9000a) (w 0x2c41d800306a6 0x5943c48280801f 0x17c0028353001e 0x7c005883b0006))) (q (q (w 0x2c00487ed0152 0x9409688928007 0x260413b8009835a 0x53c083863d0f0e) (w 0xc00285690cb2 0x2704177400b81e6 0x85c0a7400f81c2 0xc005801f9186)) (q (w 0x8600682608017 0x2c012c04110ed 0x288c34288b28067 0x424089879d00ba) (w 0x27745d4800902c2 0x6b410d81a505ee 0x41c177800f017a 0x2c17c8033037e))))) (q (q (q (q (w 0x3cc0018229000a 0x142b480288013 0x35c079800909ba 0x2e00e88770006) (w 0x13740648abf0c85 0x1e64007c6590b5e 0xc07980090452 0x29240014009800a)) (q (w 0x9400480d68067 0x22ca004c0030016 0x159c2b7800d01ce 0x63c004400b82ca) (w 0x2f2c311400980ae 0x6340ca806711b2 0x24c06040258012 0xde31e87871302))) (q (q (w 0x196400285690012 0x58412e4041918a 0xd240f581c503ca 0x21dc45d810f0636) (w 0x22cc02082f9060a 0x2400186090102 0x10646280330fea 0x5dc24a81610351)) (q (w 0x794141800d0992 0x15bc00e806110ee 0xdba022c10f0b76 0x163415a831b004a) (w 0x22ec08780451166 0x23140048003000a 0x9607980411186 0x54c0b080470119)))) (q (q (q (w 0xbe4182887703d6 0x43c18d8349006e 0x15a404088b31176 0x9432b8165019e) (w 0x240018005118a 0xac01987f501e6 0xd240f54025831e 0x4fc459831b043e)) (q (w 0x43c0a982e50016 0x21dc00788c31176 0x3cc02b87f50096 0xcc0048003000a) (w 0x1f2004c18f004a 0x16401f400b820e 0x240798001001f 0xd431c80258006))) (q (q (w 0x1a019c03f004a 0x82009c0430026 0x168c2d780cf02ca 0x9400186390026) (w 0x2432e801d000a 0x1401c80068027 0x4c004865d003a 0x702009c0250c72)) (q (w 0x7400387871302 0x124442402186a6 0x43401080cf02ca 0xc0098639003a) (w 0x240198005004a 0xc31c888e8007 0x943188025003a 0x1374014400380ca))))))))) (q (q (q (q (q (q (w 0x1e1a004c30d0ae2 0x19ac2d7801503ae 0x3843b340138ada 0x91400d80dd01d6) (w 0x5608382a5025a 0x2e040e6401b88a6 0x236431384b90b46 0x22bc3df824d037a)) (q (w 0x23423b802d0ae2 0xe340b38005048e 0x224c1348017001a 0x5ac5b785af1166) (w 0x2f3c1e383c10186 0x277c4c08183041e 0x18f43c3802f12e6 0x1e40ab84dd029e))) (q (q (w 0xc07988c50cb6 0x8641d80050ae2 0x2f408284ab0201 0x288c4598ac71176) (w 0x2541a3879d096a 0x24c44940258cb6 0x1fd4010845f004a 0x1403c883b118a)) (q (w 0x5a010c0f30006 0x271a00dc0190036 0x38417781e1016e 0x494199835304f6) (w 0xbc1e0801b1132 0x4a409b831300c6 0x15c431e87871302 0x6e00c80130cd2)))) (q (q (q (w 0x1fcc09283530029 0x4dc09480170036 0x1e1c4c080190026 0x4e33485710c7a) (w 0x139c02980d10d05 0x22aa00ac313039e 0x54005809316f6 0x18f43c886e50e1a)) (q (w 0x2e18986690ae2 0xa8404985590745 0x1c3400980f90016 0x19a42b8863d0f22) (w 0x3cc00180050032 0x8ec420400b8042 0xcec08188490ade 0x4e33180931072))) (q (q (w 0x1400588530fda 0x17c01080f30006 0xd4c02a400b8042 0x134c0318097030a) (w 0x24c3f940158cc6 0x1e1c4c08129002a 0x198c03585710c7a 0x64001401581e6)) (q (w 0x22ac5bd80a0802f 0x1c3407c80630126 0x19a42b8863d0f22 0xc0028015002e) (w 0x8402f80210016 0x1fb402f80128017 0x3cc005883b10a6 0x22ea005c003000a))))) (q (q (q (q (w 0x53c18980e906d2 0x21f2009c00b0fea 0x5625f888504fe 0x24545aa86e7028d) (w 0x2bc1548a5b1792 0x1e1c38689810126 0x21e43db80150f22 0xc3318005003a)) (q (w 0x4c005815f009a 0x4c31c800a8027 0x3a418980fa8027 0x2c009880d0bfe) (w 0x2e0058639017e 0x83c01d818700ed 0x1a9406489f30012 0x26040b589730f22))) (q (q (w 0x1e3c3ab852b0f0e 0x13640c585710c7a 0x2cc43b80a30cb6 0xc4578079148a) (w 0x26002800b021a 0x296c5e48b5d0021 0x24c0578b67122a 0x2604386801d10f2)) (q (w 0x1e4435280310f0e 0x64c33185710c7a 0xc0028639060e 0x2c004800101e6) (w 0x223c00089be8013 0x2400588c5003a 0xac004c00b004e 0x24319847f002e)))) (q (q (q (w 0x2c31880f28017 0x18c400c40098012 0x1f6406f860e8017 0x94445d401188ba) (w 0x7c009c0811166 0x23140c7800901e6 0x3e0078008802b 0x92c0f281c5009d)) (q (w 0xa9405a801110fa 0x1b5c567887502ce 0x1e3c3c689810eae 0xe3c31c80070f0e) (w 0x18242d7830b0ad2 0x3cc0c9801d0012 0x198c002800f0002 0x5c2003c0150006))) (q (q (w 0x33c0ec800d03ca 0x1e00480070023 0x7444780010145 0x60078007002a) (w 0x18cc00540078056 0x600380010006 0x3ca003c0590011 0x7443b86390026)) (q (w 0x1fc2007c009118a 0xfa009c0e309fe 0x18e4097401580e2 0x3c00e8013002a) (w 0x40018569000e 0x60048011000a 0x431980030016 0x603280010056)))))) (q (q (q (w 0x18dc00040038c6a 0x1e3178000800b 0x2004c3a70001 0xf4000400b810e) (w 0x3e0f888768003 0x4600681650045 0xad4004800102c5 0x3400581650022)) (q (w 0x3cc00e800e8003 0x1b2004c00300ca 0xc03583e70332 0x28a40c887908017) (w 0x24c36d400d8cba 0x20dc005887d001a 0x1ac0008a2d00a2 0x223c43b80590006))) (w 0x140048065003a 0xe 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h60 h91 h95 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,(R u1 Z5 1),(R u1 Z5 1)⟩,Z904,Z1870,Z2855⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),Z2135,(R Z3311 u124 124)⟩,⟨⟨(R u91 Z525 91),Z4114,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1408,Z2381,Z3596⟩,⟨Z764,(R u95 Z1583 95),Z2677,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3969,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z952 91),(R u101 (R Z1904 u69 69) 101),Z2899⟩,⟨⟨(R u71 Z366 71),(R Z4057 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1193,Z2250,Z3335⟩,⟨⟨Z591,Z4133,Z591,Z591⟩,Z1437,Z2449,Z3656⟩,⟨Z791,Z1622,(R (R Z2748 u113 113) u125 125),Z3878⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,Z1018,(R u101 Z1939 101),Z3178⟩,⟨⟨Z444,(R Z4074 u51 51),Z444,Z444⟩,Z1221,(R u101 Z2304 101),Z3412⟩,⟨⟨Z635,(R Z4152 u63 63),Z635,Z635⟩,Z1507,Z2487,Z3713⟩,⟨(R u1 Z817 1),Z1726,Z2778,Z3910⟩⟩,⟨⟨⟨Z189,Z4005,Z189,Z189⟩,(R Z1075 u69 69),Z2031,Z3279⟩,⟨⟨Z478,(R Z4094 u51 51),Z478,Z478⟩,(R (R Z1311 u25 25) u58 58),Z2356,Z3509⟩,⟨Z704,Z1537,(R (R Z2644 u113 113) u123 123),Z3782⟩,⟨Z878,Z1813,Z2801,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3955 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,(R u37 Z1880 37),Z2859⟩,⟨⟨(R u71 Z328 71),Z4028,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3316 u124 124)⟩,⟨⟨(R u91 Z538 91),Z4118,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u60 Z1412 60),Z2409,Z3617⟩,⟨Z770,(R u95 Z1588 95),Z2685,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3973,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u37 Z1910 37),Z2909⟩,⟨⟨(R u71 Z370 71),Z4061,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1199,Z2256,Z3352⟩,⟨⟨Z596,Z4138,Z596,Z596⟩,(R (R Z1471 u31 31) u61 61),(R Z2460 u44 44),Z3665⟩,⟨Z797,(R Z1631 u31 31),Z2758,Z3896⟩⟩,⟨⟨⟨Z161,(R Z3991 u43 43),Z161,Z161⟩,Z1022,(R u37 (R u7 Z1962 7) 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z453,Z4079,Z453,Z453⟩,Z1225,Z2329,Z3434⟩,⟨⟨Z652,(R Z4157 u63 63),Z652,Z652⟩,Z1511,Z2557,Z3746⟩,⟨(R u65 Z843 65),Z1735,Z2786,Z3919⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,Z1098,Z2048,(R u60 Z3283 60)⟩,⟨⟨Z482,Z4100,Z482,Z482⟩,(R u122 Z1330 122),Z2365,Z3534⟩,⟨(R u7 Z716 7),Z1541,(R u60 Z2658 60),Z3810⟩,⟨Z884,Z1834,Z2805,(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z914,(R u101 Z1889 101),Z2881⟩,⟨⟨(R u7 Z341 7),(R Z4033 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),(R Z2165 u105 105),Z3321⟩,⟨⟨Z557,(R Z4123 u51 51),Z557,Z557⟩,(R u91 Z1422 91),Z2418,Z3632⟩,⟨Z776,(R u95 (R u91 Z1592 91) 95),Z2700,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z989,(R u37 Z1915 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1206,Z2264,Z3380⟩,⟨⟨Z605,(R (R Z4142 u43 43) u51 51),Z605,Z605⟩,(R (R Z1498 u89 89) u125 125),Z2466,Z3689⟩,⟨Z801,(R u95 Z1642 95),Z2765,Z3900⟩⟩,⟨⟨⟨Z178,Z3995,Z178,Z178⟩,Z1034,(R u101 (R u71 Z1988 71) 101),(R u95 Z3247 95)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,Z1229,Z2340,Z3469⟩,⟨⟨Z689,Z4163,Z689,Z689⟩,Z1515,(R Z2564 u49 49),Z3756⟩,⟨Z865,Z1754,Z2792,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,Z1123,Z2053,Z3294⟩,⟨⟨Z488,Z4105,Z488,Z488⟩,(R u95 (R u91 Z1372 91) 95),Z2369,Z3563⟩,⟨(R u95 (R u71 Z739 71) 95),Z1545,(R u60 Z2662 60),Z3823⟩,⟨Z892,(R Z1844 u44 44),Z2833,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z943 u27 27) u51 51),(R u101 Z1895 101),Z2887⟩,⟨⟨(R u71 Z361 71),Z4053,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1184,(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨⟨(R Z572 u44 44),Z4129,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u91 Z1428 91),Z2432,Z3644⟩,⟨Z785,(R u95 (R u91 Z1598 91) 95),(R (R Z2722 u49 49) u61 61),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z996,(R u101 Z1935 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u65 Z424 65),Z4070,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1215,Z2276,Z3386⟩,⟨⟨Z626,Z4147,Z626,Z626⟩,Z1503,Z2483,Z3696⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),Z2770,Z3904⟩⟩,⟨⟨⟨Z184,Z4001,Z184,Z184⟩,Z1050,Z2011,(R u60 Z3275 60)⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,Z1302,Z2345,Z3483⟩,⟨Z700,Z1520,(R Z2590 u113 113),Z3763⟩,⟨Z873,Z1763,Z2797,Z3928⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,Z2057,Z3304⟩,⟨⟨Z494,(R Z4109 u51 51),Z494,Z494⟩,Z1394,Z2375,Z3569⟩,⟨(R u95 (R u71 Z748 71) 95),Z1551,Z2666,Z3828⟩,⟨Z899,Z1866,Z2841,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3952 u43 43),(R u1 Z10 1),(R u1 Z10 1)⟩,Z905,(R u37 Z1873 37),Z2856⟩,⟨⟨(R u71 Z320 71),Z4025,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3312 u124 124)⟩,⟨⟨Z526,Z4115,Z526,Z526⟩,(R u60 Z1409 60),Z2382,Z3613⟩,⟨Z765,(R u95 (R u91 Z1584 91) 95),Z2679,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z958 91),(R u37 Z1906 37),Z2906⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1194,Z2251,Z3337⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,(R Z1446 u124 124),Z2450,Z3658⟩,⟨Z794,(R Z1628 u31 31),Z2753,Z3879⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,Z1019,(R u101 Z1940 101),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z447,Z4075,Z447,Z447⟩,Z1222,(R u101 Z2311 101),Z3425⟩,⟨⟨(R Z647 u69 69),(R Z4153 u51 51),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1508,Z2541,Z3715⟩,⟨(R u1 Z823 1),Z1728,Z2780,Z3913⟩⟩,⟨⟨⟨Z190,Z4006,Z190,Z190⟩,Z1076,Z2033,Z3280⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,(R (R Z1312 u25 25) u58 58),Z2358,Z3512⟩,⟨Z705,Z1538,(R Z2645 u123 123),Z3783⟩,⟨Z879,Z1814,Z2802,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,(R u37 Z1883 37),Z2869⟩,⟨⟨(R u71 Z330 71),(R Z4029 u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u95 (R u71 Z1163 71) 95),(R (R Z2142 u41 41) u58 58),Z3317⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,(R u60 Z1413 60),Z2411,Z3618⟩,⟨Z771,(R u95 Z1589 95),Z2686,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3974,(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,(R u37 Z1911 37),Z2910⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,Z1200,Z2258,Z3353⟩,⟨⟨Z597,(R Z4139 u63 63),Z597,Z597⟩,(R (R Z1472 u25 25) u61 61),(R Z2461 u44 44),Z3666⟩,⟨Z798,Z1632,Z2760,Z3897⟩⟩,⟨⟨⟨Z162,Z3992,Z162,Z162⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R Z3184 u58 58)⟩,⟨⟨Z454,Z4082,Z454,Z454⟩,Z1226,Z2330,Z3437⟩,⟨⟨Z671,(R Z4158 u51 51),Z671,Z671⟩,Z1512,Z2560,Z3750⟩,⟨(R u65 Z849 65),Z1749,Z2788,Z3921⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,Z1102,Z2049,Z3284⟩,⟨⟨Z483,(R Z4101 u63 63),Z483,Z483⟩,(R u122 Z1332 122),Z2366,Z3545⟩,⟨(R u7 Z720 7),Z1542,Z2659,Z3813⟩,⟨Z885,(R Z1839 u44 44),Z2806,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z915,(R u101 Z1890 101),Z2882⟩,⟨⟨(R u7 Z342 7),Z4050,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u95 (R u71 Z1175 71) 95),Z2201,Z3322⟩,⟨⟨(R Z569 u44 44),Z4124,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u91 Z1423 91),Z2420,Z3633⟩,⟨Z777,(R u95 Z1594 95),(R u37 Z2703 37),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3979 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z992,(R u101 Z1932 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4067,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1209,Z2267,Z3382⟩,⟨⟨Z609,(R Z4143 u43 43),Z609,Z609⟩,Z1500,Z2473,Z3690⟩,⟨Z802,Z1658,Z2766,Z3901⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,Z1038,(R u101 (R u71 Z1997 71) 101),(R u95 Z3257 95)⟩,⟨⟨Z460,(R Z4087 u43 43),Z460,Z460⟩,Z1232,Z2341,Z3470⟩,⟨⟨Z696,(R Z4164 u63 63),Z696,Z696⟩,Z1516,(R (R Z2565 u49 49) u58 58),Z3759⟩,⟨Z866,Z1759,Z2793,Z3925⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4016 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1124,Z2054,Z3298⟩,⟨⟨Z490,(R Z4106 u43 43),Z490,Z490⟩,(R u95 (R u91 Z1373 91) 95),Z2370,Z3564⟩,⟨(R u71 Z740 71),Z1546,Z2663,Z3824⟩,⟨Z894,Z1845,Z2834,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z945 91),(R u101 Z1898 101),Z2896⟩,⟨⟨(R u71 Z362 71),Z4054,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨⟨Z574,(R Z4130 u63 63),Z574,Z574⟩,Z1431,Z2435,Z3645⟩,⟨Z787,(R u95 Z1603 95),(R u101 Z2729 101),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3984,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R u101 Z1936 101),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4071 u43 43),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1217,(R u37 Z2278 37),Z3388⟩,⟨⟨Z629,(R Z4148 u51 51),Z629,Z629⟩,Z1504,Z2484,Z3708⟩,⟨Z809,(R u101 (R u65 Z1698 65) 101),Z2771,Z3907⟩⟩,⟨⟨⟨Z185,Z4002,Z185,Z185⟩,Z1054,Z2025,(R u60 Z3276 60)⟩,⟨⟨Z470,Z4091,Z470,Z470⟩,Z1305,Z2346,Z3491⟩,⟨Z701,Z1531,Z2626,Z3776⟩,⟨Z875,Z1765,Z2798,(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,Z2058,Z3305⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4110,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1405,Z2376,Z3570⟩,⟨(R u71 Z749 71),(R u95 (R u91 Z1580 91) 95),(R u60 Z2667 60),Z3829⟩,⟨Z901,Z1867,Z2843,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u37 Z1875 37),Z2857⟩,⟨⟨(R u71 Z321 71),(R Z4026 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R (R Z2139 u41 41) u44 44),(R Z3313 u124 124)⟩,⟨⟨(R u91 Z529 91),(R Z4116 u43 43),(R u91 Z529 91),(R u91 Z529 91)⟩,(R u60 Z1410 60),Z2386,Z3615⟩,⟨Z768,(R u95 (R u91 Z1585 91) 95),Z2680,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z961 91),(R u37 Z1907 37),Z2907⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1195,Z2253,Z3339⟩,⟨⟨Z594,(R Z4135 u51 51),Z594,Z594⟩,(R (R (R Z1469 u25 25) u31 31) u61 61),(R Z2456 u44 44),Z3661⟩,⟨Z795,(R Z1629 u31 31),Z2754,Z3881⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,Z1020,Z1957,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z450,Z4077,Z450,Z450⟩,Z1223,(R u101 Z2317 101),Z3427⟩,⟨⟨(R Z649 u69 69),Z4154,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1509,Z2553,Z3735⟩,⟨(R (R Z833 u25 25) u49 49),Z1729,Z2781,Z3915⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4008,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1083,Z2034,(R u60 Z3281 60)⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,(R (R Z1313 u25 25) u58 58),Z2359,Z3515⟩,⟨(R u7 Z707 7),Z1539,(R (R Z2646 u113 113) u123 123),Z3801⟩,⟨Z880,Z1817,Z2803,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z910,(R u37 Z1885 37),Z2875⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4030,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u95 (R u71 Z1169 71) 95),(R u122 Z2159 122),Z3318⟩,⟨⟨Z546,Z4121,Z546,Z546⟩,(R u60 Z1414 60),Z2414,Z3619⟩,⟨Z774,(R u95 (R u91 Z1590 91) 95),Z2692,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3975 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u37 Z1912 37),Z2911⟩,⟨⟨Z387,(R Z4064 u63 63),Z387,Z387⟩,Z1201,Z2260,Z3359⟩,⟨⟨Z598,(R Z4140 u43 43),Z598,Z598⟩,(R (R (R Z1473 u25 25) u31 31) u61 61),Z2463,Z3668⟩,⟨Z799,(R u95 Z1639 95),Z2762,Z3898⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R Z3208 u125 125)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,Z1227,Z2332,Z3439⟩,⟨⟨Z685,(R Z4160 u51 51),Z685,Z685⟩,Z1513,(R (R Z2562 u49 49) u58 58),Z3752⟩,⟨(R (R Z859 u89 89) u113 113),Z1750,Z2790,Z3922⟩⟩,⟨⟨⟨Z289,(R Z4012 u51 51),Z289,Z289⟩,Z1115,Z2051,Z3292⟩,⟨⟨Z484,(R Z4102 u63 63),Z484,Z484⟩,(R u122 Z1334 122),Z2367,Z3550⟩,⟨(R u7 Z723 7),Z1543,Z2660,Z3816⟩,⟨Z889,(R Z1842 u44 44),Z2810,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3962,(R u65 Z33 65),(R u65 Z33 65)⟩,Z917,(R u101 Z1891 101),Z2884⟩,⟨⟨(R u7 Z343 7),Z4051,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,Z2205,Z3324⟩,⟨⟨(R Z570 u44 44),Z4125,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u91 Z1425 91),Z2424,Z3635⟩,⟨Z778,(R u95 Z1595 95),(R u37 Z2710 37),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z994,(R u101 Z1933 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,(R Z2273 u124 124),Z3384⟩,⟨⟨Z618,(R Z4145 u43 43),Z618,Z618⟩,Z1501,Z2475,Z3691⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),Z2767,Z3902⟩⟩,⟨⟨⟨Z180,(R Z3998 u63 63),Z180,Z180⟩,Z1041,(R u101 (R u71 Z1999 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z462,(R Z4088 u43 43),Z462,Z462⟩,Z1233,Z2342,Z3475⟩,⟨⟨Z698,(R Z4167 u63 63),Z698,Z698⟩,Z1518,(R Z2567 u58 58),Z3760⟩,⟨Z868,Z1761,Z2794,Z3926⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1125,Z2055,Z3299⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R u95 (R u91 Z1384 91) 95),Z2371,Z3566⟩,⟨(R u71 Z742 71),Z1549,(R u60 Z2664 60),Z3825⟩,⟨Z895,Z1848,Z2837,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,Z947,(R u101 Z1899 101),Z2897⟩,⟨⟨(R u71 Z364 71),Z4055,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1189,(R Z2221 u123 123),Z3331⟩,⟨⟨Z579,(R Z4131 u63 63),Z579,Z579⟩,Z1432,Z2439,Z3651⟩,⟨Z788,Z1606,(R u101 Z2736 101),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1008,(R u101 Z1937 101),(R u60 (R (R Z3078 u44 44) u58 58) 60)⟩,⟨⟨Z440,Z4072,Z440,Z440⟩,Z1219,(R u37 Z2285 37),Z3390⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,Z1505,Z2485,Z3710⟩,⟨Z811,Z1712,Z2776,Z3908⟩⟩,⟨⟨⟨Z186,Z4003,Z186,Z186⟩,Z1056,Z2028,(R u60 Z3277 60)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R Z1309 u25 25),Z2348,Z3495⟩,⟨Z702,Z1534,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z876,(R (R Z1791 u43 43) u51 51),Z2799,(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4022,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2059,Z3306⟩,⟨⟨(R u91 Z522 91),Z4112,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1406,Z2378,Z3589⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1581 95),Z2674,Z3830⟩,⟨Z902,Z1868,Z2845,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,(R u37 Z1879 37),Z2858⟩,⟨⟨(R u71 Z327 71),Z4027,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3315 u124 124)⟩,⟨⟨(R u91 Z535 91),(R Z4117 u43 43),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1411,(R (R Z2408 u43 43) u63 63),Z3616⟩,⟨Z769,(R u95 (R u91 Z1586 91) 95),Z2683,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3972 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,(R u37 Z1908 37),Z2908⟩,⟨⟨(R u71 Z369 71),(R Z4060 u51 51),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1197,Z2254,Z3351⟩,⟨⟨Z595,Z4136,Z595,Z595⟩,(R (R (R Z1470 u25 25) u31 31) u61 61),(R Z2458 u44 44),Z3663⟩,⟨Z796,(R Z1630 u31 31),Z2755,Z3895⟩⟩,⟨⟨⟨Z160,Z3990,Z160,Z160⟩,Z1021,Z1958,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z452,(R Z4078 u63 63),Z452,Z452⟩,Z1224,(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨⟨(R Z651 u69 69),Z4156,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1510,Z2554,Z3745⟩,⟨(R u65 Z840 65),Z1732,Z2783,Z3916⟩⟩,⟨⟨⟨Z285,(R Z4009 u43 43),Z285,Z285⟩,Z1097,Z2035,(R u60 Z3282 60)⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,(R Z1314 u58 58),Z2362,Z3525⟩,⟨(R u7 Z710 7),Z1540,Z2647,Z3806⟩,⟨Z882,Z1818,Z2804,(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z913,(R u37 (R Z1888 u5 5) 37),Z2880⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,(R u95 (R u71 Z1172 71) 95),Z2161,Z3319⟩,⟨⟨Z551,(R Z4122 u51 51),Z551,Z551⟩,(R u91 Z1421 91),Z2415,Z3620⟩,⟨Z775,(R u95 (R u91 Z1591 91) 95),(R Z2699 u124 124),Z3863⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,Z983,(R u37 Z1913 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z392 1),Z4065,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1202,Z2262,Z3372⟩,⟨⟨Z599,(R Z4141 u43 43),Z599,Z599⟩,(R u95 Z1487 95),Z2465,Z3670⟩,⟨Z800,(R u95 Z1641 95),Z2764,Z3899⟩⟩,⟨⟨⟨Z164,(R Z3994 u51 51),Z164,Z164⟩,Z1032,(R u37 (R u7 Z1974 7) 37),(R u95 Z3246 95)⟩,⟨⟨Z456,Z4085,Z456,Z456⟩,Z1228,Z2335,Z3449⟩,⟨⟨Z687,(R (R Z4161 u51 51) u63 63),Z687,Z687⟩,Z1514,(R (R Z2563 u49 49) u58 58),Z3754⟩,⟨Z864,Z1753,Z2791,(R Z3923 u43 43)⟩⟩,⟨⟨⟨Z290,Z4013,Z290,Z290⟩,Z1122,Z2052,Z3293⟩,⟨⟨Z485,Z4103,Z485,Z485⟩,(R Z1335 u89 89),Z2368,Z3551⟩,⟨(R u71 Z733 71),Z1544,(R u60 Z2661 60),Z3820⟩,⟨Z891,(R Z1843 u44 44),(R (R Z2832 u51 51) u63 63),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z918,(R u101 Z1892 101),Z2885⟩,⟨⟨(R u7 Z344 7),Z4052,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1183,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨⟨(R Z571 u44 44),Z4128,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u91 Z1426 91),Z2427,Z3641⟩,⟨Z782,(R u95 (R u91 Z1597 91) 95),(R u37 Z2716 37),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z995,(R u101 Z1934 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z418 65),Z4069,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1213,(R Z2275 u124 124),Z3385⟩,⟨⟨(R Z621 u5 5),(R (R Z4146 u43 43) u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1502,Z2482,Z3694⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),Z2768,Z3903⟩⟩,⟨⟨⟨Z182,Z3999,Z182,Z182⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z3264⟩,⟨⟨Z467,Z4089,Z467,Z467⟩,Z1288,Z2343,Z3477⟩,⟨Z699,Z1519,(R u122 Z2578 122),Z3762⟩,⟨Z871,Z1762,Z2795,Z3927⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1126,Z2056,Z3300⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2373,Z3568⟩,⟨(R u95 (R u71 Z745 71) 95),Z1550,(R u60 Z2665 60),Z3827⟩,⟨Z897,Z1865,Z2839,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3968,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z948 91),(R u101 Z1901 101),Z2898⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3333⟩,⟨⟨Z584,(R Z4132 u43 43),Z584,Z584⟩,Z1434,Z2444,Z3653⟩,⟨Z790,Z1620,(R u101 Z2742 101),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,(R u101 Z1938 101),Z3158⟩,⟨⟨Z443,Z4073,Z443,Z443⟩,Z1220,(R (R Z2299 u41 41) u61 61),Z3403⟩,⟨⟨Z632,Z4151,Z632,Z632⟩,Z1506,Z2486,Z3712⟩,⟨(R u1 Z814 1),Z1724,Z2777,Z3909⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,Z1058,Z2029,Z3278⟩,⟨⟨Z477,(R Z4093 u51 51),Z477,Z477⟩,(R (R Z1310 u25 25) u58 58),Z2353,Z3506⟩,⟨Z703,Z1535,(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z877,Z1799,Z2800,Z3931⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4023,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),Z2117,Z3310⟩,⟨⟨Z523,(R Z4113 u63 63),Z523,Z523⟩,(R u60 Z1407 60),Z2380,Z3591⟩,⟨Z758,(R u95 Z1582 95),Z2676,Z3831⟩,⟨Z903,Z1869,Z2850,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
