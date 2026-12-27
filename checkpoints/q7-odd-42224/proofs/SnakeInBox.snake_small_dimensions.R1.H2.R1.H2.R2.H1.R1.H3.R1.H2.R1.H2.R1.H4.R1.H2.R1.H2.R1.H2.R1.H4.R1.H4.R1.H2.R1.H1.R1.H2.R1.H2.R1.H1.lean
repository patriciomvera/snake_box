import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s1569687 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4228325415) (lf 130307497435301) (lf 3457383)) (node (lf 86321931657363) (lf 105565935485086) (lf 1957999) (lf 1966192)) (node (lf 35736342749213) (lf 15906611405) (lf 1153060608667254972) (lf 35736342749213)) (node (lf 32438747504683) (lf 14967087323) (lf 3195179) (lf 32438747504683))) (node (node (lf 40133852209157) (lf 12416524441) (lf 7047028777) (lf 3375485)) (node (lf 31338296188949) (lf 9445602263833815416992) (lf 62129722499121) (lf 31338296188949)) (node (lf 106113677893785) (lf 1080978823225868432) (lf 70926889525345) (lf 106113677893785)) (node (lf 8707709974640019669132) (lf 139103053766813) (lf 3326269) (lf 8707709974640019669132))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 7449976939) (lf 105563317338136)) (node (lf 102815008792731) (lf 125908377182341) (lf 958547) (lf 102815008792731)) (node (lf 55528357404707) (lf 120960776315076) (lf 3252619) (lf 55528357404707)) (node (lf 35737416622121) (lf 778331) (lf 3195211) (lf 35737416622121))) (node (node (lf 10805715081) (lf 864795044787617948) (lf 132507057873125) (lf 105564391079976)) (node (lf 8117414157133615939724) (lf 1044953874766045320) (lf 140753059381432) (lf 8117414157133615939724)) (node (lf 11678318759) (lf 6510288921) (lf 3326223) (lf 11678318759)) (node (lf 106114751766697) (lf 9445746397716005191840) (lf 3490135) (lf 106114751766697)))) (node (node (node (lf 10872832132) (lf 1396149973103820838) (lf 129757741613220) (lf 3285391)) (node (lf 117108525703317) (lf 35738222010417) (lf 7584210991) (lf 116561655005256)) (node (lf 53328528777241) (lf 62128917192781) (lf 1720445434587889758) (lf 53328528777241)) (node (lf 102815948431523) (lf 68725718605909) (lf 3309873) (lf 102815948431523))) (node (node (lf 9740205152083120300036) (lf 94905178124558541550665754) (lf 62129453998121) (lf 3473789)) (node (lf 84628054252200188107210760) (lf 55531042054213) (lf 111225898279995991998988336) (lf 84628054252200188107210760)) (node (lf 106113677861009) (lf 5704933395) (lf 17249050849) (lf 106113677861009)) (node (lf 7449468971) (lf 139103322218701) (lf 3440961) (lf 7449468971))) (node (node (lf 148437157003280) (lf 68723839311901) (lf 15906726059) (lf 125354526933016)) (node (lf 33537319477269) (lf 598087) (lf 1007667) (lf 33537319477269)) (node (lf 95119098552483) (lf 120960574849172) (lf 3350935) (lf 95119098552483)) (node (lf 62125695672361) (lf 1843297) (lf 3178833) (lf 62125695672361))) (node (node (lf 14027071633) (lf 4362592315) (lf 130307900350637) (lf 125355600674856)) (node (lf 6375612447) (lf 15705260236) (lf 1007723) (lf 6375612447)) (node (lf 89464347826477860678582308) (lf 48933972287513) (lf 3490073) (lf 89464347826477860678582308)) (node (lf 132504104607917) (lf 7181475939) (lf 3408225) (lf 132504104607917)))) (node (node (node (lf 10000343173) (lf 1396149972701069334) (lf 1612345847780524070) (lf 3482023)) (node (lf 2080579607) (lf 96718788228421268288241696) (lf 16108085482) (lf 123159530176596)) (node (lf 53328528744465) (lf 12396644407632368042000) (lf 1720442135247568958) (lf 53328528744465)) (node (lf 33538393350181) (lf 68725987057693) (lf 3473719) (lf 33538393350181))) (node (node (lf 92919001391241) (lf 104466222637210) (lf 15638241481) (lf 3383707)) (node (lf 101715631349897) (lf 55531042021381) (lf 132507057856689) (lf 101715631349897)) (node (lf 8265006124671624741008) (lf 51132995624981) (lf 17248952545) (lf 8265006124671624741008)) (node (lf 16040468655) (lf 121510330736797) (lf 3547567) (lf 16040468655))) (node (node (lf 11678236816) (lf 139101174472891) (lf 68727060930667) (lf 1277980)) (node (lf 88521223397525) (lf 99135754527527676485877828) (lf 13651140117477859147826) (lf 88521223397525)) (node (lf 125905424130181) (lf 1540282755513466902) (lf 3547567) (lf 125905424130181)) (node (lf 62125695639569) (lf 106390194929471083827036192) (lf 3391829) (lf 62125695639569))) (node (node (lf 10134659219) (lf 4228341791) (lf 132507057823917) (lf 102266124582956)) (node (lf 10805829783) (lf 5167947789) (lf 68726792364093) (lf 10805829783)) (node (lf 101716168335497) (lf 123709622493337) (lf 3522845) (lf 101716168335497)) (node (lf 132503030800529) (lf 1876069) (lf 3539297) (lf 132503030800529)))) (node (node (node (lf 13221666949) (lf 3825541145) (lf 7047258185) (lf 3252619)) (node (lf 10604437650) (lf 9445602264933595545776) (lf 62129856946257) (lf 131956428636256)) (node (lf 106113677910173) (lf 123709085524113) (lf 8658067521) (lf 106113677910173)) (node (lf 130303739076749) (lf 139103322218715) (lf 3506491) (lf 130303739076749))) (node (node (lf 756688309946753156) (lf 35738222026797) (lf 16175145129) (lf 3506559)) (node (lf 7969822190145161560200) (lf 125908377215173) (lf 9445818464106941382832) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 102762974726248130400632852) (lf 1157563658807279808) (lf 11208532131)) (node (lf 16040452263) (lf 6510338139) (lf 3457353) (lf 16040452263))) (node (node (lf 3288604689) (lf 106115557073053) (lf 68727060930637) (lf 123155772080156)) (node (lf 103914654638229) (lf 119311039013001) (lf 2105561) (lf 103914654638229)) (node (lf 3154452519) (lf 6510288981) (lf 3162383) (lf 3154452519)) (node (lf 97318524526761) (lf 141302345474257) (lf 3359063) (lf 97318524526761))) (node (node (lf 46731190509587) (lf 516143) (lf 139104127590573) (lf 1638472)) (node (lf 12819095707) (lf 15906513101) (lf 139104127525053) (lf 12819095707)) (node (lf 8560081976655523119240) (lf 15101272265) (lf 3408169) (lf 8560081976655523119240)) (node (lf 417827) (lf 107598382910851810972958756) (lf 3506533) (lf 417827))))) (node (node (node (node (lf 1204357) (lf 4228325399) (lf 129757943210180) (lf 3506535)) (node (lf 117108257235091) (lf 105015844126878) (lf 7584211051) (lf 2064508)) (node (lf 35736342749209) (lf 14832738445) (lf 139104060407996) (lf 35736342749209)) (node (lf 32438613270563) (lf 122060556427418) (lf 3260715) (lf 32438613270563))) (node (node (lf 22541666230281) (lf 105565532782744) (lf 62129454227529) (lf 3391869)) (node (lf 84628054144109948558278664) (lf 1613893) (lf 62129454063665) (lf 84628054144109948558278664)) (node (lf 123705863938201) (lf 1080987069898653840) (lf 70926889525313) (lf 123705863938201)) (node (lf 8707709976289488437388) (lf 123709890928845) (lf 3350935) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 68723570860061) (lf 7315742763) (lf 109961363914776)) (node (lf 102814874558611) (lf 954875284611965060) (lf 958515) (lf 102814874558611)) (node (lf 55528357437477) (lf 990910679573102740) (lf 3285391) (lf 55528357437477)) (node (lf 62125695688745) (lf 6376087583) (lf 3244363) (lf 62125695688745))) (node (node (lf 11879456905) (lf 1564735) (lf 139104396091627) (lf 109962437656616)) (node (lf 8117414155484147122316) (lf 876635) (lf 1024123) (lf 8117414155484147122316)) (node (lf 11678310562) (lf 5973286937) (lf 3375385) (lf 11678310562)) (node (lf 97318390276241) (lf 9445746397715736690848) (lf 3539287) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 1396149973103820822) (lf 1062977070777794724) (lf 3375473)) (node (lf 117108257235077) (lf 70922862469153) (lf 909419) (lf 123158724870216)) (node (lf 35736342732817) (lf 62128917192777) (lf 1720445434587889726) (lf 35736342732817)) (node (lf 129204227498147) (lf 53332555767885) (lf 3359031) (lf 129204227498147))) (node (node (lf 92919001325701) (lf 94905178124557991190806554) (lf 16175145189) (lf 3506557)) (node (lf 84628054252200188107194376) (lf 46734143692805) (lf 111225898279995991730552880) (lf 84628054252200188107194376)) (node (lf 123708011454617) (lf 745555) (lf 17249050817) (lf 123708011454617)) (node (lf 7449600047) (lf 123709890863261) (lf 3473729) (lf 7449600047))) (node (node (lf 1302673) (lf 11658900734477227884572) (lf 130857723322538) (lf 131951596797976)) (node (lf 51131384569877) (lf 1646665) (lf 811091) (lf 51131384569877)) (node (lf 125905424130211) (lf 990910679573102740) (lf 3449251) (lf 125905424130211)) (node (lf 62126769446957) (lf 53332690051153) (lf 3211601) (lf 62126769446957))) (node (node (lf 14027202705) (lf 532543) (lf 139104127639725) (lf 131952670539816)) (node (lf 4228112411) (lf 5436448837) (lf 1007707) (lf 4228112411)) (node (lf 89464347826474012186542088) (lf 53332287234073) (lf 3522841) (lf 89464347826474012186542088)) (node (lf 132503030833297) (lf 6778806307) (lf 3440993) (lf 132503030833297)))) (node (node (node (lf 11074084997) (lf 1515577) (lf 1612349146718060582) (lf 3391859)) (node (lf 2080579607) (lf 96718788228421268019740704) (lf 16108085422) (lf 125358553464916)) (node (lf 53330676293657) (lf 12396716465226405969936) (lf 2105473) (lf 53330676293657)) (node (lf 97318390292645) (lf 68725718556749) (lf 3506487) (lf 97318390292645))) (node (node (lf 110511187435657) (lf 855787295844155546) (lf 15638241449) (lf 3408255)) (node (lf 7969822190145161576596) (lf 11953940561512800755716) (lf 141303419117745) (lf 7969822190145161576596)) (node (lf 1335331) (lf 64327672045589) (lf 17248952513) (lf 1335331)) (node (lf 12819226795) (lf 139103053717661) (lf 3227973) (lf 12819226795))) (node (node (lf 2214731785) (lf 103916399599773) (lf 68726792478821) (lf 102265050841116)) (node (lf 86322065875085) (lf 99135754527523827993837576) (lf 8389566565) (lf 86322065875085)) (node (lf 1368103) (lf 1540279456575832086) (lf 3178761) (lf 1368103)) (node (lf 62126769446929) (lf 106390194929469984315408416) (lf 3424597) (lf 62126769446929))) (node (node (lf 10403111059) (lf 516155) (lf 139104396091565) (lf 116559775957036)) (node (lf 12819112095) (lf 7315628109) (lf 114852675792889672658419804) (lf 12819112095)) (node (lf 101716168319113) (lf 14564368585) (lf 3178785) (lf 101716168319113)) (node (lf 7084346957107568115856) (lf 57731139018789) (lf 3375461) (lf 7084346957107568115856)))) (node (node (node (lf 13221798021) (lf 35737953443865) (lf 7047258153) (lf 3449251)) (node (lf 1253401) (lf 9445602264933595545760) (lf 62129856946225) (lf 138553498501216)) (node (lf 106113677910169) (lf 132505178546321) (lf 8657969249) (lf 106113677910169)) (node (lf 6936768500368374268044) (lf 123709890977949) (lf 3522875) (lf 6936768500368374268044))) (node (node (lf 900803498022609028) (lf 35738222026781) (lf 132506789159081) (lf 3539327)) (node (lf 32437673631771) (lf 117111478853765) (lf 9445818463007429755056) (lf 32437673631771)) (node (lf 93469629776035) (lf 102762974708232082422267924) (lf 3187075) (lf 93469629776035)) (node (lf 16040583343) (lf 6510338139) (lf 3490121) (lf 16040583343))) (node (node (lf 5436088337) (lf 139101174472877) (lf 68727060930605) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 128107132035209) (lf 2105529) (lf 6936696433977169445004)) (node (lf 335911) (lf 5973385289) (lf 3211535) (lf 335911)) (node (lf 106114751783085) (lf 123709622460577) (lf 3408215) (lf 106114751783085))) (node (node (lf 15944596496389) (lf 516127) (lf 130307497500845) (lf 1736788)) (node (lf 12819095703) (lf 14832738501) (lf 140754468831452) (lf 12819095703)) (node (lf 8560118005452542083208) (lf 123709622395033) (lf 3424553) (lf 8560118005452542083208)) (node (lf 417811) (lf 107598678058756990325784612) (lf 3359079) (lf 417811))))) (node (node (node (node (lf 1335429) (lf 3825524759) (lf 129757943210148) (lf 3539303)) (node (lf 117108525670547) (lf 1581121) (lf 7584211051) (lf 116561118134336)) (node (lf 53330676293663) (lf 15906480269) (lf 8657952831) (lf 53330676293663)) (node (lf 10994520702001000833058) (lf 1810525) (lf 3309867) (lf 10994520702001000833058))) (node (node (lf 40133852274697) (lf 1531963) (lf 62129454227497) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 46734412161093) (lf 111225898279995991999184976) (lf 84628054252200188107210772)) (node (lf 106113677893777) (lf 696403) (lf 70926084087873) (lf 106113677893777)) (node (lf 1433647) (lf 139103322218709) (lf 3375425) (lf 1433647))) (node (node (lf 112711552966797) (lf 35738221912093) (lf 109412288176133265261609002) (lf 116558433779736)) (node (lf 120409073885339) (lf 1026932878649892996) (lf 1007715) (lf 120409073885339)) (node (lf 55528088969221) (lf 120960776315028) (lf 3293443) (lf 55528088969221)) (node (lf 62126769446959) (lf 778271) (lf 3260747) (lf 62126769446959))) (node (node (lf 14026940553) (lf 4362592315) (lf 132507057873069) (lf 116559507521576)) (node (lf 8117414157133615890572) (lf 181426532859980) (lf 8389615723) (lf 8117414157133615890572)) (node (lf 1384489) (lf 53332287332425) (lf 3408153) (lf 1384489)) (node (lf 132503030833321) (lf 9445746396616225063072) (lf 3318163) (lf 132503030833321)))) (node (node (node (lf 4630585349) (lf 1396146674166186006) (lf 1612349146718289990) (lf 3408241)) (node (lf 954846693886673028) (lf 96716463925156082222497824) (lf 7449960495) (lf 131954818023496)) (node (lf 53330676293661) (lf 62127843385361) (lf 1720445434587758654) (lf 53330676293661)) (node (lf 129205167038635) (lf 68725987057749) (lf 3408183) (lf 129205167038635))) (node (node (lf 110511187370117) (lf 855787295844155546) (lf 132506789388489) (lf 3539325)) (node (lf 101715631349909) (lf 55530236715013) (lf 111225898279994892218925104) (lf 101715631349909)) (node (lf 123708011454609) (lf 679955) (lf 141304224686305) (lf 123708011454609)) (node (lf 11879702699) (lf 139103322218653) (lf 3506497) (lf 11879702699))) (node (node (lf 1433745) (lf 106115557187757) (lf 1941613) (lf 138548666662936)) (node (lf 85837127663781805736280084) (lf 44535120453701) (lf 811059) (lf 85837127663781805736280084)) (node (lf 125905692565667) (lf 6375923735) (lf 3482023) (lf 125905692565667)) (node (lf 35737416572945) (lf 106390194929471084095537232) (lf 3342673) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 4362592303) (lf 139104396091621) (lf 138549740404776)) (node (lf 4228112407) (lf 6241787981) (lf 1007675) (lf 4228112407)) (node (lf 89464347826477860678582280) (lf 123709622493385) (lf 3195163) (lf 89464347826477860678582280)) (node (lf 106114751733905) (lf 876643) (lf 3490145) (lf 106114751733905)))) (node (node (node (lf 13221568645) (lf 4362543145) (lf 1908841) (lf 3506547)) (node (lf 204823) (lf 96718788228420168508112928) (lf 16040935598) (lf 131955623329876)) (node (lf 87045020344130017658339344) (lf 132506252353741) (lf 8658067569) (lf 87045020344130017658339344)) (node (lf 130303739125901) (lf 68725718556701) (lf 3522871) (lf 130303739125901))) (node (node (lf 110512261177481) (lf 103366643761306) (lf 128108474212521) (lf 3441023)) (node (lf 7969822186296669536392) (lf 117111747322053) (lf 9445818464107210014928) (lf 7969822186296669536392)) (node (lf 2885984291) (lf 102762974726248130400632900) (lf 17248821441) (lf 2885984291)) (node (lf 16040452267) (lf 139103053652125) (lf 3375433) (lf 16040452267))) (node (node (lf 3288473609) (lf 139100906021037) (lf 68727060930661) (lf 109961632350236)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 8389566549) (lf 121506572230805)) (node (lf 2751782947) (lf 1540282755513368598) (lf 3326217) (lf 2751782947)) (node (lf 91880723694654925561987088) (lf 123710025212065) (lf 3473749) (lf 91880723694654925561987088))) (node (node (lf 1220629) (lf 4228341807) (lf 132507057627309) (lf 1523770)) (node (lf 14966595743) (lf 14027432133) (lf 114852675792889672658419772) (lf 14966595743)) (node (lf 101716705222793) (lf 119311307448473) (lf 3309861) (lf 101716705222793)) (node (lf 8855301943827497320592) (lf 107598678076773038304280644) (lf 3391845) (lf 8855301943827497320592)))) (node (node (node (lf 1122313) (lf 12953526441) (lf 7584161865) (lf 3187075)) (node (lf 31337759301653) (lf 9445602264933595480224) (lf 62129856913457) (lf 131956697071716)) (node (lf 123708011454623) (lf 132506252353681) (lf 8657969217) (lf 123708011454623)) (node (lf 8707709976289488486564) (lf 139103053766869) (lf 3195197) (lf 8707709976289488486564))) (node (node (lf 900812294115631236) (lf 68723839311931) (lf 15638012073) (lf 92369177608216)) (node (lf 32437539397651) (lf 125907571875973) (lf 1007733) (lf 32437539397651)) (node (lf 1351717) (lf 102762974726248130400518164) (lf 3195139) (lf 1351717)) (node (lf 8781505959783715651750) (lf 794719) (lf 3539273) (lf 8781505959783715651750))) (node (node (lf 5436219409) (lf 139101174472861) (lf 68726792429645) (lf 94569274638376)) (node (lf 8117288054694580748428) (lf 1044953874766045380) (lf 1908953) (lf 8117288054694580748428)) (node (lf 319523) (lf 5973385241) (lf 3244303) (lf 319523)) (node (lf 132503030849709) (lf 141302345375905) (lf 3424599) (lf 132503030849709))) (node (node (lf 46731190542357) (lf 106115691405487) (lf 139104127393965) (lf 1835104)) (node (lf 14966841503) (lf 15906480325) (lf 140754468831420) (lf 14966841503)) (node (lf 8560118009301034123400) (lf 15101272217) (lf 3457321) (lf 8560118009301034123400)) (node (lf 3959840803) (lf 107598678076773038304034852) (lf 3408231) (lf 3959840803))))) (node (node (node (node (lf 1335443) (lf 4228276247) (lf 127558718357668) (lf 3391851)) (node (lf 86321931657349) (lf 35738356228145) (lf 925807) (lf 125357211287616)) (node (lf 35736342732825) (lf 1712209) (lf 8255299679) (lf 35736342732825)) (node (lf 10994736874783114616866) (lf 53332555817045) (lf 3178801) (lf 10994736874783114616866))) (node (node (lf 40134926082057) (lf 94905178124558541550665770) (lf 57731139051561) (lf 3441021)) (node (lf 84628054252196339615170568) (lf 55530505183301) (lf 111225898279995991999184944) (lf 84628054252196339615170568)) (node (lf 123708011454621) (lf 6107603027) (lf 17249050865) (lf 123708011454621)) (node (lf 7449485359) (lf 123709890928797) (lf 3408193) (lf 7449485359))) (node (node (lf 918820095555379332) (lf 68723839311917) (lf 16040960235) (lf 123155503644696)) (node (lf 1286173) (lf 1026937276964839556) (lf 1007699) (lf 1286173)) (node (lf 10773096719422698307588) (lf 118761551593620) (lf 3326211) (lf 10773096719422698307588)) (node (lf 35737416605737) (lf 14967062686) (lf 3342667) (lf 35737416605737))) (node (node (lf 11879587985) (lf 35738356244527) (lf 139104127639781) (lf 123156577386536)) (node (lf 1302559) (lf 1925325) (lf 8389615675) (lf 1302559)) (node (lf 22542605918217) (lf 53332287332377) (lf 3424537) (lf 22542605918217)) (node (lf 106114751766673) (lf 827491) (lf 3375457) (lf 106114751766673)))) (node (node (node (lf 4630618117) (lf 1396149973103722518) (lf 1612349146718289958) (lf 3457393)) (node (lf 1237015) (lf 96718788228421268288241712) (lf 909359) (lf 138551887888456)) (node (lf 35736342700049) (lf 62128917192721) (lf 1720445433782452286) (lf 35736342700049)) (node (lf 129205167022243) (lf 53332555767837) (lf 3424567) (lf 129205167022243))) (node (node (lf 110512261111941) (lf 104466222637226) (lf 132506789388457) (lf 3359103)) (node (lf 101715094446217) (lf 55531042086981) (lf 132507192107217) (lf 101715094446217)) (node (lf 7084274890716363292816) (lf 1744981) (lf 141304224555201) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 139103053717709) (lf 3522881) (lf 12819243183))) (node (node (lf 1433759) (lf 106115557187741) (lf 62129722712165) (lf 94568469331996)) (node (lf 85837127663781805736230924) (lf 44535120437257) (lf 679987) (lf 85837127663781805736230924)) (node (lf 125905692598437) (lf 1540282755513466950) (lf 3514795) (lf 125905692598437)) (node (lf 62126769446953) (lf 106390194929471084095537184) (lf 3375445) (lf 62126769446953))) (node (node (lf 1204243) (lf 4362592287) (lf 132507057823949) (lf 1409068)) (node (lf 10805829787) (lf 6241755205) (lf 2072701) (lf 10805829787)) (node (lf 89464347826477860678565896) (lf 15101272277) (lf 3391773) (lf 89464347826477860678565896)) (node (lf 132504104607913) (lf 811043) (lf 3514795) (lf 132504104607913)))) (node (node (node (lf 13221601413) (lf 4362543129) (lf 7584161893) (lf 3539315)) (node (lf 188435) (lf 7121298999747529801888) (lf 1974385) (lf 138552693194836)) (node (lf 87046200935750735069642768) (lf 132506252353737) (lf 8658067553) (lf 87046200935750735069642768)) (node (lf 103915728511141) (lf 123709890978005) (lf 3391803) (lf 103915728511141))) (node (node (lf 110512261243017) (lf 1548349) (lf 16175145161) (lf 3473791)) (node (lf 7969822190145161576584) (lf 125907840344261) (lf 9445818464107210014896) (lf 7969822190145161576584)) (node (lf 6644097059) (lf 102762089264516544363790356) (lf 141303419248833) (lf 6644097059)) (node (lf 12819226791) (lf 1826911) (lf 3408201) (lf 12819226791))) (node (node (lf 5435957257) (lf 139100906021021) (lf 62129722662957) (lf 116558702215196)) (node (lf 121506572230797) (lf 119310502109321) (lf 7852564565) (lf 121506572230797)) (node (lf 3154452519) (lf 1777753) (lf 3195149) (lf 3154452519)) (node (lf 91882494582086001678942224) (lf 141302345490641) (lf 3490133) (lf 91882494582086001678942224))) (node (node (lf 46730922074131) (lf 4228341791) (lf 139104127590605) (lf 1572928)) (node (lf 10671579287) (lf 14832771277) (lf 114852675792889672658288700) (lf 10671579287)) (node (lf 8560118009301034123428) (lf 14564368537) (lf 3375401) (lf 8560118009301034123428)) (node (lf 483379) (lf 107598678076773038304280612) (lf 3457381) (lf 483379)))) (node (node (node (lf 22541666164741) (lf 12953526425) (lf 7584161833) (lf 3219847)) (node (lf 31338296188951) (lf 9445602264933327044768) (lf 62129856716849) (lf 138554572243056)) (node (lf 88521223381137) (lf 1008921229187940496) (lf 8657838145) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 121510733455517) (lf 3277117) (lf 8707709976289488486540))) (node (node (lf 9887797121270329483268) (lf 33539064438813) (lf 1925227) (lf 1245208)) (node (lf 10404368998033204142098) (lf 125908377247941) (lf 958563) (lf 10404368998033204142098)) (node (lf 55528088969251) (lf 121510330671253) (lf 3227907) (lf 55528088969251)) (node (lf 1450033) (lf 6510338079) (lf 3162443) (lf 1450033))) (node (node (lf 9731940489) (lf 139100905906333) (lf 68726792429613) (lf 1376296)) (node (lf 8117414157133615939732) (lf 1044953874296242312) (lf 1777849) (lf 8117414157133615939732)) (node (lf 385063) (lf 6510288969) (lf 3293455) (lf 385063)) (node (lf 106114751783081) (lf 9445746397716005191888) (lf 3473751) (lf 106114751783081))) (node (node (lf 46730922074117) (lf 106115691405471) (lf 9298226494919463764140) (lf 1867876)) (node (lf 1318945) (lf 13758931085) (lf 140754468700348) (lf 1318945)) (node (lf 8560118009301034107016) (lf 14564270233) (lf 3522857) (lf 8560118009301034107016)) (node (lf 3959840787) (lf 130307766132933) (lf 3424615) (lf 3959840787))))))
set_option maxRecDepth 524288 in
private def p1569687 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x183630684a68f270d9c03e838f06711e4627682308f1f13b431246718a121b2c1a74653870e0e2c172463d89da09a4147862f0c4b121c285461f82b60f9c208461d8a5613fa30bc023022202aa0b5c01f02d5185611b84fe8b7b15fc2de415782ae122410486cd0a15184e0fb87028c230c243754585800216140c3460f8b161cea2e2c1c70b89150636c850a830306042a045ef842a085c31e45c18b82193c11c86528bcb101c20282fd0585170611d82450ce103de0a1816e80e703dc039809883b709340ed81e7045b09fc11680508b47067c23282e88a8f168c2a345a18b4616822aac5a30aa901262f280488003179400045b18c3e170229ec61f0a79167630f859c8aaf187c2ab45598c3a15622bfc5b10afd1576312855c888b189422245978c4a165a2f0c5ef0bc116ee2f785ba8c0f184430746018c2218022dcc6110b71134630a84d08abf185c268455d8c261342222c607088901262af80488ab3156402445458aba0122000c5450001151e2a380008ebf0a943af42cd86be0b3239cc1e70e711d8e26b87628dff0d7437f474789ae1d1a256c52509591cce28d87328e6f145c39b402d86ea00b2390c1f70e410c1610f83048eb314c43ac478d890e1e2e1f3840e8dff0c9404a83508a7b14f4000418b831606722cdc0af00d907ae2d8859a80cf019c37f41dd83d607740284789831208ba181c3010606067a3aac75509ed1e1e1e283c10dd515ce2b98048859b0f34166834e822b012408a85738ab218742b94785829e102a025c04d00960a0a3c1c15b090e104a3c0c4e309ed1dfe22684f28e73012c0968739049a0a823bec4e30a191dee19283388ef3120425c4777897212ec180844705d10bde17d82f705b91dd615182dc8ee70c941a945bf805e16fa3b8c15108091dbe0a4818903350ee619583b9069d186627185170a1916ce30c85b28edb0b441a785d90b691dae04a810906a217761e7854b8a9617723b4c5fb0c41171e21c852709c10b962e382e48ecf0f9c20d87350e960fda3b2c44d0a050ece1d983448ec70c941ad82a906761c041fa476186fe10f401b82de8ebf1074155875d082210340ae84830d591d761f683ef0d591d6e26a838d06711d6621b837909c11d5e26383388e930aa43a447558e460ce2381c095041508b6060822c8c370b24208458783ce076c02841d583aa161c02445f787ea1c0c2fb456b89a6115427a45678c36159a2a8c5510ad5156e2ad80488afb0b241f3840c8a9b15342be47538092172430e85588d631ac40b7457b8c3615ea3a8c6e307a51ac6358857a8e9f0c2c1e9474d84761d322e1c5c305c91d3608382908e9717d42bc474987ce0fd23a3c2a908460ff23a2c2a90df91d0e0a784048e830da401380aa8b8b08e4147454385ca150c2e2473f808a068a2b4c5ef0ad11cf6358856685830b040a8817b080a101c17e801505851cee0ad82088e7301340f38283053d1cde26a84e3077a0e34286871309ed1c1626987048e6b106c0ad81688c6309ac28e828e86970e941b7834a8bb318c42ec45bf82a205ea160c1510582101a29bc53702560f9215dc26b051d00b601682bb05bd14ee29d85bf05c91cce2438731877a143a256c1d3061e12b2397c4e309e91aa61358487083e1aa202ac05500a60a4a396c32506a11cae169805705a11ca627682268e4f13242864725837206c40be47238c4e174e30d85d28e4309cc105452d8a5a17aa38fc487094917062e082e48e1b062411a427f84fa09fa118c3bd0a1903be0778231046a03cc38641d983b2014238ec25709fd1c6e110843d0df11c661d684fe8e2f0ecc38ac25d09fd0dee18b837b07c91c4e36c86208e2305f409c817e8e1f19ec26b867e8e1b06cc028470b88f210122b7c6250add04be236840481eb0f7c1f280f5025d1c2617e82fb09f51c1e1be86f48e0b138c22f84f48e071844314430582560df405b404783360674182804684ff09fc02847018bee18442ea46ff835e03cc02845718aa215c2306c60d0beb18942fa45eb88e613f22a5c54b0bd51bf6192833a8adb187c2b646fb8572101a2c0c61f0b011be61bf84e08def0c5c17046f58a521382379c52b09c11bc615c84028c130c5c1f245838c12160a377c6770a561a0a376c6d90bcd1bae02482e50ab6187c2e046e9874e0d12372c36f0dc91b9e1d984fe8dcb0e941a246e38b5a17b62f785ec8c47188c31285e88dc31acc30646c38db2182a317c6c30c5d17fe30d85fe8b2b15442ca46df8866101236ec38f021a0f3a36dc5f30db318c431746d784360a4a367c4c3097a1b3a36ac5ff0c3618d2369c3bd079d1b4608382948d9f085c13580950a1a082c366c6350b1f186c2c746cb8c6a1b2630d85dc8d8f12fc362c15b081d1b0e31885a48d83020c1a246bf872a13da35ec0490052156430e85528ac3103c266820c8a9301242a485608d77010402846b987220f3a2ebc42b08e210122a7c54f0bad1ade14886b58b4e1ace31286228bf718c42fd458b8c62162a358c61b0b51150600080490a7a187c2ad453f8002150429f46af8c2217da2d7c5510b5d174631285d08d5b0004172853f0c32170a355c3a509f507c618e81f10971161e2ac861d0b0d1aa60ad8215081e0cf62668208866f0cdc260833c8d4f0d44267820a8d4b0ae41a046a383960a3a350c2170c7d) (q (ReplayFast.packedGroup 6 0x17fc10186350e65126e29084e3077a19143e6849f0936188a322c6330c721acc2f684f309420f32320c4d90de621dc3258863042606fc21e817702a6190428982850a5614d4326864709c610f443384870f9a18cc37d84070ba21914151887290db1154271886c90ef1bcc21e81bf042605fc0bb88770a661906350864090ef084c21e84e105b221ba342c6850a661a52436c86d09e521c635086768de71a8421e81bf042605fc0bb86f30cee21c443ac5330d0121c610984e105b21a04437c4bb097206e4434c44709291bce33b8863087a06fc109817f02ee054c37982d706f2101c33e851b10d219fa379c43d0426138442486f30a2621bc20386fb054619f443886828ed70e3c3b5487189c621c42e7867b10e71354192838d066921c636c84870f9921be10984e10a2619fc434867c90db121c31085fb10c921a604a87f7877a121c43286030bfe178431a87f706a1218e10981bf087a05dc0a983570d42218c37d886706ae19dc424886890d707dc139821090d30d8433e486789c2144c3208649109214cc37986470c96193424384e30f9a1b54432c3e7082e103a431c43d06ae218c424868506ba1902431c86306ba0d8434848638c8a0d643234861909214cc191485f8a3e08c242ec03d016d00460598011016d0a1e27184870e5e1b8431082870a81216e00a82c690b30e543bd48578d36145434c485582ee018c0bd47f985920d7c1de87f9098a132c338463d8a3a18f23dec4c70f7a0e0a304c1b3036e04ea1b6c36d0c111396272845309e9214e18583cc8f830fa43e040f1817203c405a4119824a0464028405380ae014c1e847c38f860d3a428c73b02b6133420742bb8a320aea427c41705052136009803a909718bc0754849843a14d4270484785460d02422c2a3003a0b7a421c4210fb302541b182c910860d4c26784cb041a1f6420848438bc6177c2ca8601041a1334208483b8fa2156a1c0c15b10761892030c3790a620c5c16e82e1002a00e403080630f920f8c1c087769083133c1a9483f8a1a1bb41e7483d88a604fc356483b8d9a083a41cc09505921dca41bc0a70d8701dc03f853c8507189424386c281f703ec1414835827a05da419c121011202ca418c53108561382412c487104920be1d383e0905b01d405c448989121214375482b85221cf40544829803a05f2413c433029e05da38fc30b083a1c7a35cc1090d711fee3fd85e8904b1894411c6d508251da622a857d0ed21cba410c5ed059a0cd2311c4f30c460f323c6c4170f1915f6243857c903f1cbc13586b6903b091c147481b8fc20d5240cc30b07a1201631284c50819184624f861109d2142a400c5930b1e178431a880488072004201449d8bce17c436c85af0a1e127414944a985261264254481389d2204a2dac325069d0b46168840d0bf616d240bc26d038a0a4a40ac08f016d204e27586ea8b3b156c2ce824a9023132c206480f873a0d12308c30f0c21203615c8760901702541b08703099e0d42404c42b08060bd425d84b503621252403c3610a3e03ac2d285d90db220161a884c70461200e215846d08061014384880180360b0a0b3c41907ce059a3ffc6e305251ff622b84a68ff7174419c46d782261b5a0b3c5db0bbe17d42dc860107f60b4c0b384108ff3103430185ff0bc218d41a787f7898e1f3238fc51b0e3d1fd609281ed05411fce24d83f68fe308dc14d47ef8ba2176a3f6c3990fd213f23f5c46305d11c0638083348fd311ac17447e7883e056c243820d0fb2103a3f2c46d08051f8e08480a48f8f0b243e347e18bc2180a146c5a905191f7e27f84fd07321e623eec3a50a5213fa3ddc6c30f991ac63588294825f10bc0974763820a0a422abc23d0ce9126630385aa81d7147c3dd40cd8552135c1f3836905921d8c37e85cf0baa17ec2dc840d09320b4201fc0cd019e03ac01f85570ab51f6e1d3808906891f6630085908faf0d041a287d580320b123e9c3a3062a0f922e1c01f00f602aa29fc4c90a150f0e1a98355065a14fc1e1418f831e04ea1e1c5c3078615123e8c1f903f614f2307c1430e6a1d9c2bb84c30c1d1f1e21087d1099a132c39d87c7069d1f460ad82150822181430185950bc21cec267834e8f9f0d9c2ee86fe8dc31cbc37084a688bf1f2c22f86af0c5213d23e6c3bd0a111f2e22f87948f9314c418b837907c91d0610d807d020e1d023e3c5e10b251bf61ae86fc8da3073c368477b86ba1dea3e2c27303ee1e44366870287d70d9c3ad43298c4e174c19a420b83fa0fac2ae41ff83fe0ca42ae409183ee024410547c3899610423e0c5c307d614fa0e0c1c104da0a3a3dfc2730a151ed61938334891b12342854753839a043c14a465d87d61ed2138c1cb0cb9082e138820a86231d4c18847bd876e14323ddc11305211ee6340846d0cfd1ede13d82790ab51ed609f83f6847708ec08682908f6709a42e247b1870e0f3a176c2ed05d60cda3d7c30907160f32177c33905de0cea133c1c104ce0a3a13ac4ed04ea1224285426584ca0a442d286d90f5b09a43c747ab890e14223d4c3d1093e143a3d3c44f07d20fda3d2c327070e0ce2361c6c3094d1d36134874c8f4711b427d47a18b4a1b64287479f84da09bc2a2479d88f2140a3cdc3790cf11e6623b846788ce0ba23cbc4ed04d208c23cac14307ed196608981070cb1) (ReplayFast.packedGroup 6 0x113406a82a30cd21a741d386e901a20f842898683093e138c33f83fd0be61b643f1c6250d011a76334819f089a1a0c24f84e30fb61a7433f4381812a0e0234ec3fd0be61b64118867c8cd7035c0698344881306bc20446698cd2106c20f869c8cd319a420b866a8fb7145c42b46bb8312094c304819b0813076c14040d5868203541a342fd8572102215fc1890e1a094c3e382fd029a182420482bf05d211a411a81a101f21aea204c14d068210241d8846905d10bf63e38189000a094c04f82fb0682035411a42fb8312094c00282c505fa0bec17f819f00ce06bc0ed80e10f9703e414047c784a61e223ddc2b507620d023d6c4fd060213fa3d4c2ad0cd5082613982088e1b094c062870c8c1b121c306450989720be425b41ab8a1a06ac28447978222008c0544449889208ba3a3c3730d4918ae22e86ea8ae70e4408683bd06be20fa0bfc395064a0d6c0bf41178ae6045a146c57b0519189e0a180f708ae1d2c3a345d387ce056c20d84110c0a17fc2ca86350b7f1c9c39d40f7884e03da132c37d04421ab210bc21704c911be237880885d708543e342cd8a2a16fa076c38d09aa145c27184f70c421b643e683590bb20c941de86270ba60cd431585ed059a08c40d5872d01da0f3c1e6805b05d615642e484870625184628d861084cb147413242878a2a0a1a3c7c51b0f511dee1de880681470d8c051454b8a36152a24ec51d09391dae28c881e88bf134c22f46e18a2a1b82077c36301dd16fe269886c819b1074066422d849e08b2160c5bf0581054628a81508afb105c2be475586b620e23a9c51d102d018621b80608e93134c3e5473d84361d4a0c5c4690315193610c864c89cb134c27240a18832028239bc09b10e11c0628f87968bf314743d6437186e21f6a0c5c14d031506ce0d981bb089517ae20f81cf02d1007e011801f107516f6381855f8b2a157a2ddc5270bd50b562de82d48167023c03a80b28a9f0aa427e84ff089a0e143808748816703fc059435386b60b2419284d707ce106415483fb0be617e42ec85bb0a9e0d4c169833b011e007403a80b48e4b10e427046f388621bea36dc18d04691b4604a83610fc5029639e80a48d5b10e429884e08c9b056c42143a3872e0e8c17446498b520a4a323c21b0da1190620e82c90bb217ec40883528b7f10d42df461b8d6613ca0bdc855007605ea268c3bd103112be1d0879887b7026c16b804b063b0ab433c41df85320a6c0ef811885af086432f42ad883a121c28d87f8854f1c4c3c7427d88320f9c30d41f1840a10420b1c16310e106e615382ad0d5903be1f384190552135c41c80ef07f5058e21c804b042614cc0f784e102c606e425b84b905f20c7c02682d6837309f425d831d009a06e40f8431d892a0b9c18f82d780ca0b5a13ec447095e1254437804d03e31c944268176836f12dc25c82f900d20c7a0b1c1ef02c605dc0be8013007601340f8831d092a111c25d416383de21bc1ed831d053e06dc0b1800500761c42108c4bb10d212e20f6c3530bc21342077c5e10bf1028e164809510361032050c4d70e91027e1a3834505f60b12025c43d0426012c27184ed0cea1a0c35088710dde094413e81ed03be03ba025c63f10e21a8404f804b087a084c050867b06e6138428985330dde0844340867f08aa152a050c3bd0dfe17642f3809d0d061bbc050851b0d0207bc32080a28143027434183bd0dfe1b2431a85d90bce0d8405087cd0ca2121c32081ef0d0102761b085170139191622d872e813f10f433e809f10e1152e20b84870f7503be13f80ef00a109b6136848f0a1503be077829a858f0b1c17e84ba880f04341c7840689370de437a415189c61154427409d877a0272050c3250ed5027e1bc8848813b0c9404e80a1013e05443ad409d86c213541c6809c82ff13543aa409d879e179c2f485d90ba21cb404e877a82a31fbc396404b8096144c0bf813d0d4221c429985350cfa1a04322849b02a2152a322c17f0296012c43885330d0214d433e86a10a2604f42a5c6ef0cfe115424f84e3090e0b6436d87cc8937012c43885330d0214d433e86a10dde152c1ab8373093619ea2a5c63f009621c429986810a6a19f42a5867b06ce126e1c684d50935152e31f804b10e214cc34085350cfa0d84108849f09360e141c8834500120214328449f89a619fa14bc297037a0462108c43d093d012e109843d037e13841b983790422152c322867510e2191c0df821306ae19f4025867b09aa0e3424d86808c8f19f433d823704e61cda322c8710426093c3fa827f0531152e108843d042613841bc83730c7e19ec33e865109aa0c943c985cf0bb20ef437f421190e2152c31f81bf0d06028e21e821309c20de41b983570cf619f43288325012a0ef413e807d02120d4433a85e304e607dc2a885950422028c0a988288a9718fc0df868310e2025421e821309c20dcc33d832506f219f41ab83bd06a2152c320c43d042613841ab825d09fe0a6415087f5070a03fc1e7851b0d0209fc025449f85721bc416e82df05f2019443043f789a6115416cc3e7082e0fda025c2990542012c0798051036e06ec0be82d90971101e3fd83ce84fb094414c827f04fa00d416bc17d04071c440b1417f837e10f4109817702fe054c43186f310ee192c32084e105ae0de4323851b080e121c32488650fee))) (q (ReplayFast.packedGroup 6 0x19cc34ec5b50b491a3e10a826b0a3e16d428f85e70ae91a360e7865b890e1e84149440f881e196c264873a8cab1954328466b8a4e06f232ac67b077a1952330c4070cde19ac27b465b890e107c312840f0daa214232ac65501aa196c10a826b0a3e16d42e785e70d061a041c684d506b20c9433083cd066a10dc18387748d0f13b407086cd0a1919861ac86688cb7147c327465784be19bc2dd86808cab0ef432a440f8b1e18d42c8860102b6107c20786248cab0854135851f0caa19d40fb84ed0a1a18ec2ca873a84bf097c33746558a3e095c2ee864f0d01177629385dc8c9f09ac243850f0c7618dc2ca86010d51184606186db05d116260ad878a83af056c070404980ba0124308858903ad15d61de85748b7f05142df44df80ae0f4a06ac37701a909f60ad827c8703073c3ff881881ab19f433b865f01aa0d5c1bf865709be09ac10a851f0c9e0e04344464f821a147c1c786430c9e1a3a321c4d50492190a26fc51f06ae137c32d865504d60bf232bc1d906fe0d5c330826b0cad19961de883e8caf199432b4673821a0a4c14881c7039e08dc33985bb0d29199628f86650b5a17b41de86dc8ccb043428f8293052208dc331c47b0b7603e2330c37f06ae1954135864e8c871adc3c040d586ee0352306c0170589035606a867c89e313c419a40d586fe0d5c32186610cca09ac28f866305fa19b406a85270c19190e32186768cd718b42d7862e8cd309ac28f86790d060bf626a82fc8c870dfc32146578d12193e1de82ea8c8709ac1de835705d619e231ec46d0a4e13f2317c1c71039124606284908c1b198c06a82c908121b2431a87010cea182612b85dd89fe1eb427e83a10fd50bf61de838d05fa034a0efc5d5098a077a2dfc2b107f516d62c586d90b7d168e26b87448b3700dc21ac2b9086a0b7a2a0c43b0a8115d61ac86dc8ae709f41af82c910350ece04483b28a8b0954337454186360b82292c1cf0c7911a6380867482a305441a2410b8382042c14884690529148e1f3841b0e9110b615c842d05b9141e1dd87b0863b147c33c867b0ca20ef42914087863a1a02040c08701020022207c4c50a0e103a0b3c4d702cd148e164810d071e177420441678552059a26fc3770cad13761478291039a045a26cc46d085a101211dc23b0ce911ee23d866f0927091432844918742037a23dc28f0522071c086864e88d307343cf410b8202042c2a2445f84de1d8a204c3bd0b69101e34182470cdd041608283ce87031a5c1a4c4e30ae50c0e1de87910d961cb2180c51b10a50bf619286330c7217442f0882085f708ec317870085f316bc147429d873e0ec417442978252046c0284235829e1c2a117c25509f905de09e81bf02ed08b6292874e84130e940f14019868200641a241e386820d1438487d483bf1abc1fa41db80ca01ac0be41bd886e13820d7c74b07f5067e1de88008337094427e419980161af20a3c1bf053100060008575028d062e0e5845b0dc10626164834e82c3116c27a40cb82b61e32064c0cb01920f3a0a8c3850f01053619283bd080d052626a82a908aa0cd439184f28273091c22f4125802a00e208cc15b041d03860fb820881af17d405040af8a521c62046c24f0fea09fc0ef406d82961b7a033c30b0949017e123881d0d6a1c12022c1d90cbd001e30682d8800b0584173805f0076094c002870d031201140a6800700ce076c0cf819b0606113423a82f9027a1244036826304fe0494072808d03c6144c387867f0d02121c16c84e30a8217ca036c18904a601140ed819b027205840cf82f9060600ec0028007052e06f4116811900da0394057808c80cf05841298189008a035c3e3815100ce062c0a4819903420304070418b81ae197a0a8c76f0cbd035e0a880d70d01054602f82530e1a0624022814d031608bc0e7867f04d605420c5c1d90076094c3868189008a0534387805f0cee073c0c5416184a61c340c4804505d21e2411a80c102c2067c22581dd035e124a0c5c67f08aa1d9a0b0c045031205840c5822f84a604f40cd81db0ced062e0c5870d089a094c02281890f12098c02f803b029a08bc33f42818c6a1892117c70f05b217cc36c84e30a2a18920c5c70d05d2119434041618e1a0ba4232868104a601140c482350182066432f8253008a062411a80c103321e240c5813b0c1205820c5c253008a062438682e9046a03040cc814d08ca19a402f8523050a11343c48263027a062a0f1c29d0542166c13f41d9842a19da02fc70d03b2017c34140e1860203820ecc253031201140cf81db045e06bc3e58234808b094c022878883331dbc0f181d88317138c31282830c66073c2fa83f70d0d05360a680d1034103e634081cf0cbd035e0c48253045e08d407c80450e1a077415f40d389c608c2068c46905f901160c4870d04a6011402082e904fe08d407c82810c1206ec0cc844a80bf11f43f4403b83121c3412980d1045e08d41b7837706e6137c26e84d904c603e4373840903160bec01d805f057e035c0698348857f067c23a85a280bf0afc06a403b800a1c443b7805f0075062e0a6818b080a0bf623d82e8857f19f415f868f0c861a3427187db07b60e0215fc2ad0c9a192a06ac6670f52198a068c1890e1a094c15f87bb05d21e2411a826301f20f1c17e84090cd61aec0cf813d08d611943b7866b033e) (q (ReplayFast.packedGroup 6 0x1cfc0d18017058508ce172863e807f0a14197803f0465041627184b90976120422681050a150bb6365872685cb0f6c10d868102c6197a119c26b0d060e34271801b0c7e044c1b38232820b1c4c27940498a3e041402440a5814a0a4a167c2cf012716b42f6811306ce147c0f6809285b3044c30b81cd0ace1922167c5a90b5a159c2f684df01550ace0e9830f0ea20a4a006c00d039e12241528028842f13b441f83bb038a05420f6c51f077e041441f85e9021b1744086409386ce0f4c28385a50b4e16a436c85d10ace0d9c0558337021a0bb416781510125043625e875680ab015405440cf89da13a4275824b0b420b92049c3130b9617242d8855909d2123201fc1ed003619f401f809304d6003e11b865f0226147c0868651001e1a041ed82150dc60a42007c38f00fa044c1b3849702c60a442d385a90b5a15bc2e885670bda033c0078336821b08dc32f811304ae19d408682170d010436089851f02c6094c148409384d619f40f6803f0cbe015c34083db02260d9c28f80930ca201f41c782150bce17c42f486d90b5e1744149810d066e074c15182b30e1e19fc3c987a5055e131c0a842b3886611e43c242158a3e15d2049c67d03da015c34083db0226147c10a838507160e1c04985e70be217a436c85af0bea0a4c3a981cb03a61a3c3378151077e1e7425e84c5093a143c3f9867e812719f40f68057042a0e1c1c58385018e1a041ed811306ce147c171870f0cfe0b6433a84690c7616bc14983bd06060f4404984a305650b6633e868107b60d9c27782250a06113417885a70bea0b62178c1130a3e03ac149810b0396074c319824b029a17d42cf83bf0a860f4425187a685c719f434083db0226147c3ce82670cde072c32d42b38a3e0a4c3a9810b03a61bac31985f50f4d099e1de867c842b031c34083db0226147c27782150bce17c436c85af0526074c2348225029a0efc243850e842b044c1b381958a3e1b4a0a6c1130a3e03ac14987530396167202bc3670c7a1774387865100fa0532007c00f00ad042e28f829303a6065201fc1ed0cfa085411b821b02260d9c28f82670ca201f41c7803f0e82170c2ba814d0be217a426b85af0ae2174408580cf066e16cc17882b2807f01f410d85650ace15bc2e885a9019e0cdc14a829103821cf400782f1038e00fa133c21b0a3e095c12f867504d21714129c5a50db211a210ac1ed0cfa094c328838f04ce09ac10a867c84cf01f41b3863d0e1e0532129c1ed0cfa177413586810436044c071c51f01c508ce28f8664842b059407c811306ce147c36b81f18b5a17b436941ed803618fa0a6c51f0299015e1b3833707a602ac02b82ed059e0c4c01485550b9907ae0a8802909d214ec2a941518a160544286413180a602a2078c3950c85038e1de868c8083031407880e3008204c20cec46b031a06720ecc423084a1af20e2c38b06120f4a0d3c51f09121a3c33981c5079612a20cac51f0ea60a4c34783bf0f1d05461df8488823f0ed423e850281e7031407880e30082065409880f304650126024850a8037006c33e403b890e17ec36c8804805b0b2420c83e70aba07b42fe81f0803719dc0ec851f023e00ec1bb82210d06138c13580d30c661acc00d81510e3600dc21e81a705c200b421a84b3093e1c443c08009070a1b020a8c51f01a618e42f086330d660ef41bb867906be0b241a4834f0ca21304044815080371a0c11083770492155c20386510036127c219814f09c20b8c20241d9823e00ec1bb82210b8e021c0d3c22106ee00dc21e876105c20ad40d3411f8cf619dc1ac803b023e1a0c1c684e303b209ac28f8221077a0c9417e80d3107e18cc07f85d10cf21d6c01b882c83b30dfc1ab8668823f047c33d41a786460134035820303b5047e33b835904d6147c01d822103b2069c135803b042a194411085c70a3e095c0f58675006e10f43b0830305c2023c17a8323023e02da10ac37f03d7194433c825708d218e42f082c90811069e1ac826b0a3e00ec11081a703b307642e386810e661bb42ba41d9818e0dfc18e41a784d600ec11081a70b8e19443408087077a1ccc01b843d0ec218e417085e105ea0c8c396811f1029069e1bf86510bba021a082c3bf0209012614983d3034e0122086c66f021a19420bbc15302ed03c612b8490816b03c404c80b4821b04341228290807700ec33e41a1842a09ac207864e807700ec33b41878c7218dc2f0860106be108416487c282ab0fe425f83fc81ab0ef41af83008077197c0ec83b30a3e00ec13580d50b4a1b64069868281ab09ac28f86830d52194201dc3b30a3e09ac341803b0b4a1b64069403b81aa147c1d9865504d61a0c27180c70c5e00ec33a823d04ce0a3c22f81cd03ee09ac28f8469077a156c31d86870ada16042ca81eb02aa1c841138229012e061a01dc4e30cde034c31d86330b2a1acc00d84c30e75006e01d825301120d141a3838507620e7c14e84f3031a113430880090086006c0d042e388e214e20c3c0bf05c6061a1d9c65f03b2195406a851f077a09ac1d9869d0477194411d8651021a11ec14982550cc51aa6086824905210bee28f82fa8cab195433b468f8912204c28546558caa197a339c50f0a1a13ac24446558caa19cc33d821504d6043428f838f0c861a0a339c3bd0ce508b61b2822c8ce70854135851f0d1e) (ReplayFast.packedGroup 6 0x4d408f82370a5a19ba09ac42102b609ac0058529009e135c15483e7023e19bc239822f0cea13b40fb80e10b1a16442cb85f503fe180411380a107f616fc2c481a9088604fc2c2411f87ce071c0a181af0e69045e28e868081cb19bc072822e82171944079c3ad0e3903a6337822f04aa039623e846b09fe0e6417440df8d02036e28e81a080af015c34140cf85ce11ba060c31706f210dc3ac82dd05c202c442d82f70f91015e02b865e80b309ac271851909aa013c3aa85e30bb61b242d786b30c6a0a3c148872f0f021df4285826d00b2110406740798d9a1c8202bc0570136002c085806100f102fe18b84370a620a3c14881bf01fe1ddc3e4407980ae193433c40498552135419282c905a616dc2e885f50091015e08580c10856002c13585310c7e0df402b80db0cf1015e0ad863f09c6146426a804f00160f24210835b05d60edc1e080570ca2048c1f083850cc2010c06f84f680cf0cf420840578592019c02b80bf0c420aac15280790bf61d7420840db81b6010c20340db80160c5c31f851909aa14c402783c901b6194406f81230f020e143e440db89c6146426a804f072a019c082862d037e0be2060c10b04d6138c28c84d5001614c4027863f0cfe0f9c20d80f1027219bc021828f052203940df80ff0cf21f2421b8317070a0412021c2370492155c328800502460204061839b075604341748009031a010c15f80db01820772072c04f0a32106c078800b07920aa4271851905920a3c14881c100ae174c0e680e9022d037e310862d0db216bc079877c8187001407280df0086030c004410f883e073c2f5816f02b2008c0138310821b0e6c1d586108217197c06281a10d0103ce0e0829101d21372078c26b0b4a162c2fd85b502320d3430f40eb820e03c2068c2470315013e02782850e6d031628c851d0d3d02662ff8280809f013c28e800b050a026402282650d0102662f781630c95015e192835b0189013e35080eb00160994340826b01d61a84005826506fa084c142805708661bd427080f30cf200dc3b082e1057a0c641ee83d907ae02dc05c807300e202640048383009e01b438880d103e903ce135868309c603ca02bc00b04260cbc387867f00ae1a0c383810b087a19e2085c32f0e1e19fc02b8683001614a4243841d059203cc01d84ed0c1619d41ad8325083a039c2a2854e81e71074164835b0c4a209431c82050bc21dca075c2850089039e0e587fc81c710bc3f240cf87261e1a062c4d5072a0ca403340bf849205fa049c43b0ded015e20b845500ad0246123864480cf135412486be80af138c14382890505014e192835b0311012627880a0801f19bc007868080830d6c16487730fc2104a01fc14308ae001a014c3e708361e52007c45b050d002e005867c801b043c2ad400b850a006c19782330c7e0d9c08981a30d0600fc28f826b0126003c02b8681001a06442d285a90b5a1b642b385ed0a0e07140ca83850eca0104055800b00520ef402940298a3e05440d384e9077e14ec40c855300510106142801b065e18fc08983670466068c01f868304d6024c00780570d0200340c885ad0bda147c020830f04ce0f42020c28500360cbc31f807f00ee044c1b38233034600fc341826b0126003c02b8681001a06442d285ad0bda06541c2851f038a141c36c815109d2194c2a3814105c619fa006c285065e006c0d186830c7e024c01f826b001e015c340823306ce19bc02080490cea13b40068385070e0e2c3ce867f04a613b4089851f05261d4c0e981510c7618dc2a885950c0e02ac00580910dd6122435e81d9089e019a006c367022607b4006404980820a14197866f007e006c31f823303461a0c1358093001e015c34080e30ca20d9c089851f044a047c0248385070e0e2c281879d089a11ac387867f05d2031405f85a50b4e16a42d586d90ba2159c30387bd01560cec00582a907e612b40f540bf8226147c07582930ea6092c06781d30b3e05442c185430c6612141f48445026a0612024c3670226147c0f6819905660532020c285065e19bc01f801b0c7e08cc0d1868304d6024c00780570d02038c1b3811300ea01dc03f80410cea13b40248385070e0e2c19883330f3a19fc000820b0b4e17a4319810a80930d9c089851f056601242d285ad0db217b410b404989da0d9c28f8113107e0eec1df82b300ee1d4c2ad856d0d8602fc0fe8135045616642cb85ed0c660122020c285065e00fc00d863f0466068c341826b0126003c02b868101c6194408f8041070a140c23580f305d101060d18285065e1a0c01f801b0c7e08cc1358093001e015c34080e30ca2047c1b38113027a147c15981f1044a1944119863f02261a0c28f8285052605340df80e7033a0ba41d0804081c70d9c089807d071e08540f685e9021a0032049c285003600fc0d1868304d608cc31f80930ca2038c12f825704a60642071c28503461a0c00d863f046609ac0498651022617740718680812705941b3851f018e01f41c7823b05b2024a0ccc3670226147c16741918226147c07581910525003628f836702260acc04987530ab2154c149883f077606642f385f10bd21b642a885d10a1602ac00683368333044c28f83670566024c3a9822d038a042c31d8551033202aa0d1c285071a138c28f801b0c7e044c1b3826b0cc9005e238842b0816)))) (q (q (ReplayFast.packedGroup 6 0x1162c585d90089006e00d868280cf071c358401b803619fa022c8410e05006e0628007003608f433a82490a32026c33c84070ca20d8c350826b012a001433e83bd001a00ee0cf86cb10150016002836f00330e9c3748019010a002200dc0c5000e006c015c007050a1cdc010c67d04d602543bd401b8cf20dbc05c801b01fe041c34086510a620e9c3e987d6803710642698519050a1cdc1b18095059209ac3b587d910560a4422e845302ba057c01080250b4a17641e1400f890e10742064007850a18fc06180c50056011411084330036099438383710b3610cc270851308661a0434186510cf209ac24384e30492107416487e30076019c31b85a50c42054c30080070c6206fc0e588270cdd001e2718681090e1074164840d097e13d4003800e815b0e9405640458c7e0314022802a815b14a43d14049874a1d1a022c2850036197c02286830a520e943d180de808b0a1400d865f0186146427180db0d0220c4298842b008a09ac0ad80cf00920e5c1748461080a1bc433c84210592019c24084b7089612d403581ad032607ca033c8230a1501260ad8747068a19e4056842105920f841db877d0c7618dc2ca860100cd010e24384e30bf617fc3058635094e12ac3d5845108b20c343c3403388e61aaa015c63f00560312005c00b01b900ae14280c30cfe006c01586830a520e940198221015e078a019c285003600ac3418285003614a4022865f04d60e94061815b01b61a04019867501c21644300827d0cf21d6421b837b062e02c4170403381d21aac0e3844d0c1d00ae269851909de010c11082650d0200cc01585568087197c142804504d60124337851901b6106c07886810a62010c14781c10522073407f83710ca20404068867906f60e5c05f40d189a6138c13e82c90bfa174c35983c109ea139431540c5800219ea061c37d003503061f3855f0e7501260e380488173134c28c8032814f11741fa4091820e191c13882948103086c32f40798b161b6429f870280b3134c02c407186b2102202fc21b021d016620e876880ab09e40ab404f84e61a1a024c51900bd00de13482fa806b106c2c44017806a1502006c51701a5002e17f860c800f11343a14001800e000421983f100160cbc00684970a62005c3dc812f01c61dc406782c306f21d640b98092802f001c005800d0a6200041358433009e1a0c26a8519002e19e41bc8759062e024c0b98175080a04142eb844d070a101c3b580ff0f91005e005800700020034027868304ca18fc28c826b01d6194419782cb00b208dc20381e5029e005a006c0070002013c005800d0a5200dc1ae86810a3a09ac04a80490cea01e42fc403788660204383863e801b002c0038001018a0154219804f006e0d7413586830cf2138c04a83790fc618ec31c85af0aa216542f08703041e1bfc0fc815f078a003431d8551012a0d740388845014d01c631d86330b2a174438184c30df900de0628433010209ac34186810c7e19e426a84e306fa1c6c01b87610fc60b8415b82bd0c7618cc1eb83d907ba165435980b701720244047807300e219bc390820f070600240a7867502a6063c174405580aa0314135868309c61d5436587e280ab001c04082cb018a0004219832f05921a0c34084d509c6121c20e826b104a03440a9866f0582053c2f24001800219fa024c0f301d219440e5810700fa0292006c6c3001a01542ad4001801600042948007065e01240608439018619e41bc831701260b74384885a8187002c294804f06d202543aa85e30bb616542e887210b4619d403e810a8183135c027800b064a045c1f385290d02121c20b826b0182132427687030cea162c09c80e90b4a1a8a060c26b0d0214a43f185bd0c6e07dc303867501ce03a2057c43d0935012600580070182045c0058007000202bc33c800b0a521064164804904d608dc340803b0be613f422680a0815f14a438d863e80930d6c164868104d60aa420c83e7009e121c01d82d10b4a17cc31884a10141000633f8683015e030c27184d7000e10e4005853102ca013c1f3826b064a03942de8247080e07e40fd804900021e6a072c0070872002c29880e502061ab2024c1e507ce135c0b2832f064a16f40fc81fb000219e418b82dd012612ec23a885a80030d7420c80ef00020122081c00b065e016433c831705ba024c0ba802f058d0396005837900b219e2000c0210001030e00580070183099431f40af8d020cbc387867f0d060314057400d82060032057c45509c6001c0058487082e0f9c13586250c6618dc2fa860701420fd4252867905460c1c21e837905b90206110863e80af0d6c2d1402b806608dc12484070c7e19441be80050246020405c80c3005604340044033890e1154271872f0c421b64135850a800f197c02b800b0a52047c1bc8285000e10c406f831700c218f423684d905c212d425d8033032e06c40f940078016047c197800701820182003c0570016013c003852901ca08dc057813e81cb00fc33a4007865e001a01fc5250d01001e294803f09fa039422681c70e1e19fc34081430a3a1094003403f84aa1c3c33f868101f219bc28e8425007d050611b87de827f08dc2e0813f0fda13fa09fc3a908fa140209cc23701e6124c07241358a52200a08fc0df0016015c294832f1006015c33c800b009e108433f84d70552) (q (ReplayFast.packedGroup 6 0x145c271843909c20d5c34482c90ff219c420c84c10d261cbc067844d003101a6034867a80db0a641508297037606da035c25b0b7501a610f83770b8e1a02033c68304861942031c1d102d900e627d803907fe13e41a0406189da1efa012c025022202a2027c517009d017e031804d06360842027c38d09aa138c1de8325000a02543e786ff04f609e408885e30bb6156c2ca85d107d601fc01540498bee13ca00ac0150169011e1de8354808b120c022403f84fe112201dc07d0da100e627f84fd0f5a0e7423340378bf6162c243841f02b61582019c07d09aa2162017c327067100ae36187d10aba04dc106402183fa060c394401b802e1f041fd883d07e900662018404802f0e243da400786c21b4a002c09506c2006a000c02b018a00143ee80070002149c373806c800309ac00b851f0002001c04d802100961a0404a8361077a1ccc0cf86cb0d4d005e01580c5000a1f7433e40058002001c04d80210096001433e80390d05001600080c506e6008421e8005057210d416e86f30e8e05cc1ec84e0800b03140008373004210f401580050d020c5c29887590126005c16e802f02e205d40b982b5097612e4223849508fe06d409d8019008d0016062867f0d0602e4002855680370ef400d4021800200cc0628373050a001c04d82230cd600dc040802104d6036c33e8681000e073c36b85a50db21cca010c6670a3e0d841de8020806700ec01b8007010200ca01dc007006e020433e803986c200ea009c37308620ae416f82dd00ca00e400986fa806f001c000809b00c2037c32f40338d3619b428f836102b609ac04a819f041d00ae0198237005500ce0008379000e026c14280c5006e14a41d280330d020c5c030836d002e03d406c86e4806703140008037009219fc003809b092e14742438417007e012c135803300f219d430580e70a8900fe28e8497046e001c040865f007e19d412a82570a8a19440738499012100de062800106f208dc01b804f0d020c5c216404f846e031434184e30a320004003809b092e013c025826b0fc602bc31d86750b2a184a027c001046e031401b84310792013c24b80f90cbe000415c868309c6146411b80070ca2191c2d286d90fc609bc2d586070b5215ec28c8487083e129c255844d08b2102c09e805e809f0e9c3a340378d0614640008379000e026c24f80370d020c5c21b85310eb20184170821302ea12ec25c826b089a120439780790c4100de34180b90cfd008613580950037067c38182ed1015000600d8007006e0004033804f0c7a08dc010404f80d20212000c001006e10cc062826b0036001c142852906de02b41d282350e6e1f7435586e5068211dc20080750cea098406c83e107ca0edc190806500d605e40a98117009d01d605681170a521b9403a82850e6e02b407986790d0203a43288363012a072c05240378036001c01b80690cea034c03387c50cf9021606d8681010a19e433e811308d21bb4061406980d2149c304806d80ce19440108245046e16ec3374069810e19f2033c09b046619f201bc0c50162006a019c61309da163c31a87e2800309ac00d8007000200dc33a865f043601a4033863d046e00cc0364067810a036c34080670cf101a6034821b018a1f7411b803e80d302b409a40378cbe031433c8037010a086c03485270c7a1e8c3048237070a034c32c82910b5a17b4369867c80d31a0401b80db010a019e10d80d0806f14a41d286ab02821e8c33c8117089a1a0410d8429039e0a3c2d58607090e129a000c26b0036001c05f86750cf2000432f403390961c02000c0690002034c24b8033022619f2019c0810cfa00dc070823900cd000601380690a4e125c0008081017e02ac33d836f074a0d8c01980ff020e0a2c1f283070cfe038421382c905aa03da019c0010cf6009c29383a5050a19fc30a84ff01ba097c01982608157009c0348527092e000404084ed0cf60dbc1d28363015603fc08383e1076e143431d85af0f66038632b865081570e9429384ed015618541484069810201a404286810cbe036c06840698cbe009c0628363022e020434083a506de14a427681cf00d203fc1f083b70a1a18ec2d78615051d02ae1d2836f0a5216942d486d90ace143405583b700ea0f7c40783150fd61aaa034c3a506de14a414985a50b521b642b3850d01560edc03a83e107be0d2c17a8069064103760e3828d01ed02fe33c80c5016202fc069c51f0cf902fe06280b101a6149c3048659017e1eb427e84ff08c60e7417440d3818a02c404280db01a619e206dc51f0a3a1a62069c6810cbe0204068c67d077a044c1c040c389a219f205fc2370102019c2a240b18a520dbc10440678cbe19fc21380270286019a00dc683000e006c1428737010a19f401dc4e30a3209ac04a83bd0076217a042c36306c21a2a036c64d0d1501161f6840c8037031400d8007050a021439b80450cea155c135836f09c61464309858b0b1e169431a874d05221f8c3be865101fe14c41db882e808b19e4022800584920014203404586de09ac14287370a3202bc340853106c60b2402285a50c420a4407f81070ca20e9c00c83e100da0edc22686cf0e5d011604a8044815f09ac27185190c4a18ec2d782bb0522072c083866f000b001432840a5820e0292042c0c506de006c003809b050a197c111883101bd) (ReplayFast.packedGroup 6 0x19fc1658681010e02bc2be80c10bfa035c33d402180021bba00fc2630cfe127c0008677002a02d4299801b800e0b2c0434015800e0f9c27182c9002a1a040078515013100561f3821f09c21054003849701b6000c32f82a906b60c941a9827d005a05142fe81fb0035001e0038013800219da003c679000e017429980db0cbe084c036863f086e017c04a830701860d841de8021002a19fc009803f0cf6178c2a885950f2e007a00ac0290b22005406c402988360ef41b0809502b6083408c80e50bc615442bf879700c6008e3e887b6802b122c20d83bd06c202540ad858d0b22164c2c785970bea15342b485e10bda18d403187970dfe0d4404b867b0982133c195801504f61edc28286eb0a7a0f34179865c802b14cc30c868300d61c5c337865100520054226819b0ce9008631f80950cbe09e424781190b22164c30085e1006a00fc33f40078cf21a040038213043e087431f865f02b6107c010867f0862121c02680130cf602541ae80370ac615dc2e78023003e16442c986010bc21b14363803f099a13141f783ed076e0ef403381a50386015402881690a2a037c09e868301a61e64202401f82b6083408c81f904f209ec3db801f106d019e1e2835d018a1b0c2ad404d89b6001a010c007043a197c340821f0c7e084c1f3841f02b6032c04a86050fce16542bf81fb03f2046401180630a7a1eda003c681000e121c14286ef09c602d42898679077a1f34010863b0c6618e433a85950ba2178413980670cbe013403c863f0096202a010c681000e121c14286ef09c602d428986790f9a18ec31986390c6e16542e885f50bc217b4300802100ce197c048845507ee1e340bb854a8123197c05a83bd050a1bbc28986790cfe01e431f804b06c2202c37f86b904c619ec32887470de2093c224829c80f3197c33c809b0ec2037415184d5064a0e341ac833480cf121c27187cd0c6e180401086390bda178431986b30ba20ef40b280cb083e1b1c362867f099600fc033867b071a0d643ad872d01660f3a033c0e7013e1bc201fc63f00261bfc33d4021887a10c432f80cb0cfd001e340867909c210f4218865f0cfe032c2fe86030bea17b40338683015e00fc25e84ed005219d4337825100ea008403c8091070a146c07f80070c7d00fe270843d0cbe10c433f80670d06032c2ff86350c0a1654243815b015a008433a8273012621ac288863f011e0edc06880b705b60382010c251033601d43d6802101a60ba405f803e815b146c3e64067819617fc31a848709c6032428a87cc80bb14cc0de401b8ba217d400d404d88aa134c27384ef050a059420b804d015a019c2b586210c521b6430384870a1609d413b805c815b031c10e84d3009a1944337825903c202b420b83e708aa139c07585f30c1618841fa871f09e60a8c33c8385071a19ec1b9834081d7121c36c8060815b02d4056404d84e60132057c44d08ae13f412d866e814f0e1c19a401b814e006a02ec4a700ba1292056c0af0541017602e81d4813b02b404e40e9883e1e0a06dc21d0e49003610f800d100503260ad8455084a138c28a80cb059a17ec2ff83850c1618d406d4043890e145427182c9082620941318279053e06fc02140c18176078a016c02d0181013628a82a70099025e196809706a1016e1c685cf0bce1d6c02d83cf01920452073c3750d49016e02d83ce81cb133c103835081bb19ec31f865f0cf2203433f405b80b60f32031c14502d5008e011806281b7121c3d584a5076e0c1c06e40d98c0200d2028c0d901b6014202fc2dd05c2017c092406580ca0382062c32505de1e1a05fc0c501b60382010c4ff01a602fc01083c6813b02ec27f401b89a6006a00ac23f0029010e28a8042809f027402740598a2a016201cc52b007100961b5802480db14cc03640e387920c7a070c3e30cf9037e1f0867c81bb0f7c33e40db825a19f206cc11d0cf9034e1cc867c81a304ac33e40c5863219f2061c3170cf902fe1ea867c817b0eb433e40bb874a19f205cc37d0cf902d629a867c81630dbc33e40af824e19f2056c52f0cf902ae1bc867c814b19d4048c24d0121027e1c2877e812708640eb402181fa0a6a00ac021002900e61bb803900d1024603c80310236161a00ac23f002901261c6852109aa108c15484550122131c265804881230aa426b83650a420e340a481df0669022e0888130810b10cc270404d89ce0132041c3c90a71020612884fe80f30a8414d81e704fd01d6128861c80db087c0064069843e0ddc270404d84820582002c51b000900f6269845508460fd2018c2a1053204a413f401589da08a439480bb017a0602001c0310d02000c33d401180222172006c4370df1000e299821f06ee13842158437000600541a080830116105433f83e7001219e432f82c904fa17f430185f50bc20134006868302560e8c3a4866f0e7207a4232803d05420a7c182824d036603ea026c133074a01ac1d7839d0cfa19bc174835f077a050c21f804707720d3c04b84c103720fea00ac08b058a0cfc38482f50a6e19fc006c6830cfa19e432f827d0daa0032001c09f068e000c00a403180d200c443a8377043e138421c86808063087c14286850d2a1c6c0f7843904ca01b428484b9063e01340ed8031040501b610f871b03de10e4132806d0d22120411b86970a2e1cc431986b3077a))) (q (q (ReplayFast.packedGroup 5 0x6c0078045058205ec33a84bf098a052c13980090a2201bc1e080670ebe1caa008c005083a121c0008677005202d4165821f004202e406884e108660b2432f815b01d2010c30186830bc200ac33d804100a6023c1db80b700ca0042015c0bb007100a615680048047083c011820c803f19d40028755000f000433b8007016a00142ed85d100361a0c0198651003e009e326865e803f0874046401b800219dc05a8005033601d406980bd0f32194433f807d00ad001e00280010cee0ef402786ff0d06178c2ec825100ea15442f383850076035432885dd0d01001600086770cf2001c00f8373015618fc33d83bd000a19fc02780950dfe1a0c37785e30aa2165400d803b0e42194433a8081095e066a00dc04b05ad00160008677004e1a0c01484ed0cea094437780070cf20dcc33d80ab003613a427584d7064a0ef400f863f06ae025437f85e30bb617642a885d10bce1e4c19a8651055e17742d886810a360f6c002808b0f6d00a60138683000e19e41b9867b09ae0c9405583bd003e18fc1ab80010cee025437f85e30bb6176436485510b2a17442f386350f26194412e85dd0d02146c1ed80050f5e02b404581ab04f61edc24285490dd6194c053802f056200aa013c0070cf20dcc33d801f0c7e013c055401f8cf20dfc003401b870a0e3c00f401785520c942e885f500ae0cd400b803d00fe01dc1c987c08027006c00940218172000a00dc683003602e4058863f0cf6008405e865100fa0332010c01b016219ec05c863f00421a0c066807d003f1c54328401b87e21a0c001863f003e00a4013801b0cbd00a612d809c804f086401380bb084619bc22b81c9028603dc2bc85f5108e055200fc0210d0619ec00f84ff0d0619ec1f880030c7e096c337801b0cbe0b5c01381c90c4d007e1f880030c7e0da415480210d060e1405e865100fa02bc19b85d50d5e0282005c01b0cbe002c064867e8037001c33f8423092e002c0008677000618fc10e848700520d8c04a857d0d0619042ff84e308aa145402c860b0c6a1f8c11b84a704c6051a005c01f002a006a001c0030016007e05a80128017001c33f80030042005434080490cf60c2c22a849f09de144c165808309c6087c1af83bd0c460e141c88651024220cc044807300160d0a00ac5330025000e00f80010cee087c06d84e10cbe0054341800304e619d4128819b096200c200ac67f000219dc003827d0bfa17d410f849f0a46005433782730149007e00f867f000e0b2c34080010cee087c01480870d0603443f88058803f098c00f86830042000e33f8007000219dc10f8029092e036c03580030cbe19bc0a183528053) (ReplayFast.packedGroup 4 0x87406d81ef02c602c43ec867b02a620d4077400b80121a0400a80010cee001c33f83e7000a106416583bd0c9a0254051865f0ae6120410e81ef02a612e428481db01c5001e0048681002a001400086770856001c0058357001e08740f782c9001a18fc0b18095008e178c2a88595004a1c8433a808d0ca2042436880a900f600740be81530045003600380090d02000433b83bd002a033c2158005059601a433d800d0032014c341844d0bb6138c28b838d09aa186a007c00b06ae001c000867700121a042158015000a0b2c32f800f0c7e01a4401867b02b61a0c1de832509c6145c076818700a608c40d585d904f6016a007c65f0c9a0012005c0010cee0024340842b002a002c0024007800219dc00486810856005400280070017036c270865f043e193431f400780121a0400280b9016218fc33d864d012a197c0b187550bc6001c2ca87210ce900260148005002218fc004867f0026127c0058357016219ec2be80170bf90026008863f000a000433b8029016a002433d80b1004e08740424009802218fc002841d090e002434184e30a2a1d5404a86c9008218d4030850b0402007a004c0110c7e0014013800500520b24008863f06d2107424380010cee0b2c10e84330eaa02542ed85df0d9201042e885b90c0218d40a9815d02be)) (q (ReplayFast.packedGroup 2 0x9a001c0090d02000421c865f000e19fc002802100060ddc1ab867b0592059c0384001800e19fc1f38005083200243408015000219dc005863f0042000c03483570cf60ef416482a9064a01c43b685df02ce0c1c300865f081a07bc3bc400b80121a0400a80010cee0014003867f0832026c005864d0cbe) (ReplayFast.packedGroup 0 0x1863f000a002434080010872)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1569687 : (runProg 6 (evenMask 217) (s1569687,get4 s1569687 0) p1569687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h27 h90 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have u63 := (R (R (R Z4033 u26 26) u90 90) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1569687 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u27 Z1346 27),Z2586,Z3789⟩,⟨Z467,(R (R Z1604 u91 91) u127 127),Z2806,(R (R Z4030 u26 26) u90 90)⟩,⟨Z761,(R u101 Z1939 101),(R Z3208 u125 125),Z761⟩,⟨Z1025,(R u101 Z2304 101),Z3519,Z1025⟩⟩,⟨⟨Z156,(R u124 Z1440 124),(R u51 Z2657 51),Z3873⟩,⟨Z558,Z1658,Z2875,Z558⟩,⟨Z796,(R Z2060 u103 103),Z3278,Z796⟩,⟨Z1127,Z2365,Z3604,Z1127⟩⟩,⟨⟨Z287,Z1509,(R u37 Z2703 37),Z3945⟩,⟨Z628,Z1758,(R u57 Z2917 57),Z628⟩,⟨Z871,(R (R Z2164 u105 105) u122 122),Z3322,Z871⟩,⟨Z1187,(R u63 (R u43 Z2394 43) 63),Z3663,Z1187⟩⟩,⟨⟨(R u71 Z365 71),(R Z1547 u90 90),Z2780,Z3984⟩,⟨Z702,(R Z1869 u99 99),(R u124 (R Z3104 u122 122) 124),Z702⟩,⟨(R (R (R Z968 u67 67) u91 91) u115 115),(R u43 Z2230 43),Z3390,(R (R (R Z968 u67 67) u91 91) u115 115)⟩,⟨Z1219,Z2484,Z3722,Z1219⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u27 Z1363 27) u59 59),(R (R Z2592 u113 113) u122 122),Z3823⟩,⟨Z479,Z1617,(R u63 Z2815 63),Z4105⟩,⟨Z771,Z2025,(R u63 (R Z3232 u59 59) 63),Z771⟩,⟨Z1054,Z2335,Z3550,Z1054⟩⟩,⟨⟨(R Z164 u3 3),Z1470,Z2666,Z3877⟩,⟨Z571,Z1726,Z2883,Z571⟩,⟨Z801,(R u57 Z2074 57),(R u124 Z3302 124),Z801⟩,⟨(R u7 Z1145 7),Z2369,Z3616,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1516,(R u101 Z2736 101),Z3954⟩,⟨Z664,(R u51 (R u43 Z1773 43) 51),(R u57 Z2925 57),Z664⟩,⟨Z891,(R (R Z2168 u105 105) u122 122),Z3328,Z891⟩,⟨Z1195,Z2435,Z3689,Z1195⟩⟩,⟨⟨(R u71 Z369 71),(R u63 Z1557 63),Z2786,Z3993⟩,⟨(R u7 Z714 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u57 Z3116 57) 63),(R u7 Z714 7)⟩,⟨Z992,Z2238,Z3437,Z992⟩,⟨Z1223,(R u57 Z2493 57),Z3759,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u27 Z1367 27) u59 59),(R (R u51 Z2618 51) u59 59),Z3830⟩,⟨(R u27 Z499 27),Z1629,(R (R (R Z2853 u103 103) u115 115) u127 127),Z4133⟩,⟨Z776,(R Z2033 u39 39),(R u63 (R Z3237 u59 59) 63),Z776⟩,⟨Z1087,Z2345,Z3577,Z1087⟩⟩,⟨⟨Z184,(R (R Z1496 u89 89) u125 125),(R u124 Z2687 124),Z3881⟩,⟨Z589,Z1732,Z2898,Z589⟩,⟨Z809,Z2124,(R u124 Z3307 124),Z809⟩,⟨(R u71 Z1165 71),Z2373,Z3620,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1530,Z2755,(R (R Z3962 u26 26) u90 90)⟩,⟨Z679,Z1839,(R (R u57 Z2929 57) u59 59),Z679⟩,⟨Z906,(R (R u43 Z2193 43) u59 59),Z3339,Z906⟩,⟨Z1201,Z2460,Z3708,Z1201⟩⟩,⟨⟨(R u65 Z415 65),(R u27 Z1565 27),Z2792,Z4001⟩,⟨(R u71 Z736 71),(R u37 Z1912 37),Z3178,(R u71 Z736 71)⟩,⟨Z1004,Z2262,Z3458,Z1004⟩,⟨Z1227,Z2541,Z3764,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u27 Z1402 27),(R u51 Z2650 51),Z3854⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1654,Z2862,Z4149⟩,⟨Z787,Z2055,(R u63 Z3268 63),Z787⟩,⟨Z1121,Z2358,Z3595,Z1121⟩⟩,⟨⟨(R Z188 u67 67),Z1502,(R u124 Z2691 124),Z3885⟩,⟨Z598,Z1752,Z2910,Z598⟩,⟨(R u65 Z840 65),Z2140,(R Z3314 u127 127),(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),(R u43 Z2383 43),Z3656,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1540,Z2767,Z3973⟩,⟨Z690,Z1862,(R u124 (R u123 Z3084 123) 124),Z690⟩,⟨(R u51 Z924 51),(R u43 Z2224 43),Z3382,(R u51 Z924 51)⟩,⟨Z1209,Z2475,Z3716,Z1209⟩⟩,⟨⟨Z447,(R u63 (R u27 Z1571 27) 63),Z2797,(R (R Z4022 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u101 Z1934 101),Z3204,(R u71 Z745 71)⟩,⟨Z1019,(R u124 Z2266 124),Z3509,Z1019⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2564,Z3782,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z1347 27),(R (R Z2588 u113 113) u122 122),Z3791⟩,⟨Z470,(R (R Z1605 u91 91) u127 127),(R u51 Z2807 51),(R (R Z4032 u26 26) u90 90)⟩,⟨Z764,(R u101 Z1940 101),(R (R Z3209 u122 122) u125 125),Z764⟩,⟨Z1028,(R (R Z2325 u105 105) u125 125),Z3522,Z1028⟩⟩,⟨⟨Z158,(R (R Z1441 u90 90) u91 91),Z2659,Z3874⟩,⟨Z568,Z1712,Z2878,Z568⟩,⟨Z797,(R Z2061 u103 103),Z3279,Z797⟩,⟨Z1128,Z2366,Z3613,Z1128⟩⟩,⟨⟨Z290,Z1510,(R u37 Z2710 37),Z3948⟩,⟨Z631,(R Z1760 u97 97),(R u57 Z2918 57),Z631⟩,⟨Z877,(R Z2165 u105 105),Z3324,Z877⟩,⟨Z1189,(R u43 Z2395 43),Z3665,Z1189⟩⟩,⟨⟨(R u71 Z366 71),Z1553,Z2781,Z3987⟩,⟨Z703,(R u37 Z1885 37),(R u63 (R u57 Z3106 57) 63),Z703⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R u43 Z2232 43),Z3432,(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨Z1220,Z2486,Z3724,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u27 Z1364 27) u59 59),(R Z2593 u122 122),Z3826⟩,⟨Z481,Z1626,(R u63 (R u51 Z2817 51) 63),Z4107⟩,⟨Z772,Z2028,(R u63 (R Z3233 u59 59) 63),Z772⟩,⟨Z1056,Z2340,Z3572,Z1056⟩⟩,⟨⟨Z181,Z1473,(R u124 Z2684 124),Z3878⟩,⟨Z572,Z1727,Z2884,Z572⟩,⟨Z803,(R u57 (R u43 Z2076 43) 57),(R u124 Z3303 124),Z803⟩,⟨(R u7 Z1149 7),Z2370,Z3617,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1525 u26 26),(R (R Z2748 u113 113) u125 125),Z3956⟩,⟨Z671,Z1818,(R u57 Z2926 57),Z671⟩,⟨Z894,(R Z2169 u122 122),Z3333,Z894⟩,⟨Z1197,Z2437,Z3690,Z1197⟩⟩,⟨⟨(R u71 Z370 71),(R u63 (R u27 Z1560 27) 63),Z2788,Z3995⟩,⟨(R u7 Z719 7),(R u37 Z1906 37),(R u63 (R u57 Z3117 57) 63),(R u7 Z719 7)⟩,⟨Z994,Z2241,Z3439,Z994⟩,⟨Z1224,(R u57 Z2497 57),Z3760,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1394,(R (R u51 Z2619 51) u59 59),Z3835⟩,⟨(R u43 Z500 43),Z1631,(R (R (R Z2857 u103 103) u115 115) u127 127),Z4134⟩,⟨Z777,(R Z2034 u39 39),Z3264,Z777⟩,⟨Z1103,Z2346,Z3578,Z1103⟩⟩,⟨⟨Z185,(R Z1497 u125 125),(R u124 Z2688 124),Z3882⟩,⟨Z595,(R Z1735 u33 33),Z2905,Z595⟩,⟨Z811,Z2136,(R u124 Z3308 124),Z811⟩,⟨(R u71 Z1169 71),Z2374,Z3635,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1534,Z2758,Z3964⟩,⟨Z683,Z1842,(R u57 Z2951 57),Z683⟩,⟨Z917,(R (R u43 Z2194 43) u59 59),Z3351,Z917⟩,⟨Z1202,Z2461,Z3710,Z1202⟩⟩,⟨⟨(R u65 Z424 65),(R u63 (R u27 Z1566 27) 63),Z2794,Z4008⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),Z3179,(R u71 Z739 71)⟩,⟨Z1010,(R u124 Z2263 124),Z3469,Z1010⟩,⟨Z1229,Z2557,Z3775,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1411,(R u51 Z2651 51),Z3861⟩,⟨Z546,Z1655,Z2863,Z4151⟩,⟨Z790,Z2056,(R u63 Z3272 63),Z790⟩,⟨Z1123,Z2359,Z3596,Z1123⟩⟩,⟨⟨(R Z189 u67 67),Z1503,Z2692,Z3886⟩,⟨Z602,Z1753,Z2911,Z602⟩,⟨(R (R Z859 u89 89) u113 113),Z2141,Z3318,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1175 71),(R u63 Z2385 63),Z3658,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1541,Z2768,Z3978⟩,⟨Z699,Z1863,(R u124 (R u123 Z3085 123) 124),Z699⟩,⟨(R u51 (R u27 Z926 27) 51),(R u43 Z2225 43),Z3384,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1210,Z2479,Z3718,Z1210⟩⟩,⟨⟨Z451,(R u63 (R u27 Z1572 27) 63),Z2798,(R (R Z4025 u26 26) u90 90)⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),(R (R Z3205 u122 122) u125 125),(R u71 Z748 71)⟩,⟨Z1020,Z2267,Z3510,Z1020⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2565,Z3784,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u27 Z1349 27),(R (R Z2589 u113 113) u122 122),Z3792⟩,⟨Z473,Z1606,(R u63 Z2808 63),Z4070⟩,⟨Z768,(R u101 Z1941 101),(R u63 Z3220 63),Z768⟩,⟨(R Z1044 u5 5),Z2329,Z3524,(R Z1044 u5 5)⟩⟩,⟨⟨Z159,Z1447,Z2660,Z3875⟩,⟨Z569,Z1723,Z2880,Z569⟩,⟨Z798,(R u57 (R u43 Z2067 43) 57),Z3284,Z798⟩,⟨Z1129,Z2367,Z3614,Z1129⟩⟩,⟨⟨Z293,Z1514,Z2722,Z3951⟩,⟨Z635,(R Z1761 u97 97),(R u57 Z2923 57),Z635⟩,⟨Z880,(R (R Z2166 u105 105) u122 122),Z3325,Z880⟩,⟨Z1191,(R u63 (R u43 Z2401 43) 63),Z3666,Z1191⟩⟩,⟨⟨(R u71 Z367 71),(R u27 Z1554 27),Z2783,Z3990⟩,⟨Z704,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3110 57),Z704⟩,⟨Z970,Z2234,Z3433,Z970⟩,⟨Z1221,Z2487,Z3756,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u27 Z1365 27) u59 59),(R (R u51 Z2615 51) u59 59),Z3827⟩,⟨(R Z490 u90 90),Z1627,(R u63 Z2821 63),Z4110⟩,⟨Z774,Z2030,(R u63 (R Z3234 u59 59) 63),Z774⟩,⟨Z1058,Z2341,Z3574,Z1058⟩⟩,⟨⟨Z182,(R Z1494 u89 89),Z2685,Z3879⟩,⟨Z584,Z1728,Z2885,Z584⟩,⟨Z804,(R u57 (R u43 Z2080 43) 57),Z3304,Z804⟩,⟨(R u71 Z1158 71),Z2371,Z3618,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1528,Z2753,Z3958⟩,⟨Z675,Z1819,(R u57 Z2927 57),Z675⟩,⟨Z897,(R u43 Z2188 43),Z3335,Z897⟩,⟨Z1199,Z2456,Z3696,Z1199⟩⟩,⟨⟨Z386,(R u63 Z1562 63),Z2790,Z3997⟩,⟨(R u7 Z722 7),(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),(R u7 Z722 7)⟩,⟨Z995,Z2260,Z3443,Z995⟩,⟨Z1225,(R u57 (R u51 Z2499 51) 57),Z3762,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u27 Z1399 27),Z2647,Z3840⟩,⟨(R u43 (R u27 Z503 27) 43),Z1632,(R (R (R Z2858 u103 103) u115 115) u127 127),Z4136⟩,⟨Z779,Z2051,(R u63 Z3266 63),Z779⟩,⟨Z1112,Z2348,Z3579,Z1112⟩⟩,⟨⟨Z186,(R (R Z1498 u89 89) u125 125),Z2689,Z3883⟩,⟨Z596,Z1749,Z2906,Z596⟩,⟨(R u1 Z817 1),Z2138,(R u124 Z3309 124),(R u1 Z817 1)⟩,⟨(R u71 Z1171 71),Z2375,Z3652,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1535,Z2764,Z3968⟩,⟨Z685,Z1843,(R u57 Z2952 57),Z685⟩,⟨(R u27 Z919 27),(R (R u43 Z2195 43) u59 59),Z3359,(R u27 Z919 27)⟩,⟨Z1203,Z2465,Z3712,Z1203⟩⟩,⟨⟨Z440,(R u63 Z1568 63),Z2795,(R (R Z4018 u26 26) u90 90)⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z3180,(R u71 Z740 71)⟩,⟨Z1013,Z2264,Z3495,Z1013⟩,⟨Z1232,Z2562,Z3776,Z1232⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z1438 124),(R u51 Z2653 51),Z3866⟩,⟨Z549,Z1656,Z2866,Z4154⟩,⟨Z794,Z2057,(R u63 Z3273 63),Z794⟩,⟨Z1124,Z2361,Z3599,Z1124⟩⟩,⟨⟨(R Z190 u67 67),Z1504,(R u124 Z2693 124),Z3940⟩,⟨Z605,Z1754,(R u57 Z2915 57),Z605⟩,⟨Z864,Z2143,Z3319,Z864⟩,⟨Z1177,(R u63 (R u43 Z2388 43) 63),Z3660,Z1177⟩⟩,⟨⟨(R u7 Z344 7),Z1542,Z2770,Z3980⟩,⟨Z700,(R Z1865 u99 99),(R u124 (R u123 Z3086 123) 124),Z700⟩,⟨(R u51 (R u27 Z932 27) 51),(R u43 Z2227 43),Z3385,(R u51 (R u27 Z932 27) 51)⟩,⟨Z1212,Z2481,Z3719,Z1212⟩⟩,⟨⟨Z453,Z1581,Z2799,(R (R Z4027 u26 26) u90 90)⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),(R (R Z3206 u122 122) u125 125),(R u71 Z751 71)⟩,⟨Z1021,(R u124 Z2268 124),Z3512,Z1021⟩,⟨(R u57 Z1253 57),Z2567,Z3786,(R u57 Z1253 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u27 Z1353 27),(R (R Z2591 u113 113) u122 122),Z3803⟩,⟨Z477,Z1611,(R u63 (R u51 Z2811 51) 63),Z4073⟩,⟨Z770,Z2011,(R u63 Z3225 63),Z770⟩,⟨(R Z1046 u5 5),Z2330,Z3545,(R Z1046 u5 5)⟩⟩,⟨⟨Z161,Z1469,Z2663,Z3876⟩,⟨Z570,Z1724,Z2881,Z570⟩,⟨Z800,(R u57 Z2070 57),(R u124 Z3301 124),Z800⟩,⟨(R u7 Z1139 7),Z2368,Z3615,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z295 u69 69),Z1515,(R u101 Z2729 101),Z3953⟩,⟨Z652,(R Z1763 u97 97),(R u57 Z2924 57),Z652⟩,⟨(R Z885 u26 26),(R (R Z2167 u105 105) u122 122),Z3327,(R Z885 u26 26)⟩,⟨Z1193,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3670,Z1193⟩⟩,⟨⟨(R u71 Z368 71),Z1555,Z2784,Z3992⟩,⟨Z705,(R u101 Z1892 101),(R u57 Z3112 57),Z705⟩,⟨Z973,Z2236,Z3434,Z973⟩,⟨Z1222,(R u57 (R u51 Z2490 51) 57),Z3758,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u27 Z1366 27) u59 59),(R (R u51 Z2616 51) u59 59),Z3829⟩,⟨Z493,Z1628,(R u63 (R u51 Z2824 51) 63),Z4112⟩,⟨Z775,Z2031,(R u63 (R Z3236 u59 59) 63),Z775⟩,⟨Z1067,Z2342,Z3575,Z1067⟩⟩,⟨⟨Z183,(R (R Z1495 u89 89) u125 125),Z2686,Z3880⟩,⟨Z586,Z1729,Z2888,Z586⟩,⟨Z805,Z2117,Z3306,Z805⟩,⟨(R u71 Z1163 71),Z2372,Z3619,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1529,Z2754,Z3961⟩,⟨Z678,Z1831,(R u57 Z2928 57),Z678⟩,⟨Z903,(R (R u43 Z2191 43) u59 59),Z3337,Z903⟩,⟨Z1200,Z2458,Z3707,Z1200⟩⟩,⟨⟨Z387,(R u63 Z1563 63),Z2791,(R (R Z3999 u26 26) u90 90)⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),Z3158,(R u71 Z733 71)⟩,⟨Z996,(R u124 Z2261 124),Z3452,Z996⟩,⟨Z1226,(R u57 (R u51 Z2503 51) 57),Z3763,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u27 Z1400 27),(R u51 Z2648 51),Z3841⟩,⟨(R u43 (R u27 Z509 27) 43),Z1653,Z2859,Z4138⟩,⟨Z780,Z2054,(R u63 Z3267 63),Z780⟩,⟨Z1113,Z2356,Z3591,Z1113⟩⟩,⟨⟨Z187,Z1500,(R u124 Z2690 124),Z3884⟩,⟨Z597,Z1750,Z2907,Z597⟩,⟨(R u1 Z827 1),Z2139,Z3310,(R u1 Z827 1)⟩,⟨(R u71 Z1172 71),Z2382,Z3653,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1536,Z2766,Z3971⟩,⟨Z687,Z1859,(R u57 Z2954 57),Z687⟩,⟨(R u27 Z922 27),Z2223,Z3373,(R u27 Z922 27)⟩,⟨Z1205,Z2469,Z3713,Z1205⟩⟩,⟨⟨Z444,(R u63 Z1569 63),Z2796,(R (R Z4019 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),Z3181,(R u71 Z742 71)⟩,⟨Z1018,(R u124 Z2265 124),Z3508,Z1018⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2563,Z3780,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨Z155,(R u124 Z1439 124),(R u51 Z2654 51),Z3868⟩,⟨Z552,Z1657,Z2869,Z4163⟩,⟨Z795,(R Z2059 u103 103),(R u63 Z3274 63),Z795⟩,⟨Z1126,Z2362,Z3602,Z1126⟩⟩,⟨⟨(R Z270 u5 5),Z1508,Z2700,(R (R Z3942 u26 26) u90 90)⟩,⟨(R Z621 u5 5),Z1755,(R u57 Z2916 57),(R Z621 u5 5)⟩,⟨Z868,Z2161,Z3321,Z868⟩,⟨Z1182,(R u63 Z2392 63),Z3661,Z1182⟩⟩,⟨⟨(R u71 Z361 71),Z1546,Z2771,(R (R Z3981 u26 26) u90 90)⟩,⟨Z701,(R Z1868 u99 99),(R u124 (R u123 Z3088 123) 124),Z701⟩,⟨(R u51 (R u27 Z935 27) 51),(R u43 Z2228 43),Z3388,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1213,Z2482,Z3721,Z1213⟩⟩,⟨⟨Z455,Z1582,Z2804,(R (R Z4028 u26 26) u90 90)⟩,⟨Z758,(R u101 Z1938 101),(R (R Z3207 u122 122) u125 125),Z758⟩,⟨Z1022,(R u124 Z2269 124),Z3515,Z1022⟩,⟨(R u57 Z1254 57),Z2579,Z3787,(R u57 Z1254 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1569687 ok1569687)
