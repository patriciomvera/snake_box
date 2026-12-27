import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17249050849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782949) (lf 92369446043676) (lf 2751782949) (lf 2751782949)) (lf 119311039013001) (lf 7181475939)) (node (node (lf 5436088337) (lf 3440941) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 13893025846) (lf 132503030849705) (lf 132503030849705)) (lf 5839167571) (lf 16040943787)) (node (node (lf 88520954929301) (lf 3359063) (lf 88520954929301) (lf 88520954929301)) (node (lf 94905178124558541550665754) (lf 125358553464916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709622509781) (lf 62129722499121)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 12819341489) (lf 123709890928797) (lf 17181909208))) (node (node (node (lf 1368199) (lf 3424517) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 1925339) (lf 15839568068)) (node (node (lf 82814444134824463330082835) (lf 3178809) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 12544182333624451366932) (lf 59930162339885)) (node (node (lf 50029725442067) (lf 3539297) (lf 50029725442067) (lf 50029725442067)) (node (lf 68723570860061) (lf 138553498501216) (lf 68723570860061) (lf 68723570860061)) (lf 136904298930377) (lf 1153054011731607728)) (node (node (lf 123705863954585) (lf 12214919222) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 53332690034719) (lf 17114816731))) (node (node (node (lf 756688309946753158) (lf 3293455) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062952877965025450) (lf 98967589650476) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 15906480269) (lf 135255433986214)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (node (lf 103366241173652) (lf 15436636262) (lf 103366241173652) (lf 103366241173652)) (lf 103367511432038939215151174) (lf 9298240007368016167116)) (node (node (lf 85837127663781805736280084) (lf 3211631) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980091061) (lf 104576584825608357357961242) (lf 2056403)) (node (node (lf 6644129827) (lf 15033491552) (lf 6644129827) (lf 6644129827)) (lf 125907840344261) (lf 9371954918371161129118) (lf 1139548160517701820))) (node (node (node (lf 385055) (lf 3211553) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 12080242740) (lf 11745452199) (lf 11745452199)) (lf 53331750363153) (lf 66527500738633)) (node (node (lf 100615985504407) (lf 3440973) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 136352864600136) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332287348809) (lf 110621361574202983892762670)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 68725987057741) (lf 16712130791)) (node (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (lf 44535120453701) (lf 123710025212065) (lf 9445881521099734106302)))) (node (node (node (node (lf 4630618117) (lf 17248952545) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 13087506460) (lf 97318121824393) (lf 97318121824393)) (lf 972888033719779464) (lf 1876069)) (node (node (lf 11879456909) (lf 3211569) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (lf 5839151123) (lf 62129722712109)) (node (node (lf 119307280507017) (lf 3490135) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010609527555859234970) (lf 138552693194836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 123709622509769) (lf 13577312605488510795824)) (node (node (lf 18144022470681) (lf 3473791) (lf 18144022470681) (lf 18144022470681)) (lf 17248542881) (lf 121510330736797) (lf 8389615707))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 109962437656616) (lf 26941055131685) (lf 26941055131685)) (lf 6241755205) (lf 1892455)) (node (node (lf 29139004465171) (lf 3522875) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550840499) (lf 13422362691) (lf 12550840499) (lf 12550840499)) (lf 121510330785941) (lf 132507057873069)) (node (node (lf 10404369013426501148690) (lf 3457381) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570745373) (lf 136354743648356) (lf 68723570745373) (lf 68723570745373)) (lf 9150593986187843240136) (lf 974931)) (node (node (lf 123705863938201) (lf 1105987) (lf 123705863938201) (lf 123705863938201)) (lf 1728707) (lf 69825364451415) (lf 9372081034554964132026))) (node (node (node (lf 24740957921293) (lf 3227927) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 109962706092076) (lf 4228259887) (lf 4228259887)) (lf 909391) (lf 66527500755045)) (node (node (lf 116560313385109) (lf 3342663) (lf 116560313385109) (lf 116560313385109)) (node (lf 1499191) (lf 16644595832) (lf 1499191) (lf 1499191)) (lf 119311441649815) (lf 9298226494919463764140)) (node (node (lf 121506572230805) (lf 3342703) (lf 121506572230805) (lf 121506572230805)) (lf 103915996946589) (lf 14832853147) (lf 2023543)) (node (node (lf 55528357404707) (lf 16107044871) (lf 55528357404707) (lf 55528357404707)) (lf 1026932878649893058) (lf 53332690051105) (lf 14093884496544902529118))) (node (node (node (lf 1433745) (lf 3522851) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 101553901283135817486237712) (lf 66528037642281)) (node (node (lf 819742003801809030) (lf 3211601) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691323417) (lf 14228774996) (lf 3691323417) (lf 3691323417)) (lf 48934106505241) (lf 140203907735727)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 12819292335) (lf 51132995575837) (lf 17114783959)) (node (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 57729796874311) (lf 141302345474265) (lf 141304359002361)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3195139) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 96768366002312) (lf 123155772080156) (lf 96768366002312) (lf 96768366002312)) (lf 12175328519692063703106) (lf 59930162274341)) (node (node (lf 14026940553) (lf 3424565) (lf 14026940553) (lf 14026940553)) (node (lf 132503030800529) (lf 138550679928886) (lf 132503030800529) (lf 132503030800529)) (lf 14698602707) (lf 68727060930661)) (node (node (lf 720660063086346376) (lf 3293535) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224218816401005428890) (lf 126458199326806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 119311441666201) (lf 132507192107217)) (node (node (lf 53328528777241) (lf 10201653272) (lf 53328528777241) (lf 53328528777241)) (lf 140750240579760) (lf 8265136760400524181660) (lf 8523833403))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 117659019165736) (lf 59926403915789) (lf 59926403915789)) (lf 14027432133) (lf 108203214782563847118798918)) (node (node (lf 29139004497941) (lf 3326271) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187605) (lf 1695939) (lf 3557187605) (lf 3557187605)) (lf 121510330671253) (lf 139104396091621)) (node (node (lf 119859250970779) (lf 3408231) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107357) (lf 138553901154406) (lf 12685107357) (lf 12685107357)) (lf 9150593986187843141784) (lf 1007667)) (node (node (lf 123705863905425) (lf 1695751) (lf 123705863905425) (lf 123705863905425)) (lf 55531042054213) (lf 123710025195735) (lf 1711436586065559612))) (node (node (node (lf 95118293082253) (lf 3490073) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 131952938975276) (lf 7449468971) (lf 7449468971)) (lf 1958095) (lf 62129454243913)) (node (node (lf 47830433718291) (lf 3457353) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691307031) (lf 17047249022) (lf 3691307031) (lf 3691307031)) (lf 9076770979996205891734) (lf 69826572574827)) (node (node (lf 103914386137229) (lf 3457393) (lf 103914386137229) (lf 103914386137229)) (lf 9298010295745849426076) (lf 68725987057755) (lf 8121147447)) (node (node (lf 55528894308389) (lf 16912449543) (lf 55528894308389) (lf 55528894308389)) (lf 98530627489893313900199942) (lf 12986944728738600517712) (lf 14093884494345342271550))) (node (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 123709085524113) (lf 7315742763)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120606761) (lf 15301640271) (lf 8120606761) (lf 8120606761)) (lf 53332287332377) (lf 9372026984762365821102)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 17114325151) (lf 123709890978005) (lf 16577650871)) (node (node (lf 100617059377319) (lf 117657945423896) (lf 100617059377319) (lf 100617059377319)) (lf 99135754527527676485877828) (lf 123709622460577) (lf 141304358904033)))) (node (node (node (node (lf 319495) (lf 3293443) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 138548935098396) (lf 32438613270563) (lf 32438613270563)) (lf 1925325) (lf 13134568224772871192612)) (node (node (lf 7674638256168252833928) (lf 3359031) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 109963645616186) (lf 3691421747) (lf 3691421747)) (lf 51133264076869) (lf 68727060930605)) (node (node (lf 972865490711117960) (lf 3408225) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33539064504349) (lf 139652339056726) (lf 33539064504349) (lf 33539064504349)) (lf 123709622493337) (lf 1153054011731837136)) (node (node (lf 10625756950164884619280) (lf 11543830572) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 140750106263712) (lf 9298167940976408625308) (lf 16980599019))) (node (node (node (lf 92919001391241) (lf 3162383) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238057828838834188) (lf 131952670539816) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14832738501) (lf 108203214782563297027211302)) (node (node (lf 46731190509573) (lf 3195205) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557072917) (lf 14362894422) (lf 3557072917) (lf 3557072917)) (lf 990909030104334484) (lf 139104396091565)) (node (node (lf 15944730714125) (lf 3539303) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (lf 6241869851) (lf 13651140118577370775602)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 55531042021381) (lf 140202833862815) (lf 139105067180253))) (node (node (node (lf 112161730035853) (lf 3277083) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 62128917192781) (lf 57731273269289)) (node (node (lf 47832447049751) (lf 3244363) (lf 47832447049751) (lf 47832447049751)) (node (lf 855784546461073558) (lf 123158724870216) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332287348821) (lf 69826438324327)) (node (node (lf 6936696433977169445004) (lf 3391859) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705567) (lf 68725718605853) (lf 7986798679)) (node (node (lf 55528357404677) (lf 85772107743256) (lf 55528357404677) (lf 55528357404677)) (lf 7896134315035445444742) (lf 12986944727638820388896) (lf 140204578693311))) (node (node (node (lf 5435957261) (lf 3522857) (lf 5435957261) (lf 5435957261)) (node (lf 62125695639569) (lf 12214362166) (lf 62125695639569) (lf 62125695639569)) (lf 8265082710607389065360) (lf 109412288176133265261609002)) (node (node (lf 2214797333) (lf 3424597) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058061565992) (lf 16913129596) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 66526963769417) (lf 62129856946225)) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 121510733455517) (lf 140754200477912)) (node (node (lf 819750800968704134) (lf 131951596797976) (lf 819750800968704134) (lf 819750800968704134)) (lf 119310502125765) (lf 9445746397716005126304) (lf 141304224751841))))) (node (node (node (node (node (lf 1589382) (lf 141303956250849) (lf 1589382) (lf 1589382)) (node (lf 22542605918217) (lf 98966515908636) (lf 22542605918217) (lf 22542605918217)) (lf 972891882211819716) (lf 6778806307)) (node (node (lf 5436219409) (lf 3457325) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 116560447045686) (lf 16174686383) (lf 16174686383)) (lf 6107603027) (lf 1941613)) (node (node (lf 84122774184073) (lf 3408215) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 126458065109076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 119311441764553) (lf 13577312605488510992464)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 12819341473) (lf 123709890863261) (lf 2056315))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 128654538801323) (lf 102265856147496) (lf 128654538801323) (lf 128654538801323)) (lf 1053962173398220994) (lf 1876164)) (node (node (lf 1220629) (lf 3277113) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (lf 12544200348022960848916) (lf 68726792233005)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661785629) (lf 139653010145376) (lf 33538661785629) (lf 33538661785629)) (lf 123709622395033) (lf 1153054011597390000)) (node (node (lf 15100813471) (lf 12482723847) (lf 15100813471) (lf 15100813471)) (lf 811075) (lf 69825498701911) (lf 17114816699))) (node (node (node (lf 900803498022609030) (lf 3326223) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877965025420) (lf 100067101294636) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 663631) (lf 1108016365720617126)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162708) (lf 16107044931) (lf 12148162708) (lf 12148162708)) (lf 103367511432038939215151126) (lf 9298240007368016167084)) (node (node (lf 85837127663780156267462668) (lf 3244399) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12684992669) (lf 14967087323) (lf 2056371)) (node (node (lf 87650737709102135901454371) (lf 15301640199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125908377215173) (lf 9371950412022486253726) (lf 1153060608667254972))) (node (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 13893009460) (lf 12819226795) (lf 12819226795)) (lf 62127843385361) (lf 66527500738601)) (node (node (lf 118208171548823) (lf 3457357) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421737) (lf 138551887888456) (lf 3691421737) (lf 3691421737)) (lf 66526963769431) (lf 132507192090855)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 12819325103) (lf 53332555702301) (lf 16712130775)) (node (node (lf 56627600613411) (lf 102264782405656) (lf 56627600613411) (lf 56627600613411)) (lf 48933166964805) (lf 123710025179297) (lf 9445881521099733975230)))) (node (node (node (node (lf 2483200005) (lf 9482770506747171700960) (lf 2483200005) (lf 2483200005)) (node (lf 96768366002312) (lf 109961632350236) (lf 96768366002312) (lf 96768366002312)) (lf 972891882211819656) (lf 57731139264581)) (node (node (lf 14026940557) (lf 3326257) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 126456051843126) (lf 16174686381) (lf 16174686381)) (lf 102157552558725185994768402) (lf 68726792478821)) (node (node (lf 88520954912905) (lf 3359067) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029098) (lf 139652204838996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 136904298930391) (lf 13577312605488242360368)) (node (node (lf 53328528793629) (lf 3506559) (lf 53328528793629) (lf 53328528793629)) (lf 17248526513) (lf 139103053717661) (lf 8389615675))) (node (node (node (lf 40134925950981) (lf 3522821) (lf 40134925950981) (lf 40134925950981)) (node (lf 59926403964965) (lf 11274936360) (lf 59926403964965) (lf 59926403964965)) (lf 5167947789) (lf 57731273482311)) (node (node (lf 46731190509587) (lf 3326269) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550856883) (lf 13423370312) (lf 12550856883) (lf 12550856883)) (lf 121510599237829) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 3506533) (lf 102815008792731) (lf 102815008792731)) (node (lf 11658617006051033448476) (lf 138553766936676) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 8265118743802991411352) (lf 974899)) (node (node (lf 10805813393) (lf 1597575) (lf 10805813393) (lf 10805813393)) (lf 1613893) (lf 69825364418591) (lf 2072701))) (node (node (node (lf 24740957888517) (lf 3277079) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (lf 1712335) (lf 57731273498697)) (node (node (lf 116560313417877) (lf 3375433) (lf 116560313417877) (lf 116560313417877)) (node (lf 3691405335) (lf 16912449603) (lf 3691405335) (lf 3691405335)) (lf 9076798002144061571270) (lf 9298240007367613317292)) (node (node (lf 121508719730843) (lf 3375473) (lf 121508719730843) (lf 121508719730843)) (lf 139100905971885) (lf 14967070875) (lf 8523817079)) (node (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 1026937276964839618) (lf 53332690018385) (lf 14093884496544902529086))) (node (node (node (lf 1302663) (lf 3178789) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 132505178579145) (lf 62129453998121)) (node (node (lf 963857191877664902) (lf 3244369) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8120623145) (lf 14362992726) (lf 8120623145) (lf 8120623145)) (lf 66526426882073) (lf 140203773485287)) (node (node (lf 6375596059) (lf 3506553) (lf 6375596059) (lf 6375596059)) (lf 12819292319) (lf 68725718556701) (lf 17114783927)) (node (node (lf 88858040197222780681601030) (lf 10201194520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 48933703852101) (lf 123709890961569) (lf 17249067261)))) (node (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (node (lf 11812544648) (lf 125354795368476) (lf 11812544648) (lf 11812544648)) (lf 1695949) (lf 13134568226422340206660)) (node (node (lf 11879587985) (lf 3473717) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 139650191573046) (lf 16174686353) (lf 16174686353)) (lf 1744981) (lf 62129722662989)) (node (node (lf 972865490711134356) (lf 3318163) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136903762043033) (lf 132507192107185)) (node (node (lf 53328528777233) (lf 10470088732) (lf 53328528777233) (lf 53328528777233)) (lf 140750240579744) (lf 9298167940976811344028) (lf 8255266875))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651620) (lf 123156577386536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14832771277) (lf 108203214782563847118798886)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 14227767363) (lf 29140480991253) (lf 29140480991253)) (lf 990910679573217476) (lf 132507057823949)) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 139653412798566) (lf 16980091067) (lf 16980091067)) (lf 9150593986187708924056) (lf 811091)) (node (node (lf 15100813465) (lf 1105999) (lf 15100813465) (lf 15100813465)) (lf 46734143692805) (lf 140202833862875) (lf 14020088513050138345532))) (node (node (node (lf 112711552966797) (lf 3522841) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 138550008840236) (lf 4228243495) (lf 4228243495)) (lf 1712209) (lf 62129454243881)) (node (node (lf 47830836387863) (lf 3490121) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 13893173320) (lf 30239992635415) (lf 30239992635415)) (lf 9076798002144061472918) (lf 69826572574823)) (node (node (lf 121506572181645) (lf 3482023) (lf 121506572181645) (lf 121506572181645)) (lf 1564735) (lf 53332555816989) (lf 8523800679)) (node (node (lf 55528088969221) (lf 16912539772) (lf 55528088969221) (lf 55528088969221)) (lf 98531217785703672605851654) (lf 12986944728738600517664) (lf 115457101795695841518534718))) (node (node (node (lf 927837191354318982) (lf 3227943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055115281) (lf 138550545711156) (lf 26941055115281) (lf 26941055115281)) (lf 132505178546321) (lf 7449960547)) (node (node (lf 13745439023113) (lf 3277139) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606745) (lf 15302516836) (lf 8120606745) (lf 8120606745)) (lf 66526426865737) (lf 9372022478413690945710)) (node (node (lf 10805829787) (lf 3375485) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 139103322218715) (lf 2039929)) (node (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 99135754527523827993837576) (lf 9445746397716005191888) (lf 17249067249)))) (node (node (node (node (lf 581639) (lf 3326211) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 139648446742556) (lf 58827831877675) (lf 58827831877675)) (lf 1794255) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 13893058618) (lf 3959857203) (lf 3959857203)) (lf 48933972254741) (lf 62129722466349)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (lf 136903762026697) (lf 1153054011731837104)) (node (node (lf 10805829789) (lf 12080021511) (lf 10805829789) (lf 10805829789)) (lf 1597507) (lf 1826911) (lf 16980599003))) (node (node (node (lf 110511187435657) (lf 3211535) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 136350717116456) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15906480325) (lf 135255904018630)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 15033983072) (lf 33538661720085) (lf 33538661720085)) (lf 990910679573102740) (lf 132507057627309)) (node (node (lf 18143888187405) (lf 3359083) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (lf 6376087635) (lf 2056439)) (node (node (lf 2885984291) (lf 14362001415) (lf 2885984291) (lf 2885984291)) (lf 97926090784102505085681668) (lf 140202699612375) (lf 1153060609606910172))) (node (node (node (lf 385041) (lf 3326235) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 12080144436) (lf 11879702695) (lf 11879702695)) (lf 53331750395921) (lf 66528037642341)) (node (node (lf 84022336846697872777953286) (lf 3260747) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161190) (lf 125357748158536) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 48934106603593) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 3424627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 53332555767885) (lf 7986798647)) (node (node (lf 55528894275589) (lf 92369177608216) (lf 55528894275589) (lf 55528894275589)) (lf 8486430125394151096454) (lf 123710025212121) (lf 140204310257855))) (node (node (node (lf 2214731785) (lf 3195179) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 13087719478) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8855378520966094717072) (lf 16040960235)) (node (node (lf 1677893641) (lf 3473749) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 17047347326) (lf 1531963) (lf 1531963)) (lf 53332287234073) (lf 62129856913489)) (node (node (lf 10671579287) (lf 3473789) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 139103053766813) (lf 17181909238)) (node (node (lf 1035923583082487942) (lf 136349643374616) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119310502125705) (lf 9445746397715736690848) (lf 17249050873))))) (node (node (node (node (node (lf 4630585349) (lf 17249018097) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 100066027552796) (lf 3288670217) (lf 3288670217)) (lf 7969930299079227113608) (lf 7181492323)) (node (node (lf 9731940489) (lf 3522861) (lf 9731940489) (lf 9731940489)) (node (lf 11879686313) (lf 117659958689846) (lf 11879686313) (lf 11879686313)) (lf 5704933395) (lf 62129722712165)) (node (node (lf 88520954929289) (lf 3424599) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178115550791936065562) (lf 131955623329876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 136903762043093) (lf 13577312605488510992432)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248542909) (lf 139103322218653) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 128655344124075) (lf 11274838056) (lf 128655344124075) (lf 128655344124075)) (lf 5436448837) (lf 15839568068)) (node (node (lf 15944596496403) (lf 3359035) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (lf 12544200349672429617172) (lf 132507057873125)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810925) (lf 126459138850916) (lf 68723570810925) (lf 68723570810925)) (lf 136904298930329) (lf 1007735)) (node (node (lf 88521223381137) (lf 12483354682) (lf 88521223381137) (lf 88521223381137)) (lf 1614019) (lf 53332690001951) (lf 16846250171))) (node (node (node (lf 900812294115631238) (lf 3358995) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (lf 647239) (lf 1108016365720617126)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 103366241173652) (lf 16107724912) (lf 103366241173652) (lf 103366241173652)) (lf 103367511405016791359471638) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736230924) (lf 3285391) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16980091053) (lf 14832853203) (lf 1728691)) (node (node (lf 24741763391523) (lf 15301927012) (lf 24741763391523) (lf 24741763391523)) (lf 125908377247941) (lf 1843297) (lf 2089087))) (node (node (node (lf 1187975) (lf 3359011) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 62128917192721) (lf 57731139051561)) (node (node (lf 118209782161559) (lf 3490125) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421721) (lf 139651399532616) (lf 3691421721) (lf 3691421721)) (lf 53332287348761) (lf 140203907735783)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 12819325087) (lf 68725987057693) (lf 16712130743)) (node (node (lf 56628540153895) (lf 10201096216) (lf 56628540153895) (lf 56628540153895)) (lf 57729259987013) (lf 123710025113761) (lf 9445881521099197104318)))) (node (node (node (node (lf 4630683653) (lf 3162371) (lf 4630683653) (lf 4630683653)) (node (lf 11812544678) (lf 116558702215196) (lf 11812544678) (lf 11812544678)) (lf 972891882211803272) (lf 59930162520101)) (node (node (lf 10805715081) (lf 3375413) (lf 10805715081) (lf 10805715081)) (node (lf 11879653521) (lf 131953610063926) (lf 11879653521) (lf 11879653521)) (lf 14430150867) (lf 59930565189677)) (node (node (lf 119307817394325) (lf 3277149) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227824150620029082) (lf 123159664394326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 123709622509721) (lf 13577312604388730732592)) (node (node (lf 53328528793625) (lf 3539327) (lf 53328528793625) (lf 53328528793625)) (lf 17248428193) (lf 139103053652125) (lf 8523833451))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350181) (lf 13892911144) (lf 33538393350181) (lf 33538393350181)) (lf 7315628109) (lf 61029942616135)) (node (node (lf 46732801122323) (lf 3211583) (lf 46732801122323) (lf 46732801122323)) (node (lf 102266796671155) (lf 1695811) (lf 102266796671155) (lf 102266796671155)) (lf 121510599237781) (lf 130307900350637)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 139653278580836) (lf 12685107381) (lf 12685107381)) (lf 9150593986187843240088) (lf 1007715)) (node (node (lf 15100813469) (lf 13422362631) (lf 15100813469) (lf 15100813469)) (lf 46734412161093) (lf 105784551419033653416149022) (lf 1711436586065690716))) (node (node (node (lf 42334217805837) (lf 3326231) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 117659287601196) (lf 3154468903) (lf 3154468903)) (lf 1695943) (lf 57731273498665)) (node (node (lf 1237015) (lf 3408201) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 16913031292) (lf 4228309031) (lf 4228309031)) (lf 8191327264458147414166) (lf 1957999)) (node (node (lf 121506840682645) (lf 3408241) (lf 121506840682645) (lf 121506840682645)) (lf 139100905971869) (lf 1810525) (lf 8121147495)) (node (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 53332689952801) (lf 14093884496544902398014))) (node (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 132506252353741) (lf 66527500509225)) (node (node (lf 963870386419851398) (lf 3260753) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120623129) (lf 15033172047) (lf 8120623129) (lf 8120623129)) (lf 53332287332425) (lf 140203773452463)) (node (node (lf 4228112407) (lf 3539321) (lf 4228112407) (lf 4228112407)) (lf 17114325175) (lf 68725718491165) (lf 16577781975)) (node (node (lf 88859811084653856798556166) (lf 13892780056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729796874309) (lf 141302345474257) (lf 141304358969585)))) (node (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 126454307012636) (lf 1400875) (lf 1400875)) (lf 1679555) (lf 13134568226422340206628)) (node (node (lf 14027071633) (lf 3506485) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 12482797626) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48933972369477) (lf 62129722662957)) (node (node (lf 972861642219094152) (lf 3342687) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (lf 123709622493385) (lf 132507191877809)) (node (node (lf 53328528744465) (lf 11274616839) (lf 53328528744465) (lf 53328528744465)) (lf 1153025970829394080) (lf 9298167940976811278492) (lf 8255135803))) (node (node (node (lf 79791760533807327459983364) (lf 3326217) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421184014633310388236) (lf 125355600674856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 15906513101) (lf 108203214755541699262988326)) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074917) (lf 14228676692) (lf 4094074917) (lf 4094074917)) (lf 990910679573217428) (lf 132507057823917)) (node (node (lf 18143888236565) (lf 3457383) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399665325) (lf 136355548954736) (lf 103916399665325) (lf 103916399665325)) (lf 6376104027) (lf 811059)) (node (node (lf 15100813457) (lf 1695879) (lf 15100813457) (lf 15100813457)) (lf 55530236715013) (lf 140202833862871) (lf 14020088513050138345532))) (node (node (node (lf 112160656195725) (lf 3195163) (lf 112160656195725) (lf 112160656195725)) (node (lf 7449468967) (lf 139649520484396) (lf 7449468967) (lf 7449468967)) (lf 53331750395977) (lf 66527500755017)) (node (node (lf 47832447000599) (lf 3162443) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 116561655005256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9076798001593970114710) (lf 62129856897071)) (node (node (lf 121508719730837) (lf 3539313) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705591) (lf 68725718605909) (lf 8523800663)) (node (node (lf 29140078338053) (lf 17046683655) (lf 29140078338053) (lf 29140078338053)) (lf 98531217821735768159698950) (lf 12986944728738600452128) (lf 141304358887615))) (node (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 139650057355316) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353681) (lf 7449960491)) (node (node (lf 1677910037) (lf 3375445) (lf 1677910037) (lf 1677910037)) (node (lf 8120508441) (lf 15436734566) (lf 8120508441) (lf 8120508441)) (lf 48933972287513) (lf 1974385)) (node (node (lf 10805829783) (lf 3391869) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 123709890977949) (lf 8121147497)) (node (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 99135754527527676485877768) (lf 8302034753247350751392) (lf 17249067233)))) (node (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 94569274638376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1794243) (lf 15839568068)) (node (node (lf 1812111379) (lf 3473719) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 12544200349672429731908) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 3490145) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 126458870415456) (lf 33539064438813) (lf 33539064438813)) (lf 119311307448473) (lf 1085498367919390896)) (node (node (lf 123705863954589) (lf 12080701492) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 53332690034775) (lf 16980598971))) (node (node (node (lf 110512261177481) (lf 3244303) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884109) (lf 138549740404776) (lf 130304812884109) (lf 130304812884109)) (lf 13758931085) (lf 135255904018598)) (node (node (lf 46732801122309) (lf 3293509) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363464594523139899412) (lf 15301640259) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1761367) (lf 139104127590573)) (node (node (lf 33537319477269) (lf 3441003) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058221) (lf 139654620758136) (lf 12685058221) (lf 12685058221)) (lf 8255168603) (lf 2023635)) (node (node (lf 6644080675) (lf 14362402902) (lf 6644080675) (lf 6644080675)) (lf 97926681079912863791333380) (lf 140202699579551) (lf 1153060609606910140))) (node (node (node (lf 253959) (lf 3522845) (lf 253959) (lf 253959)) (node (lf 12819243183) (lf 13087703092) (lf 12819243183) (lf 12819243183)) (lf 62127843418129) (lf 62129454227529)) (node (node (lf 84023517438318590189256710) (lf 3293515) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220161174) (lf 126457259802696) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 66526426882133) (lf 110620845065368920025317422)) (node (node (lf 8117414157133615939724) (lf 3506547) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 68725987057749) (lf 7986667575)) (node (node (lf 88253503491431971867082756) (lf 94568200896536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8486466157489704943750) (lf 123710025212113) (lf 140203773386943))) (node (node (node (lf 3288473609) (lf 3309867) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 109963377180726) (lf 11879702701) (lf 11879702701)) (lf 8855446076609906966672) (lf 15906726059)) (node (node (lf 48930482233353) (lf 3490133) (lf 48930482233353) (lf 48930482233353)) (node (lf 94902964506261946789871642) (lf 117661971955796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 66526963769369) (lf 62129856716849)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 140200551833759) (lf 123709890928845) (lf 140754200477912)) (node (node (lf 1035927981531652230) (lf 138548666662936) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 114912455598217) (lf 9445746396616225063072) (lf 141304224686305))))) (node (node (node (node (node (lf 1409392645) (lf 17249018081) (lf 1409392645) (lf 1409392645)) (node (lf 89464347790445215167578120) (lf 102265050841116) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 936859236700815496) (lf 6913024035)) (node (node (lf 10805715085) (lf 3178801) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 123157516910646) (lf 132503030833321) (lf 132503030833321)) (lf 6107619411) (lf 68727060930667)) (node (node (lf 119307817394327) (lf 3473751) (lf 119307817394327) (lf 119307817394327)) (node (lf 94905178124557991190806554) (lf 136353669906516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 119311441764505) (lf 111225344864161882050265136)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 17248542897) (lf 139103053717709) (lf 8389615723))) (node (node (node (lf 13745036271621) (lf 3490053) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 13087604776) (lf 1417261) (lf 1417261)) (lf 5436448781) (lf 15839568068)) (node (node (lf 46730922074131) (lf 3440955) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282405043) (lf 139650460008506) (lf 12282405043) (lf 12282405043)) (lf 119311307530389) (lf 139104396091627)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570810909) (lf 131956697071716) (lf 68723570810909) (lf 68723570810909)) (lf 136903761928345) (lf 974947)) (node (node (lf 10805813401) (lf 1597447) (lf 10805813401) (lf 10805813401)) (lf 1630403) (lf 69825498701855) (lf 16846119099))) (node (node (node (lf 1155085) (lf 3424531) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 13087637548) (lf 3288719399) (lf 3288719399)) (lf 778319) (lf 62129454243941)) (node (node (lf 116558702772373) (lf 3260743) (lf 116558702772373) (lf 116558702772373)) (node (lf 12617949332) (lf 16643981379) (lf 12617949332) (lf 12617949332)) (lf 103367511432038939215052822) (lf 9298240007368015970476)) (node (node (lf 88521223397517) (lf 3309935) (lf 88521223397517) (lf 88521223397517)) (lf 16980091037) (lf 16846135515) (lf 137455463973042)) (node (node (lf 55528088969251) (lf 15436144742) (lf 55528088969251) (lf 55528088969251)) (lf 954875284611965122) (lf 53332690051153) (lf 69826438225983))) (node (node (node (lf 1302673) (lf 3391779) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 101553310987325458780586000) (lf 66528037642313)) (node (node (lf 118209782210711) (lf 3178833) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120623157) (lf 14227767375) (lf 8120623157) (lf 8120623157)) (lf 66526426882121) (lf 132507192058031)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 17114325179) (lf 68725718556749) (lf 17114783975)) (node (node (lf 56628540137507) (lf 13087473688) (lf 56628540137507) (lf 56628540137507)) (lf 40136939708425) (lf 123709890961617) (lf 9445881518900173848766)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 11342758024) (lf 117658213859356) (lf 11342758024) (lf 11342758024)) (lf 745549) (lf 57731139018789)) (node (node (lf 11879456905) (lf 3391797) (lf 11879456905) (lf 11879456905)) (node (lf 16174686377) (lf 136351656640566) (lf 16174686377) (lf 16174686377)) (lf 14698586323) (lf 68726792478765)) (node (node (lf 119307817394313) (lf 3211615) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227824150619963546) (lf 125358687682646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136903762043081) (lf 141303419363565)) (node (node (lf 18143888220177) (lf 10200743943) (lf 18143888220177) (lf 18143888220177)) (lf 104466222547104) (lf 9298167940976811344076) (lf 8523833435))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723173) (lf 116559507521576) (lf 59927477723173) (lf 59927477723173)) (lf 100344827939109294114897932) (lf 61029808365639)) (node (node (lf 15944596496389) (lf 3277119) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 1597519) (lf 1482805) (lf 1482805)) (lf 119311307415701) (lf 139104127639725)) (node (node (lf 119857371906203) (lf 3359079) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107373) (lf 131956831289446) (lf 12685107373) (lf 12685107373)) (lf 9150562459341049888920) (lf 1007699)) (node (node (lf 10805780625) (lf 13422878792) (lf 10805780625) (lf 10805780625)) (lf 55530505183301) (lf 105785658228184424664121374) (lf 1711436586065690684))) (node (node (node (lf 9887797112474236461060) (lf 3473689) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (lf 1827023) (lf 66528037642343)) (node (node (lf 30238247673875) (lf 3424585) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228309015) (lf 17046683715) (lf 4228309015) (lf 4228309015)) (lf 9076798002144061571222) (lf 62129856929895)) (node (node (lf 121508719763613) (lf 3441009) (lf 121508719763613) (lf 121508719763613)) (lf 139100905906333) (lf 53332555817045) (lf 8121147479)) (node (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 56630687899719) (lf 53332555735073) (lf 14093884496544365527102))) (node (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (lf 132506252353737) (lf 7449976939)) (node (node (lf 1253401) (lf 3293521) (lf 1253401) (lf 1253401)) (node (lf 3557105689) (lf 15034081376) (lf 3557105689) (lf 3557105689)) (lf 66526963769429) (lf 8855513644349823500462)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 17114325167) (lf 105180088500219139439820828) (lf 16577781943)) (node (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535120437257) (lf 123709890896033) (lf 17249067257)))) (node (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 131951865233436) (lf 32438747504683) (lf 32438747504683)) (lf 1794253) (lf 13134550210374361710628)) (node (node (lf 14027202705) (lf 3522869) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 13087752250) (lf 1466419) (lf 1466419)) (lf 46734814781461) (lf 68727060930637)) (node (node (lf 972865490711134344) (lf 3375457) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064504365) (lf 138552827412566) (lf 33539064504365) (lf 33539064504365)) (lf 136904298930389) (lf 132507057660081)) (node (node (lf 10625473221738958618640) (lf 11275395112) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140750240481440) (lf 9298154428528259072156) (lf 17114833147))) (node (node (node (lf 79791760605864921497911300) (lf 3178765) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651596) (lf 126455112319016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14027432077) (lf 108203214782563847118569510)) (node (node (lf 29139004465157) (lf 3178821) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074901) (lf 14362001475) (lf 4094074901) (lf 4094074901)) (lf 972894631594852500) (lf 139104396091597)) (node (node (lf 18143888236557) (lf 3506535) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665309) (lf 138554572243056) (lf 103916399665309) (lf 103916399665309)) (lf 6241869907) (lf 679987)) (node (node (lf 8264866511433774596240) (lf 14227767303) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042086981) (lf 123710025162911) (lf 1711436585126035516))) (node (node (node (lf 112161729937549) (lf 3244315) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (lf 62127843418185) (lf 66527500754985)) (node (node (lf 47832446984211) (lf 3195211) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 117661166649416) (lf 105015642742935) (lf 105015642742935)) (lf 1777753) (lf 69826572574767)) (node (node (lf 121508719730829) (lf 3359091) (lf 121508719730829) (lf 121508719730829)) (lf 69823216705583) (lf 51133398294557) (lf 8523800631)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 127008023060679) (lf 12986944728738332016672) (lf 141304358756543))) (node (node (node (lf 2214731789) (lf 3408169) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 102266795671606) (lf 62125695672337) (lf 62125695672337)) (lf 8855446076609906966728) (lf 7181459499)) (node (node (lf 2214797335) (lf 3391829) (lf 2214797335) (lf 2214797335)) (node (lf 1405152774043533336) (lf 16107823216) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 66526426865689) (lf 62129856946257)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 139103053766869) (lf 1693419988264484952)) (node (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 99135754527527676485861384) (lf 9445746397716005191840) (lf 141304224751857)))) (node (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 10994736881380318601250) (lf 98967321215016) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1925315) (lf 1933541)) (node (node (lf 1812127763) (lf 3506487) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (lf 12544200349672429731860) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 3514795) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (lf 136903762026649) (lf 9445818464107209818288)) (node (node (lf 10805829785) (lf 12214255623) (lf 10805829785) (lf 10805829785)) (lf 581699) (lf 69825498701915) (lf 17114816747))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580123788) (lf 139649252048936) (lf 846773498580123788) (lf 846773498580123788)) (lf 15906611405) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (node (lf 12617949362) (lf 15302418532) (lf 12617949362) (lf 12617949362)) (lf 52232775720983) (lf 139104127393965)) (node (node (lf 51131384602653) (lf 3457387) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685058205) (lf 139654889193596) (lf 12685058205) (lf 12685058205)) (lf 6107586587) (lf 2023603)) (node (node (lf 2886000675) (lf 15033171975) (lf 2886000675) (lf 2886000675)) (lf 117111747322053) (lf 8265145767599913156766) (lf 1153060609606779068))) (node (node (node (lf 385031) (lf 3178785) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (lf 62128917192777) (lf 62129454227497)) (node (node (lf 84023517546408279781031942) (lf 3342667) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986125593821334) (lf 131954818023496) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 48934106603545) (lf 110621361578709332567638062)) (node (node (lf 8117414157133615890572) (lf 3252619) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11732412989545260630046) (lf 53332555767837) (lf 17114800375)) (node (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1646665) (lf 141302345490653) (lf 9445881521099734106334))) (node (node (node (lf 5435957257) (lf 3326251) (lf 5435957257) (lf 5435957257)) (node (lf 11879702697) (lf 12214460470) (lf 11879702697) (lf 11879702697)) (lf 1728595) (lf 16846282987)) (node (node (lf 84628054144109948558278664) (lf 3539285) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665770) (lf 123159530176596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66526426767385) (lf 62129722695761)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 9371806279240076607646) (lf 139103322218709) (lf 16712122584)) (node (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 119310502109321) (lf 6913040483) (lf 17249050865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a325a0c73f057d 0x2cba5a1ca890cb6 0x2c9a5a2c65b0c92 0x2d165a28b250c9e) (w 0x2c7a5a3c3c30965 0x2a325a4cb1d0c9e 0x27c25a5ca8b0c9e 0x17625a6c4e309fa)) (q (w 0x18ca5a7c4590ac6 0x108a5a8c1e90daa 0xafa5a9c79f0f42 0x25bc4434b55867a) (w 0x25dc4474b579072 0x2d664bb8962911f 0x207440d4b5b92ea 0x1e2c3d7481b8002))) (q (q (w 0x2d7e411889096bb 0x165a5b0c6830c3d 0xd043de4b638842 0x1eea5b3c6b116cb) (w 0x257c46c4b698afe 0x2dae00084111026 0x23da5b6c6b10c3d 0x254c4944b6f92ee)) (q (w 0x204a5b9c89316e3 0x20560008813902a 0x18c40889711075 0x47c08e8b758002) (w 0x2dde0a281410096 0xa5bcc0e515ad 0x2dee4d78aab9556 0x24ba44cc9831131)))) (q (q (q (w 0x2dfe4918b7d9306 0x27a45c0c0390425 0x2e1606182c29707 0x147c3be4b87854e) (w 0x2e2e4bb89749713 0x25e2414c82911f9 0x120439c4b8d96be 0x2e463af877a971f)) (q (w 0x1ca5c9c6b50c3d 0x2e561b8828f1702 0x1ca5cbc1e10419 0x174a5ccc1a3036a) (w 0x20744214b9b8aca 0x2e7e4648b9d80c6 0x90a5d0c0c3058d 0x3141624ba380a2))) (q (q (w 0x20e44b7882e974b 0x1ce2417c063006e 0x15ac3d84ba792ae 0x2eae41488949753) (w 0x255c5d6c98312e5 0x132a5d7c7390f62 0x20b444b4bb1891a 0x2ed62758ad69767)) (q (w 0x2ede2c185750845 0x261c5dcc9671209 0x2ef60fa86409777 0x226e4c389671135) (w 0x1f225dfc58b0f81 0x168c2e94bc18b36 0x2f160bd80e89787 0x18cc5e3cb7d12c1))))) (q (q (q (q (w 0x2f2e4b389649793 0xafa5e6c2a705b9 0x259c4c34bcf854e 0x260c4c04bd19266) (w 0x2f5628f877e97a7 0x1d8c3bf4bd78e7a 0x2f6e3a282c297b3 0x30c5eec341058d)) (q (w 0x24ce4b3893297bf 0xafa5f0c7650efd 0x2f961538be38672 0x25325f3cbd31295) (w 0x19ec31d4be99716 0x2fb624684d097d7 0x25d45f7c9771231 0x24725f9c5d317e3))) (q (q (w 0x1d843bd491d923e 0x2fde2c587be97eb 0x1de25fcc3ab096d 0xa9c1614bfb8ec2) (w 0x2ffe39f877a97fb 0x25c446b4c018586 0x300e03184111076 0x1f3236ac6d50d9e)) (q (w 0x260c4a54c0586aa 0x1d8c282877c980f 0x30c39f82c09813 0x30365e989169817) (w 0x1d943be4c0f8f92 0x304e14787209823 0x2dec29385111629 0x29cc3fd8a70982b)))) (q (q (q (w 0x30c28e8114982f 0x306e14782109833 0x30765948bd9161d 0x307e29181b3022d) (w 0x1872610c0c30975 0x26940014c238786 0x259c4934c25952e 0x26e45748072984f)) (q (w 0x149c28e8b069853 0x30b63fd87809857 0x1e02617c7f70f01 0xaa415f4c318a4e) (w 0xa61ac9e31867 0x30e65138c37932e 0xa61dcb6f12c5 0xf043124c3d944e))) (q (q (w 0x30fe1e186228783 0x1ef243dc97110f5 0xa3c5284c418d7a 0x31161088c43850a) (w 0x23da623c2850415 0xa5f7c5d917de 0xa564c9cf1592 0x31264e58ac5958a)) (q (w 0x25c442a4c4b851e 0x157c27784a490ab 0x313e1eb8640989b 0x3146193856b0f69) (w 0x102c204843108f9 0x315624084a098a7 0x208c48d4c5789ba 0x102421883ca98b3)))))) (q (q (q (q (q (w 0x1ae43de4c5b8816 0x317e1a082be98bb 0x2a92630c3a50c45 0x1c32631c329063a) (w 0x186c492881f129a 0x319e4bb892498cb 0x291c0014c69929a 0x9fc0394a479332)) (q (w 0x2d665ac892498d7 0x220e4bd89531105 0x30b242ec82d10b9 0x11342054c6d8a4e) (w 0x7c41084c6f8896 0x32c0884c7184fe 0x31d6010820e98e7 0x18f263bc36905b1))) (q (q (w 0x5dc0394c798ec2 0x25f263ec25d18f7 0x1cfc1704c7f923e 0x7c463b83691903) (w 0x24a44a988fa98ef 0xd961b280729907 0xe641c7836d1015 0x321e5b98616990b)) (q (w 0x32261d283a70811 0x1dac3f04c8b8006 0x941094c8d86da 0x6cc2928116991f) (w 0x17fc32486169923 0x32564f380029927 0x254c4bd4c979322 0x8ec44187ae9933)))) (q (q (q (w 0x326e39d830c9107 0x32763b0876307b9 0x1e2c3d84c9f8efe 0x318663080029943) (w 0x1eba651cb7f0c69 0xa652c7850d3e 0x1db42684a5d94ba 0x258c3bb4ca787ae)) (q (w 0x231a40fc81f1953 0x1d9c3f148c7928a 0x32b61a582be9957 0x1eea657c1f5041d) (w 0x84a658c43b0872 0xc5415f4cb3850e 0x32de3418c22996b 0x1e0265cc6b90f85))) (q (q (w 0x98c0394cbb900a 0x2eae5d582bc997b 0xa65fc2810421 0x30408a4cc19372) (w 0x1d7c3f487789987 0x330e28f8cc2998b 0xb72663c1f100e5 0x301c4974cc986c2)) (q (w 0x301e2ae85d8925f 0x332e1b7837100e5 0x1f34666cbd312e5 0x264e4c98002999f) (w 0x2972668c5850f7d 0x28244c94a5d933a 0x2ad655a8cc09327 0x162c660c3470f7d))))) (q (q (q (q (w 0x33563cd842299a7 0x28240014cd78f32 0x270455d80029413 0x32f20d4c1a91577) (w 0x5cc186831102ee 0x32f62d187cc8623 0x237a1b2c36306c9 0x123425a481d903a)) (q (w 0xa66cc0c10b16 0x2ac40014cdb94f6 0x33761738a849563 0xc2a66fc76b05b9) (w 0x235c2084ce186e6 0x33961eb84d499c7 0x1c0a673c6830c39 0x99c1084ce98da6))) (q (q (w 0x33b6147821299d7 0x1ca670c22119c1 0x7c0014cef8b6e 0x33ce4b388f899e3) (w 0x97c1084cf592f2 0x7445944cf784d2 0x1e4417f4cf994e2 0x1f4439287ce99f7)) (q (w 0xfcc03f83f08f9f 0x33f624084c28fa3 0x19be33786730c25 0x1efc35386b719a9) (w 0x2e343d74cd58f86 0x33fe14d831b057a 0x1c32680c7850f5d 0x17fc30a4d0388ca)))) (q (q (q (w 0x1b4c2d187ce9a0b 0x3941eb84d09a0f 0x203c46a84109a13 0x24c12f8072901f) (w 0xa4c14180729a17 0x343e01f82129a1b 0xf5c31d4d11851e 0x34560fa863c9a27)) (q (w 0x1ca352c6a50c39 0x2eb445242818502 0x345e0708072975b 0x1ca68cc3410f7d) (w 0x34760bc8d1b8126 0x1ddc68fcb5b0f5d 0x22ba690c65b0d22 0x30ca457c83f128a))) (q (q (w 0xa341cb4c33865a 0xd841864d23835e 0x260c4804d258556 0x23544b788369a4f) (w 0x11642328411009e 0x34ae402877a9a53 0x33543de843919ad 0x1e9c0bd812e99ab)) (q (w 0x1eba3d3c30b0612 0x25d466bc6150e5a 0x333c3d74925924a 0x333e3c583550eae) (w 0xb7a627c76d189d 0x117c1fa4d2d81ca 0x1cb430a4d2f8cd6 0x25e44948d318f6a))))))) (q (q (q (q (q (q (w 0x22444498823104a 0x209635a86209047 0xa448c17b0261 0x34d65688d3393ae) (w 0x236a112c2610449 0x243440bc411102e 0x2436147872291b7 0x34d2082c1050415)) (q (w 0x2d42504d378f2e 0x34ee07282dc9a73 0x129269ec74d1665 0xec462a4d3f8762) (w 0x34fe2768d3e9a83 0x350e30b87330941 0x35162ff86950c29 0x2ec6a3c55f1a7d))) (q (q (w 0x352e289877e9a93 0x35361d8865d0c35 0x13426a7c5270efd 0x260c4ab4d5181ca) (w 0x1d642508b8f11ea 0x1dea5c7c5ff0902 0x17fc3094d538ff6 0x355e63388769aab)) (q (w 0x1dea46cc8d90821 0x28c24f4d598fee 0x10d421987c29ab7 0x357e39d8d529abb) (w 0x35863bb8b591a09 0x1df26b1c1f505b5 0x5f40984d658a4e 0x35a65b982bc9acf)))) (q (q (q (w 0xd046b5c0c30581 0x35be2ff86309adb 0x20ec0314d71879e 0x20b641688529077) (w 0x2142429c6910f5d 0x3264494485198fe 0x188a64cc7ad1253 0x6442ec4d73895e)) (q (w 0x35de49486129aeb 0x2d5e13d8b5700c5 0x35e6144827d00e5 0x1c326bdc3cf0c69) (w 0x35fe3d78d7d97d2 0x34aa6c0cc270c25 0x142c3be4d838e76 0x361e67a849e9b0b))) (q (q (w 0xeac6734d898f6a 0x35561d88d5499cf 0x127a6c5c1e105bd 0x157424f4d8d8e5e) (w 0x364601f84089b1f 0x320c3094d938a4e 0x120426d83b10942 0x365e49486149b2b)) (q (w 0x366639887350f6a 0x8326cdc73b05b5 0x941054d9d83e2 0x368619f82c69b3f) (w 0x368e1618745096d 0x32826d2c7450589 0x1e946924da78636 0x363c67a87b09b53))))) (q (q (q (q (w 0x133c1fd84d49b57 0xb741338c7a9b5b 0x11841fa4c7b85be 0x36be3a282dc87eb) (w 0x36c624685030969 0x10426d9c58b0969 0x36bc26748df91be 0x36d62b287b09b5f)) (q (w 0x1d843bf4db78f16 0x36ee5be89729b73 0x42e046810b0085 0x1dea6dec2850721) (w 0x1d745494dbf8eca 0x12442e04dc19632 0x1eea248c4d109a6 0x31644824dc38d6e))) (q (q (w 0x3540c884c30ba6 0x20ce4af8832920b 0x218262cc0cd0989 0xef40cb88b912e2) (w 0x174c0b1845f08ca 0x253a430ccfd0ba2 0x8426e2c96512ce 0x3b408b4dc7807e)) (q (w 0x372e32d87769b93 0x257c45d4dcd8e9e 0x25bc40680009177 0x37463a787769b9f) (w 0x13026e9c7850f99 0x174a6eac4870b3a 0x11a420880810aa2 0x25c44b788e911aa)))) (q (q (q (w 0xaf246ac8b9116e 0x8426ebc29b0636 0x376e1488dd9807a 0x1ca6eec61f1511) (w 0xeac30e4ddf934a 0x378e0fa8c4e9bc3 0x3843f185430b7d 0xb6c170874301ca)) (q (w 0x5540884de58ed6 0xe4c155820906a2 0x3840cf82dd072e 0x348c6f281f100e6) (w 0x164a6f2c36d0ed6 0x14a22c9c599082e 0x44c08885bd007e 0x1ba438d4599830a))) (q (q (w 0x1c943d84de780e6 0x37ae1468b809bd3 0x37b60f986ed0c79 0x9b46f7c45f0e19) (w 0x52c01f838f14fa 0xdc407185990222 0x1a646f58ded00e6 0x2a345458a851442)) (q (w 0x164c0d38a811342 0x52c1c74deb8f56 0xb842cc81110412 0x16661b681a701c2) (w 0x7d401c8af500e5 0x31dc17081110042 0x2ae655c80029bdb 0x37b46f8c01f01ca)))))) (q (q (q (q (q (w 0x1eac2c981a70b32 0x10842c7459986da 0x187c6f6c43f0d8e 0x37ce3d58493044e) (w 0x37d620a841d0b1d 0x2d2c545874d0eed 0x1dcc6e88dea9bef 0x258c6fb87670c52)) (q (w 0xaf44bb80a3129a 0x1a644118d99124a 0xbc45468b431512 0x24962a6832505ce) (w 0x28e451a86990c29 0x249c15e80a30b32 0x25e445a8967112e 0x1c9c3a687b112fe))) (q (q (w 0x37443bb872b0e4a 0x153419282f10ee6 0x2c9a2ccc9250ed6 0x1312395c69f0d32) (w 0x37de1e68deb8902 0x33407286411626 0x37e651c81f505c2 0x844070828d00e5)) (q (w 0x7d401f82e118e2 0x28d44e28af315b6 0x2d146fc865b0cce 0x24044b185990eea) (w 0x25cc4ba898312ee 0xdb43b5872b0f6e 0xc942498df3124a 0x153455d84ef05e2)))) (q (q (q (w 0x249601f820e8b33 0x2d1433381f515b6 0x1ca424f4c71964e 0x25dc4b187770572) (w 0x25e44b388f912ea 0x31c41738b429be7 0x1cac51a87b71be6 0x75c27782f1064a)) (q (w 0x1ec4397849c9687 0x259c4bb897911ee 0x1eda638c96512c6 0x1dda63fc8fd18fe) (w 0x37a62778df31bd2 0xa6fdc2690419 0xae42524dfd9396 0x25e44b388f91bff))) (q (q (w 0xeac6fe86990f6e 0xc942cc8b430c4e 0x37d42a68abb09de 0x1eac24982271bda) (w 0x189c1d58dfe8b33 0x23e427781d713ea 0x27a25a1c97912ce 0x193c33389f71bc6)) (q (w 0x1ca4240877713e2 0x37f46f0849c9bfb 0x1c9c3bb4dff89de 0x27d2700c65b0c2a) (w 0xb9c4f08e011bfe 0x258c47c89271686 0x25d44bc897712ce 0x27e44ed86990f6e))))) (q (q (q (q (w 0xbc417983250b32 0x37b42a68abb09de 0x16663d58493044e 0x18525a1c11b02b1) (w 0x1ce23bac7270eea 0xa6c3c58cff092e 0xdb419883929bff 0x29da700ca211446)) (q (w 0xa3c1cb836706da 0x1862700c7f31c02 0x182c24e4dff9bfe 0x1ddc7008dff0e66) (w 0x255c47c89270eea 0x25cc4bc898312ce 0x75c34f87b705ce 0x1dd627782f1064a))) (q (q (w 0x2bcc6f282e71511 0xabc3ba8a35138a 0x1fcc2a682f1044e 0x1eac2498593034e) (w 0xa3c1b383968eeb 0x1edc34f8a351542 0x25944b389791b4e 0x164c19281a70eea)) (q (w 0x153417887ab0926 0x53c1c847758fe6 0xb9c4f0836d072e 0x1fcc3ba89db051e) (w 0x1eac249859305e6 0x53e2cc8abb05e2 0x163c5a985430fc9 0x379c1b786e90d66)))) (q (q (q (w 0x26444f6828f00e6 0x6ac0cd81a713b6 0x1dd63f98df50b26 0xdb4493c2e713c1) (w 0x1fcc4ed828f072e 0x114422587209bcb 0xe5c1b78b949bcf 0x1fcc1478b959bce)) (q (w 0x7c00e81109bcf 0xe640aa8de71bff 0x30dc6f3c7f3051e 0xbc42c987751bca) (w 0x53c3d584931bea 0x2d8a0a7c2f30b32 0x5546ff45998832 0xdbc1b8835100e6))) (q (q (w 0x1dd61cb839906ce 0x1e8c5a9858306a1 0x1f9c39d87e496c7 0x1f9e01c80988fcb) (w 0xe641b38de706a1 0xa3c49381b3072e 0x89c3d582af0fe2 0x2a023f8c14f05e6)) (q (w 0x1f9c3ba8de585ce 0xe641b3835102ae 0x1eac15781b3072e 0x16e44de80729bcf) (w 0x13742fd844f0b6a 0x7408b4dff89ae 0x16e40398e01803e 0x2682701c5fb089e)))))))) (q (q (q (q (q (q (q (w 0x32ac3774e0585ce 0x1f941a885990f46 0x108c1738a7a9957 0x258253dc7e50dd6) (w 0x12043bb84c51a4e 0x2a2c5428b4b079e 0x612703c2e714fa 0x1f8c3a48e07019a)) (q (w 0x52c53d86ef0cfe 0x1f9465585830aea 0xabc66580730726 0x379411384930f56) (w 0x148c2ed850d1c0a 0xa3413f8dff1c06 0x53c11381b31bce 0x29ee17989270fe2))) (q (q (w 0x307c00f80e300e5 0x1dd423d827f007e 0x379621985ef0896 0x4641b3815506a1) (w 0xa3401c8d230732 0x37962f385ef1bca 0xe4c08c81551955 0x11ec665827f007e)) (q (w 0x1dd6219844b0eea 0x1dd403380391b91 0x89c3d582af1c02 0x89c3d582af1bca) (w 0x249c2ee85e70bde 0x53c179849314f6 0x179e0a787f50fe2 0x1ca2f7c0e5022d)))) (q (q (q (w 0x1bba3bac37b06fa 0x1d0c33f82db03ea 0x1dac3f287e308a2 0x17742ed8e028cff) (w 0xe5c147827f0cfe 0x19fe0d9836d1a46 0xe5c3f8c28d18d5 0xe4a53dc5e10b72)) (q (w 0x160c0f883511732 0x1d0c3d18b5305b6 0x27b41b68a7b0fc6 0x1fd433f89e71322) (w 0x1eac15785e70ed6 0x179e0a782f3044e 0x19fe17982f113b5 0x55406549e78bce))) (q (q (w 0x97c701808f0232 0x1f8c3f085dd0bb6 0x6cc1c983970ed6 0x289a2eec36d0fea) (w 0xabc5b18a7b85e2 0x1f925a9c2270f56 0x17745a98451089e 0x1fd40d9836d0726)) (q (w 0x53c4f38493055e 0x19b44d7414f8bce 0x195c56e45dd932e 0x195451b49e79452) (w 0x28d24f3c9e70cda 0x28825a9c1d7039a 0x53c5b1c2e705e2 0xda4039414f8bce))))) (q (q (q (q (w 0x1db468945e786d6 0x148c01f8c889733 0x307a53dca7b1957 0xa665c01f003a) (w 0x31aa53dcccb14f6 0x332e1c9839902fe 0x13141a980cd05c1 0x190436683cd0f96)) (q (w 0x27dc3b781f50c7a 0x1ddc173864f13c2 0x2604480848109ba 0x276c3c289731306) (w 0x25dc4b1874b05e2 0xc9434c87b712ea 0x2f063668bc09a27 0x100a6e4c6cd0c75))) (q (q (w 0x249a6f2c4390866 0x1db41eb864103ea 0x16b420784669bcf 0x210c459891511e2) (w 0x5c4041826f00c6 0x1f243e587030e0a 0x210e3a586d30c9e 0x27c44218de713ed)) (q (w 0x1e1417889db1a26 0x26044ff898f13d6 0x25dc4a689731306 0xc9434c87b712ea) (w 0x29ec2e283df0a9a 0x130a48ac2f3029e 0x168c01f8111019a 0x27dc5998a37034e)))) (q (q (q (w 0x127c5a4864f0146 0x120426e82f10eee 0x25cc4c189010e9e 0x23e44ba897712c6) (w 0x1a643db897912ce 0xfc08b49eb864a 0x2c4451b80e50a22 0x1ddc173864f1696)) (q (w 0x25d44bb896305e2 0x29ee19286990f6e 0x29ea5a4c74b1a79 0x1e144214a7b834e) (w 0x26fc5768b23163a 0x193c4fb48438d32 0x210c277877714f6 0x260c4c089eb1692))) (q (q (w 0x25dc4b1894d12e6 0xc9434c87b712ea 0x378c4f0484387be 0xbc417389db13e2) (w 0x15142a184ca937f 0xf5c6f2858f13d7 0x337253dc5110eda 0x26fc01f8a7b195e)) (q (w 0x24540a785931086 0x153417987ab0926 0x2bb453d8a3095db 0x164c42182f1137e) (w 0x53c48a87ab0926 0x2c6a4dfc54d05e6 0x168c69946218c42 0x9b411d842b10c2)))))) (q (q (q (q (q (w 0xe7409981f50422 0x1f2437d85d090c3 0x218237dc7850b46 0x2a4c51f89ff007e) (w 0xae41d586210df6 0x12746e682e7017a 0x13741788777093e 0x210c4df874f0902)) (q (w 0x24542c98df51bda 0xbcc11384930f56 0x260c4c08901029e 0x25dc4b1891912e6) (w 0x25fc45a888512ea 0x1edc4bc896711f2 0x18862a683250d32 0x1bee1a986cd0f95))) (q (q (w 0x199c5bd48438c7a 0x25d44bb89630eee 0x218619286990f6e 0x218448ac74b1a69) (w 0x21842798b7a90c3 0x193c3338adc90c3 0x15343108860937f 0x210c6fc4621829e)) (q (w 0x28e4597876f03ea 0xb9c1788655151a 0x210e3a584f30eee 0x462310c6211891) (w 0x168c0518a330a46 0x240447c8cfd093e 0x25cc4bc898312ce 0x120451f87850f62)))) (q (q (q (w 0x1374178854d19da 0x6cc2c94861819a 0x34945494a7b834e 0x369c3c18785154e) (w 0x23f448f897d0f62 0x28c0aa8149093e 0x218460f81110b26 0x1eac2498a7b0a9a)) (q (w 0x218626e848105ce 0x19cc21288d50779 0x1e142d187c90ba2 0x17ec07085c28ce7) (w 0x15d4404846f0226 0x182c3398a330a46 0x2f405d87391402 0x127c24e80a30562))) (q (q (w 0x255c4c0891911f2 0x25e44c1897712ce 0x1e143d8897312ea 0x28fc5128a2b16c6) (w 0x1ddc430803f145a 0x153425e848109ba 0x124c53d83df0dea 0x28c22bac2f10f56)) (q (w 0xa0c149899719de 0x289a339c44f051e 0x10fc33d84231956 0x150c33987210e46) (w 0x202423785fb089e 0xbc461b46738a46 0x19cc6fa8d1110c3 0x15d417887ab14f6))))) (q (q (q (q (w 0xb6a2bac3250926 0x15d464b467383e2 0xbc46888a3e8aeb 0x25e43d8878513fe) (w 0xc942a6896512ce 0x1f9a2bac9150aea 0xd44039815708ea 0x6cc1b0836906d6)) (q (w 0x3846634157851e 0x25d246ac2dd05b6 0x2b04001481f903e 0x190a48ac01d11fb) (w 0xa321c451089a 0xe5c40489579bea 0x1dbc0fa86430bce 0xa3c00e8039122a))) (q (q (w 0x127a321c49314f6 0x84a48ac7370562 0x190e14787ab0c86 0x27dc513c1f50419) (w 0x336a321c28f0c86 0x19543218a2b9342 0x25dc4b1877705ce 0x1e143d8874b12ea)) (q (w 0x29f2321cb7b0a9a 0xe641cb815705ce 0x26bc56c8a7b1012 0x13cc2778ad313d2) (w 0x1eac157828f0c86 0x55e19282270926 0x13cc321c2f11451 0x2145a183009583)))) (q (q (q (w 0xd842f383851446 0x1272042ca2d06a6 0x28c424084c507ca 0x127a1f2c0cd01ca) (w 0xeac3114ad98902 0x30f25a1c4a515db 0x2b043bb82f10bba 0x25d44bb896302ae)) (q (w 0x34d43c2874b0f62 0x1884192854d0aea 0x1f9a0a7c14f05e6 0x125c30b415780a2) (w 0x4cc2cb45758e66 0x2a5c5db8a068bbb 0x2a5e1a983948c43 0xf2a20ec41d0005))) (q (q (w 0xbcc4f043cb874a 0x1d445424ac185ce 0x15241864b4b8e9e 0x124c4ab45478a8e) (w 0x13dc4f949578f56 0x1d0c1844bb789de 0x251441f4309861e 0x20fe4578062861f)) (q (w 0x144457c0cb0231 0x29ec238803b0132 0x106c2cb4c378a46 0x1e143d844138826) (w 0x188455383270837 0x134a2cbc54d1b4e 0x264a266c4cd0e7a 0x2d6c3d844d3864e))))))) (q (q (q (q (q (q (w 0x22be01f88ae8c43 0x32ae034806706fd 0x65c41c896f10bd 0xf84260419780c6) (w 0x15d424e485f8ba2 0x331e3338776995f 0x34d2677c2e71455 0xc6c503436786ce)) (q (w 0xfc6594d13864e 0x1d3432787769967 0x8410889969a67 0x34f61788957003a) (w 0x34f414582851471 0x29ec6424d3d85e2 0x1eac17989571322 0xd0c67787730926))) (q (q (w 0x21824abcd3d0dea 0x1eac6fa8957050a 0x2d6c3d648618926 0x32163b78d1492af) (w 0x179a68ac03f0231 0x179a69ec9ed1322 0x26944f18a2302ae 0x331a0abc3611536)) (q (w 0x2bdc569874f09ba 0x3942f3803f15d6 0x464089801d010a 0x8fc02881531a7a) (w 0x22944b182ff042a 0x25cc4ba898312ee 0xa6c3c5831b1b4e 0x20242f685e902ae)))) (q (q (q (w 0xd4c17982f10732 0xe3c1a181ad0a9a 0x377a042c343035a 0xbc44cb41539536) (w 0x28b61788a2c934b 0x44a54dc9a50bce 0x1cc07081850292 0xe4c2f485df134a)) (q (w 0x2a6c516867f035a 0x214142827d0512 0x21667788610686 0x52610a86830481) (w 0xaf210acd870f61 0x2ec27986671be6 0x2a9c50d8ae50536 0x25fc45a88971672))) (q (q (w 0x7c00e8c7290c3 0x2a6e1788a3e945b 0x28c43b7850d099d 0x11fc24083e513ce) (w 0x374c24f87770b36 0x258c47c80bb09e6 0x280451489011302 0xbc44c1897712ce)) (q (w 0x1ec44b9897512f2 0x2e0454d87850e96 0xd8468985e7186e 0x164c2a6835306da) (w 0x1eac53d8a2d0826 0x307a1f2c2af0926 0x2b44430803f19e2 0x210e4218ade899f))))) (q (q (q (q (w 0x1e1442186671555 0x279e687874b0eee 0x13cc457c8af1555 0x124c51684cf13ce) (w 0xe3c1978315055e 0x24041cb88090fea 0x258c4b989831302 0x36b2267c97512ee)) (q (w 0x1dbc518840d01ca 0x28dc23f84810756 0x193c24f84a50c86 0x280451c80bb0cce) (w 0x2a6c3a5877705e2 0x1dc40728dae93cf 0x279c26e82f11462 0x259c4b188f9099e))) (q (q (w 0x165c4ba897912ee 0x20242f685e90bbe 0xe3c1cb832f0fea 0x164c2a68a7b07ca) (w 0x1eac24984130b32 0x104e17989fe87cb 0xf94267c2f3192d 0x165e3a187e287cb)) (q (w 0x124c51682f11879 0xf941428a7b055e 0xb722ccc4930f56 0x27c2073c77101ce) (w 0x19fa2f4c4dd09ee 0x2141f282850b32 0x166c265408599de 0x53c0428a4687cb)))) (q (q (q (w 0x104440e887e810b 0x2f4c4b0414f843a 0x235c4b88940843b 0x215a2ccc4110dba) (w 0x204e09380011026 0x2e9a3d2c7a50615 0x3240af481d9306 0x20344b7886a90af)) (q (w 0x183c007800103be 0x12946f481bb090a 0x157418d8dd71b1e 0x77e39a86148377) (w 0x2292406c09318f9 0x1074098487f9306 0x22a246bc05102ba 0x2dc430d48a9916a))) (q (q (w 0x144465349e792d2 0xdac46b85e694f7 0x2aae1d883f291af 0xe3c173836119b5) (w 0x56a5d3c34315a3 0xbfc08d81bb0146 0x258c44b88f90602 0x25dc45a8967114a)) (q (w 0x25d44bf89791306 0x15742778da712e6 0x6ee18d878b0536 0x25e417f81490f5d) (w 0x25944c18967114a 0xb9c66d414992c2 0xd0c1c78ba711ae 0x199c0a48776914b)))))) (q (q (q (q (q (w 0x2bdc26b852315a6 0x2bec40485f50e96 0xa6c3c5831b15de 0x2a040ab81bb06da) (w 0x113c22589b1155a 0xe641c78353114a 0x21407782e705e2 0x215a0a4c343044e)) (q (w 0x2044000415780a2 0xd0c0ab85e68377 0x17d641f835e82af 0x2b041c789ed02ad) (w 0xabc1a1814905e6 0x18a0a4c0850926 0xf5c6c84157861e 0x120406a84c2861f))) (q (q (w 0x20fe1978ad09023 0x1ad453e86671519 0x2a241098627007e 0x12946f9860f0756) (w 0x259c44b88f91bae 0x369c4bf8979116a 0xb9c5b18ac114ee 0xfc35a886090af)) (q (w 0xeac59682130c4e 0x375c2528df30c1e 0x22d44b3889711f2 0x2a6c6d3897f12f2) (w 0x1ec235acd13154e 0x25e447b88619b1a 0x25944b1896712ee 0x7d44df8ac4914b)))) (q (q (q (w 0x215c109803f041a 0x2d0a46bc8a50eee 0x28d447bc96711f2 0x28e46d3865b12f2) (w 0xbc43bb88d71446 0x1ca410a48d7914a 0x2afc00149658e4a 0x245415e860f12eb)) (q (w 0x1ddc4bf88b5112e 0x25e44b388f9094a 0x7d44df8842922b 0x1ddc109820d007e) (w 0x28dc53d86429087 0x28c4699866701ca 0x245441288431472 0x129423f84810756))) (q (q (w 0x24044c088f9093e 0x25cc4bc898312ce 0xbc435a87850f62 0x22944b2877710ae) (w 0x1fcc46b46439a26 0x215c321836d072e 0x27e2321cd1312ca 0xeac4fa8dfd104a)) (q (w 0x375c24f84a50c1e 0x22d44b3889711f2 0x278c6d3897f12f2 0x25943bb86430cfe) (w 0x15ac05d8857114a 0x183e1798d131412 0x1b4c321c5ff0c65 0xdb43f983968d6b))))) (q (q (q (q (w 0x135c24988ae904b 0xbc41578c3d09e6 0x20fc179860f192a 0x7c5e241498292) (w 0x42e00e810a8c1f 0x1bca1edc3a707b5 0xe9c1ec46f388a2 0xf761d383dc87b3)) (q (w 0x170a2dfc44f0b7d 0x114437845c3889e 0xf261d283c88de3 0x7f22e0c44f0b81) (w 0x840fc483f8042 0x1bbe22886ee83f3 0x7f20fdc02103f5 0x7c07441fd84c2))) (q (q (w 0x3b600f80ec81d3 0x11da075c01f01d5 0x112c23e44778896 0x11e6225847888fb) (w 0x10a225c44b08f5 0x740204043803a 0x11600e80448083 0x32721e3c3a5078d)) (q (w 0x113c68e447b874e 0x11462288d0a889f 0x372421c7651799 0x5c06f40dd802e) (w 0x119e221846681bf 0xf4a1e8c01b07a1 0x6c1ea43d38036 0xce00a803287ab)))) (q (q (q (w 0xda01ac0150069 0xe741dd4037802a 0x16be22385ae8777 0x1b822d6c4470b59) (w 0x112436e46e18892 0xef61ce83bc8dbb 0x1b7a234c44308d1 0xe8424546df8892)) (q (w 0x7b600c81ec8917 0x7aa06dc01701b5 0x640f741eb8032 0x215e1558ce083df) (w 0x2d4244bc6491a09 0x138c6e848af8eb6 0x204626f881091af 0x316a417c015105d))) (q (q (w 0xe9c64f48f99912 0x1c603883109203 0x1662188c3a519a9 0x110c69445998892) (w 0x259600f8cca922b 0x2dda42fc4e110bd 0x1c3c3784981863a 0x2387c7d50cf6)) (q (w 0x209c00840019032 0x206641080108fab 0x18a008c82b0021 0x20e40314821907a) (w 0x18e4208062904f 0x282415c8470141 0x219c0e140a1908a 0x20f643281c29073))))))))) (q (q (q (q (q (q (q (q (w 0x10420e1c8690385 0x2394217441191ba 0x2116471842e9083 0x122a217c8e1085d) (w 0x242c2a0448b91e6 0x211e49f86788a83 0x19e2432c93b0cf1 0x256439c4679927a)) (q (w 0x21a64ad873890cf 0x28239cc95d0e71 0x260c41e40a19306 0x15064c18540907b) (w 0x2342432c98310c9 0x254c49a48d192a6 0x23864a9895091bb 0x211a422c9531089))) (q (q (w 0x247c469484792a6 0x238e48f890891a7 0x21023eac91f0fa9 0x25dc41c4841923e) (w 0x219e4bb88669073 0x2062467c967119d 0x259c415481992ce 0x21a64b388689057)) (q (w 0x21e2442c8b51109 0x22d40084879916a 0x70e45a81c28023 0x21ba45ac96f1181) (w 0x25bc413486f92de 0x22e64b888b8904f 0x338a0ddc9710375 0x257c46248c192e2)))) (q (q (q (w 0x21264af8848918b 0x23b2439c95f10e5 0x244c48848e5928a 0x23be48988ee91db) (w 0x245ec9131179 0x244c03140019226 0x1046489841080c7 0x213241ac8b31069)) (q (w 0x22cc42d484d9166 0x222e459888a90b7 0x22c2455c8b31155 0xe9400148b19166) (w 0x105620a8002874b 0xa1d4c3a90005 0xe6c001441f883e 0xe9e1d380028737))) (q (q (w 0xa459c9a70005 0x2b3400148f3955e 0x108e4d584228007 0xf4a1e8c39f07a1) (w 0xe7c1ea43d3873e 0xf4622283d087ab 0xf521e9c44507a5 0x26d455843d5888a)) (q (w 0xf6e22683da9213 0xf721ecc44d07b1 0x840fe43dd889a 0x11ee226847a83fb) (w 0xe6a387c26b0e1d 0x8c1d3439b9352 0x22ce00988b2874f 0x108a479c9b311e5))))) (q (q (q (q (w 0x27144ba4423936a 0x23f64e388fc9217 0xa488c9bd1571 0x1d74408400393a6) (w 0x113622689009023 0x33fa038c06b00e1 0x1dbc5de49018f16 0x247e48480729227)) (q (w 0x1d1449ac3a50971 0x28040e88a129277 0x24fe3a284b8927b 0xd94039812b0611) (w 0x2546301881c928b 0x237c40b848b1036 0x326a245c59f0b46 0x10ec25c48178e7e))) (q (q (w 0x13fc4f84953887e 0x2ed44f4495989ce 0x13f464b495992b2 0x2576275891092b7) (w 0x1dbc0fd495f992e 0x259e15582d905ba 0x259a4b7c285071d 0xe3c13e8d7901c2)) (q (w 0x259e1b0832f12de 0xb024b8c17b01d9 0x19c14a49758682 0x260e21d83c692ef) (w 0x2c424d3c6230c3e 0x35124d5c7610ec6 0x2e7c1ea49b1839e 0x9d438649b5888a)))) (q (q (q (w 0x27b610b8b74937f 0x34ba504c7630ef9 0x271a53dc03109f6 0x17e455d4a9b8c82) (w 0x2aae3328aaa954f 0x213a556c4591805 0x1a546a6484f91a2 0x2ac605182c6955f)) (q (w 0x127a55cc7430589 0x1d8c3bd4abf890a 0x9cc024823a958b 0x121406780a084e7) (w 0x864303883c8143 0x2b361748c96819f 0x2b462cf85a71805 0x3612569c3451971))) (q (q (w 0x2b1458b4aef8ec6 0x19941d88d4295ef 0x2dde2ff863496a3 0x2e7e3ad81e50c9a) (w 0x2e9e41088c507a5 0x2ed63a986d30f95 0x32f25e2c50f0efd 0xf341f84bcd8eaa)) (q (w 0x1b3430e863b0756 0x2384386870b0d06 0xea43a34c3791a2 0x316e36888c0987b) (w 0x2b42639c62903f5 0x237a63ec46108aa 0x185a644c54f0ab6 0x97c3774c958762)))))) (q (q (q (q (q (w 0x1a5422f8c649937 0x2eec2604c6584ea 0xd1c0af4c9d8f92 0x2b405e8b6a993f) (w 0x18ec13481f89973 0x190413486f0997b 0x1e445da4cc78c76 0x33563c88bcc9997)) (q (w 0x13c4059855f093d 0x3386634870499b7 0x3aa671cb6f19b5 0x33c616d82df02fe) (w 0x185267fc67b0ddd 0x36fc5154d0b839e 0x347664186149a27 0x185a694c92d0c2d))) (q (q (w 0x233269ec8fb16e2 0x206c4784d4598ce 0x11a440788e69b0b 0x17fc32686149b5b) (w 0x1f241e68dc89b5f 0x1d945494dd18982 0x1ae46244ddf8ebe 0x379e6df8a7c8d73)) (q (w 0x35e26f4c2ef192d 0x37b61cc839306d6 0x1f026f9c11f0609 0x1c126fac7990d56) (w 0xd643e64df997ce 0x1b4434287049bfb 0x120c2a7849e9bff 0x1a1430086149c03)))) (q (q (q (w 0x175c37e87ce9c07 0x119c47788749c0b 0x1b4c3a987c890eb 0x381e1a9838e91df) (w 0x81a704c5210efd 0x20146df4d579aae 0x38361b58d0c9c17 0x2362707c3451bd9)) (q (w 0x23743184e118d26 0xedc4604e139312 0x1f2a70ace030c36 0x1e441ab8e178dae) (w 0x1c1422c8c5a9c33 0x15d440e4c5b8e1a 0x37f270dc1c70c06 0x20726fec7910b4e))) (q (q (w 0x1f2270ec3a10746 0x1f3270fc449088e 0x15020b3c16502ce 0x3886241854f0b3e) (w 0x29d235ec6bd0f81 0xe742504e238fd6 0xd4c5da4e258742 0x4fe09f849e9c4f)) (q (w 0x1282714c2a718bd 0x175a715c49f0852 0xef2716c443088e 0x206c45b82a312a2) (w 0x1c2a4a8c8df101e 0xb02717c4430892 0x1fac69a4e31854e 0x38d62a785d29c67))))) (q (q (q (q (w 0x38de70e829f14f1 0x1c3462d84651075 0x38e60c985d898b7 0x20ea71dc1c70c29) (w 0x295a71ec35d06b6 0x1d3c67e4e3f8ea2 0x29bc3588a6a9c83 0x39163588c489c87)) (q (w 0x242a2fcc46d0bf1 0x1ac43dd4e479c8a 0x392e2cd87cc9c93 0x206c24280a70941) (w 0x1a4c342861111be 0x385434988c09c9b 0x38341c94e159c06 0x1b3c3184e0d8732))) (q (q (w 0x33963b68ce49c9f 0x127271dc6031c75 0x1742728c3a1073a 0x1eb2729c443088e) (w 0xc0272ac5670d2e 0xdb466f4e5782d2 0x15be46d856e99bf 0x236e1c780e71af1)) (q (w 0x2b5272cc6d10f95 0x120c24e4e5b89fe 0x397e4048aba9cbb 0x81a730c3550f95) (w 0x74c6a14e6383de 0x39966338b6f0772 0xf42733c2f5192d 0x23644628c030b56)))) (q (q (q (w 0x38f470b8c028b57 0xa2c0a44e179182 0x236430188149cd3 0x39b639986349cd7) (w 0x2ea2737c6010c25 0x219a5d4c78b0642 0x1b72738c2a30c06 0x5bc2e94e739282)) (q (w 0x1804685416382c6 0x39de24284a09ceb 0x12725d1c2891745 0x129273cc97919e6) (w 0x388273dc97919e6 0x13c46c74e7d8246 0x3a062f383929cff 0x1eb41fb88cf12f1))) (q (q (w 0x2e42741c55d08be 0x3c42e94b918fde 0x1d542d18d8f0986 0x3a0a078c55d0902) (w 0x1a4432f80310762 0x116436a4e8589e2 0x1b56386870508ca 0x62608e81890281)) (q (w 0x13c42328195180d 0x3a2626f8ad89d0f 0x1eb2745c8d111f5 0x3a36278855d1cf6) (w 0x2f1262ac4df18a9 0x2d453a4e8f8ec6 0x33cc48e849f01e2 0x25cc4bc897d1a4e))))))) (q (q (q (q (q (q (w 0x120426f855d0f5a 0x303e60785d09d23 0x3a4e34c82751afd 0x120c2aa8e790f61) (w 0x49c42d88de9cf3 0x19c617f83010ce2 0x127242dc301013e 0x199474ac6130e66)) (q (w 0x32f43204e978762 0xcfc1604cbd8ec2 0x3a2466d8a1b0146 0x1574278848101e2) (w 0x25e467989731a4e 0x342a74cc97d123a 0xcf41cc4e9b8d3e 0x39ec5d44e9d8516))) (q (q (w 0x206a73dc0b30ad6 0x15d446f8e1b03a6 0x1a2c39b8729090a 0x3a5c73c849d0d3a) (w 0x25cc1d886651a7e 0x1ec44bc8c2719e6 0x300a70dc4ed0aba 0x13b42528e01075a)) (q (w 0x349c5e98dd0875b 0x2fa43814dd18eaa 0x168c3e44e798f5e 0x25ec3d74e978eaa) (w 0x3a6c34f8e9f96e2 0x3a8e4028e9c9d43 0x1c12752c6cd0c61 0x3aa66808ea797d2)))) (q (q (q (w 0x1f24755cbe70e05 0x184c6a283f69d5b 0x1a4474283b10e5a 0x3a1622f84f50062) (w 0x281a757c7410995 0x22e44184eb1867e 0x3945f64eb38776 0x12245b54eb58ee2)) (q (w 0x1a3473a4eb7890e 0xb740fb8d169ceb 0x18ea68bc5e705b6 0xf242594eb98e7e) (w 0x3af60ba80e89d77 0x3afe1e888c511b1 0xafa664c2ab1991 0x184a19ac2a9066a))) (q (q (w 0x1bdc1f84ec199c2 0x23ec5be88d10c62 0xf3c6ca8c5511ea 0xec42ff84f50eb2) (w 0xa06148828098ab 0x186a6cac2610445 0x14145d84ec39906 0x361c5d44ec58ec6)) (q (w 0x2a42763c0b30ad6 0x1892764ca770f16 0x147425b4ecb874a 0x3b3e1d28da29d9b) (w 0xf225f5cbeb0c3d 0x10e41e44cb19962 0x37e474b4ed1896a 0x3b4e29287809bf3))))) (q (q (q (q (w 0x187276ac8e3126d 0x2622188c6b10622 0x12343a34ed7986e 0x3b6e641849c9db3) (w 0x2dbc4814edd8c26 0x120424f84c11dbf 0xe62771c55f1dc3 0x3b9e0d58ee5851a)) (q (w 0x179c0cd8c6b0721 0x3a5a635cee71d02 0x261c2608e818e5e 0x18c449b893311c6) (w 0xfcc10186349dd3 0x319c46888dd0c2e 0x18c2101c903120e 0x168c2e8492f925e))) (q (q (w 0x1e6c2bb87be9dd7 0x3bbe34a87049ddb 0x3bc622f866b0e15 0x80a497c92f0e15) (w 0x32e2101c64b0bfe 0x36ba65cc54f0ab6 0x97c3794daf83a2 0x10c412fc7230e32)) (q (w 0x1ccc30c4ef38c3a 0x2ab62328aac9deb 0x18c277bc78f0f91 0x9b41054ef98e66) (w 0x23841fb870b004a 0x3bee4c5898911a6 0x184a77ec78f1805 0x1a4c1d78ce918d2)))) (q (q (q (w 0x2b4277fc45f0bfe 0x1b4c5da87cf0f1a 0x3c0e24684b29e03 0x232a708c6851c21) (w 0x232e1f8863116fa 0x3bf2782c4810981 0xa5c6c54efd8f1a 0x3c1e07681169b17)) (q (w 0x13e4138837009d 0x20de5da872d0c61 0xf2a784c18101d1 0x3c242654f0b8872) (w 0x117c2eb4f0989a2 0x3c3e6bc83909e1b 0xb7276aced5098d 0xcf45e745978b2e))) (q (q (w 0x3c4e0618da29e23 0x1cb44abc9570eed 0x135c5f04f158e4e 0x1d543698d709e2f) (w 0x3b3e0618ece9ae3 0x35ba35ac6470d69 0x3c6632387530da6 0x3c6e244884901b5)) (q (w 0x3c763d68bf10ba1 0x13343a287d705b9 0x12723ebc0e51aa2 0x36a78fc91d10be) (w 0x36ec68040db8136 0x3c8628784029b77 0x3c8e348865d1afd 0xa141098ba30085)))))) (q (q (q (q (q (w 0x3c96282877e9747 0x197474680fb1d05 0xeb207dc6910762 0x1b5c36880f9031a) (w 0x24743818e870bb2 0x25ec4be8cf311c2 0x15743c287ad12f2 0x3a2c1fb43ad88be)) (q (w 0x3a2e0f086369d07 0x33a2793c1911735 0x1ec2794c45f0ca2 0x2d46c74bf397e6) (w 0x15746d54f2b8902 0x1b446014dab8902 0x146c3bf4f2d8dae 0x1eba798c7651e5f))) (q (q (w 0x6ea799c6870f0e 0x1cb43d6429d853a 0x1eda79bc6131e6b 0x179c7874d7d9afa) (w 0x165a787c1ab0336 0x34122cbc17502f2 0x35f2682c69103a2 0x237447d4f398aca)) (q (w 0x1d7c3f7877c9e77 0x3cfe40387809e7b 0x3d063af87ef1711 0x1e02401c8030f01) (w 0x2fa46744f438a26 0xe3a7a2c7850f5a 0x12727a3c353030e 0x3040894f4996de)))) (q (q (q (w 0x2bb424e4f4b834e 0x1d7c3f6877a9e9b 0x184c6a283f08fdb 0x3d3e5e98e969a8b) (w 0x184a760c6911d81 0x19027a8c98518ce 0xf3c6f54f538ec2 0x174a7aac75b01aa)) (q (w 0xafa606c7cd181a 0x201c5774f57867e 0x3d663b08bc495df 0x2a82792c7631e49) (w 0x1c22522ca450d3e 0x173e0ca85cf1e5a 0x3d6e3c3868f0f5d 0x13027aecbc70c6d))) (q (q (w 0x165c2284f5f9cda 0xdb43b583930722 0x3d860d383988b2f 0x3d8e03e807f0e19) (w 0x3d960d5819b00e5 0x20527b3c1d10c35 0x91c3194f698396 0x5c44104f6b8496)) (q (w 0x9242ec85d30106 0x4640ba81149edb 0x3dc607081169edf 0xeea7b9cb590c29) (w 0x345a6e7cdcf116e 0x167442f4d178ede 0x154c2cf85d08b3b 0x365e6cb8ca48aa7))))) (q (q (q (q (w 0x3943b8850717d9 0x1cc07082e09eeb 0xb86146827f0bce 0x1742735c6011cd5) (w 0x120c2504f7788be 0x184a726c6111c9a 0x3dee2508f798e66 0x30f27becd8d0f59)) (q (w 0xc02156c423055a 0x5cc68d4f7f863a 0x157c4088a049a37 0x3e0e3ff8c129f03) (w 0x3ba439687331939 0xf3c3aa84e10b46 0xb6664082d8993b 0x1d845f5cbeb198d))) (q (q (w 0x6442d18b9a9903 0x3ba64fa8b1b161e 0x32943d88565149d 0x262c5c5891d1dd2) (w 0x2ef2774c785130a 0x1e146da4f85874e 0x3e1e2b28bf29b6b 0x3e2605d80b113dd)) (q (w 0x23e106808f041d 0x21827c5c56b1d11 0x22545af882912f2 0x77e0ef82bc9f1b) (w 0x45a7c7cccd1ba5 0x172c3e44045808a 0x2f4c32386d319d2 0x3e464bd88e112e6)))) (q (q (q (w 0x3e4e060851d0975 0x21927cac17b01d5 0x84a7cbcaad0dfa 0x3c945424f99807a) (w 0x2a1c27884e51506 0x3e6e26b89e11e7e 0x3e7679f880508f9 0x27bc4f984d913e1)) (q (w 0x13c426f8b0c9f3f 0x2bfc2728afc9f43 0x135c79f8f9f1f42 0x18ca7d1ce8f1f3f) (w 0x2f447d2c5ff0c8e 0x2f4636987851d2e 0x30b44f989f913fa 0x27dc4fa8f3f100a))) (q (q (w 0x3e9e3c089ff13e2 0xafc34883151a01 0x3eae5338b171f53 0x13945908fa914d1) (w 0x135c6164fa99f56 0x3e9418a8dba9f5b 0x36ee34886d3057e 0x3ebe14f835505a9)) (q (w 0x1d844d584e51639 0x3ea44b98b7d0d6a 0xb943a4873f1e7e 0x135c3bf87631f5a) (w 0x139479f8b229f53 0x2c4a7d6c4d71632 0x3cfc4028b1f09ca 0x139458d4fb189ae)))))))) (q (q (q (q (q (q (q (w 0x3ec47d48c1d1e7e 0x1d8c61f8fa71f5a 0x1dfc3a4875f0ec2 0x1e0478b8f9b1f46) (w 0x8340f0877309ae 0x3ba45094f1784da 0x3a5c18a833d067e 0x2c6c3c286d3057e)) (q (w 0x2cac60e8b2514d6 0x261c74084c2983b 0x3e9449b893311c6 0x3092740c5a30da6) (w 0x1a4418a832d199e 0x3a045368b31057e 0x1d2439f80d50b46 0x2df47d24ee98ec2))) (q (q (w 0x3eac7d1c6d312e6 0x1d8c3a4873f1356 0x2c746dd8a689357 0x30744d58ee91642) (w 0x1d2439f877305ca 0x26ae61687630ec2 0x2a1c5488bd11511 0x1d244d58a8b150a)) (q (w 0x30b43b187610eca 0x3a4474c87ac9357 0x2a4454187850aba 0x2c0a5e8ca85150e) (w 0x2f4c4088e970da6 0x283260ec5a31a4e 0x36ee39f8a651eae 0x36ec240855d0939)))) (q (q (q (w 0x307447a89171e4e 0x241260ec5a30f0a 0xcfc50c89058abe 0x29cc58482bf0902) (w 0x1d2439f85a3183a 0x1e140518e8c983b 0x299c58b8afd0586 0x128260ec73f183a)) (q (w 0xc540518d0119ea 0x2bfc15f82c30902 0x30745908b0d14d2 0xeac3418bd105ca) (w 0x26ac311861f187e 0x1d7c39f8f3f185a 0x2f463b187610eca 0x293c60ecb8b1949))) (q (q (w 0xd0419e89311642 0x1b4c15f8fa5062a 0x293e58e8b1b14d2 0xafc161833f018d) (w 0x29ac06a8e809637 0xb945278a6714da 0x9243c68aac9b77 0x380470285d71d2e)) (q (w 0x24cc5b7891d130e 0x3dc0698931126e 0x1b4c2d18e811f4a 0x2a1c5448a83016a) (w 0x267c53c8a8b150a 0x2c6c6dd8a5714fe 0xffc28d85210c46 0x84c10681e117a2))))) (q (q (q (q (w 0x1d2439f8f1704da 0x34e3b187610eca 0x9a45e8c67b0de5 0x29ba6ddc7230e42) (w 0x36ec702ca8d05ca 0x1e0428d84011636 0x1d843b2875f0e7e 0x6441aa8c0c9dd3)) (q (w 0xcb450b8c250aca 0x168c53782bf067e 0x2c4c58f878505ca 0x1fec4028b37151a) (w 0x8340698ee9100e 0x1cfc78b826d0426 0x34e3b187650e92 0x1d7c59c88051dd1))) (q (q (w 0x214642880fe9dd3 0x2c8c2b281910f66 0x146c58d47b3900e 0x1a643d98fa78f02) (w 0x286c612878b1dd2 0xcb40518b3f14aa 0xc541a0833d067e 0x35453a82bf0586)) (q (w 0x34c6ef8b1905ca 0x83439f875f0ec6 0x3c5c1368213004a 0x1ece1a48a4681a7) (w 0x30921a4c349058d 0xcfc1968a1b1d8e 0x377e3f78d3494ab 0x2a02763c0d30ef6)))) (q (q (q (w 0x3d3a531ca6305ca 0x3cac74888f50df2 0x3e8a748c7850f8a 0x3d3e3d68ee98ea6) (w 0x3a4423e8f211221 0x2ad455d83a5082a 0x3cbc0108a5d074e 0x299a748c8070dea)) (q (w 0x3a42790ca8505ca 0x1dec136820d1f32 0x3e8e6a980029d23 0x1d5406a8e8111f9) (w 0x24444858a2b198e 0xa9c3118abb083e 0x1f1437a802103c2 0x3ebc44d8bcc9f57))) (q (q (w 0x226e3aa80d506aa 0xffc1fd8fab1635 0x1dec3bf8bc5100e 0x84c1068fa31d22) (w 0x34c7978f1704da 0x159460643fb9d8e 0x2bfc5848a0d0b46 0x201458243ff8eaa)) (q (w 0x3e45b78e889637 0x15745e68c0d130a 0x2f163aa87850b46 0x3122748c805163d) (w 0x28c6d54ec7900a 0xfec7634f17862a 0x2ce2069c0d30ef6 0x1ad21fdc7ef100a)))))) (q (q (q (q (q (w 0x1e147a746b58ea6 0x34c64b4f4f8d22 0x1eb438085d081a7 0x26144c58b8b123a) (w 0x1bf437c8f1c9f57 0x1e142d18fab1d2e 0x363c15b87b08df3 0x33f41678bcc856f)) (q (w 0x1d542d18d2717a6 0x15340c385d2859f 0x3eae41f82108dfb 0xe441b28363007a) (w 0x191c30a43638666 0x125c5d74fad8bfe 0x1eb44bc8c270c32 0x20ec2d387cc9f67))) (q (q (w 0x3eb27dac7571c7a 0x1ba43f04fb78d22 0x1bf41cc4fb986de 0x1e0426b83470f7e) (w 0x61c3c88c0c9f77 0xe64612854d06a6 0xd1c1b187bf0722 0x168c54089a109ae)) (q (w 0x1484543850f150a 0x338c4814a818f02 0x338e1b083909207 0x3ef600e80210421) (w 0x29a653482e5150d 0x3efe54182e514c9 0x1fbc74c841b14a9 0x29562ae8481062a)))) (q (q (q (w 0x12ca74cc7fb1641 0x1fec5844fc1874a 0x3f162a68c0c9f87 0x100c21f803d1f39) (w 0xf0c6118b470812 0x29d41728a928787 0x2d1e4028b129527 0xaf27cecedf19f9)) (q (w 0x20145974fc79f1a 0x20143fd8b369f93 0x375c18d8f8c9f97 0x3f1e39b8fc69f1b) (w 0x3f361988f65071d 0x2dbc67e80f51d11 0x174c48b89191a4e 0x3f3e7478b4681eb))) (q (q (w 0x3f46272855d01e9 0x13645fe8f17179d 0x3d62af80f497fb 0xafc44d838b172d) (w 0x3cbc5f0873f151a 0x226e6198c250a36 0x2f145fe83551519 0x30cc612889b160a)) (q (w 0x3f3c74789f91f62 0x3a441fd8fcb0f0a 0x3e746c7489b900e 0x12047e880f901ee) (w 0x226e402889a81ef 0x226c3bd873f1f4d 0x1a0c3488ddc9137 0x2cc2b58214978b))))) (q (q (q (q (w 0x15ac63f849e97fb 0xcdc1604c7f8166 0x3c5e74789109bbb 0x2ad2384c6cd0e11) (w 0x1a447544f9d9e5e 0x3ec639f8c5e9f4f 0x261c7e7c35519a9 0x20446198bb9184a)) (q (w 0x3cfa7e8cb170b46 0x3f445908fd38a42 0x3ec65158e8f1f62 0x1c1434a8b5514a5) (w 0xb34683898911c2 0x2cac27286471d02 0x1e0479f83c31d32 0x35428d847b0da6))) (q (q (w 0x2c5c58489d31662 0x1d2439e873f1d1e 0x1cfc7d88c5f0ec2 0x294e44d8a2b01a6) (w 0x3f42482c4811209 0x3f0c2908e991aa6 0x294c797877b0efe 0x3da529ce8f1456)) (q (w 0x1d5c4888e818b46 0x124c7cf8fd31576 0x3e9a7cfca531d1e 0x6441ff4fb18c8e) (w 0x2c3a1ffca0d15fe 0x26ac52784e51f52 0xafc1c5820d03c2 0x1e0439f8761187e)))) (q (q (q (w 0x3f4c55a851b1e5e 0x3a3c15787571f3e 0x32d47d349ab9136 0x2a2c54486d30c8e) (w 0x1cfc39e87610786 0x146c7978781089a 0x3e6c5438e811506 0x2a144d08fd30eaa)) (q (w 0x3a3c0698a531356 0x2e4469a49ab9136 0x3a024d5c9ab149f 0x2f3c4d54a538eaa) (w 0x28442408bfc950f 0x28465868aff1d32 0x25cc3998b7d0c71 0x1a643a986d318fe))) (q (q (w 0x2c4450783d10f62 0xc5452a855d149a 0x30943c8833d067e 0x2eec3e44a55865a) (w 0x1d542d186d319fa 0x1e4452a8b171662 0x55a52ac32d184a 0xd5c1ac8c0f08ca)) (q (w 0x1d542d186d30aca 0x26dc5818a0d07fe 0x29545848afd15ce 0x1e4406681e11422) (w 0x3e1461282dd05b6 0xc5419f832d070a 0x3a3c1ef8d53150e 0x1d9479782a71136))))))) (q (q (q (q (q (q (w 0x2f8429084d71b7e 0xb2417c88a3118e 0xabc0ff87731356 0x3a5a17ccc97149e) (w 0x261c3d685d10dee 0x168c3c289791236 0xada1ffc4d90aba 0xe4a15bc7850aba)) (q (w 0x1c61b2807300e2 0x37e244dcbe71d2d 0x132a451c6470da6 0x231e1eb8b991782) (w 0x3e924d5cbe90f59 0x36a41114a1183c2 0xa34039894502f6 0xb6c0f88fcd050a))) (q (q (w 0xaac1b0833105ba 0x88e7048aba82f7 0x325c17c8fd314d1 0x25143b28222928b) (w 0x25163b28fa28447 0x3e7252ac28d1f31 0x294c78b4a698eca 0x13c43b28d530006)) (q (w 0x29a61118c9714d2 0xb7a543cfc70429 0x13945294bc183ea 0x3eec1478e0497cf) (w 0x241474b8a030da6 0x349c48b84e50eae 0x168c4088bb9130e 0x29b45398d5f14ae)))) (q (q (q (w 0x2f9c60b8be717ea 0x1a4445148118ee6 0x29b47028a6b120b 0x1d844028c170786) (w 0x3cbc22687810e7a 0x3c844088a650a36 0x34c3b9899d1d1e 0x325c17c8a690446)) (q (w 0x38144828a889023 0x201454883c31516 0x1e04616873d0ec2 0x268428d8f2f089a) (w 0x15346608f808787 0x262c5b788e3093e 0x3d2226c481130a 0x2a041cb8a05030e))) (q (q (w 0xd4c3698e05051e 0x168c3aa8bcd1d2e 0x1d845458d5f0ff6 0x11345f38a911aa6) (w 0x2d454887fb1abe 0x168c1e18fbf17ce 0x3a3c54240f585ca 0x20441728f9b01ea)) (q (w 0xbe4069822314d2 0x240c50c40d3992e 0x3340bd85a319fa 0xb744e98af9162e) (w 0x17147d083611aa6 0x1cbc39282ab0eca 0x1e143c88c251d1e 0x1c207acc9701a6))))) (q (q (q (q (w 0x1d841b1828d04fe 0x354c3fd83330e7e 0xbe453189a11522 0x30943c28783192e) (w 0x2c22038c0d30f22 0x354c59042239aa6 0x3cbc11180f51fa6 0x325c17280710eca)) (q (w 0x2972038c0d30f0a 0x1c603880d385f2 0x325c17c8b911525 0x1fbc6df80f580e2) (w 0x1bdc37f86328447 0x36ac60387590e5a 0xc9c0c88c7f1666 0xb6c50d8f8503c2))) (q (q (w 0x3094155817b06c2 0x2bec3b283fb1b4e 0x12042ae80b513ae 0x246c4bc88f516fa) (w 0x2cfc6df8f2b19e6 0x143c1118b0b1632 0x34c64b807109ae 0x1dfc07a87651e5e)) (q (w 0x2c8a069c0f50eca 0x1fbc6df42239fa6 0x3d403880d30446 0x1c607a87651aa6) (w 0xb72069ce6d0989 0x3a7c7db40f59f2a 0x2fc43db42238d22 0xbe60c885650bb2)))) (q (q (q (w 0xd8e60380f90949 0xf0e00f802105bd 0x1eda226ced1096d 0x153430986ff9252) (w 0x204625b84b50756 0x35522eac59b0ba9 0x16fa481c55d0dfe 0x24163f087df0306)) (q (w 0x309c7bd82b91a99 0xae632e83b119e6 0x280e50783431499 0x298e19281d70579) (w 0x25e46798c271d29 0x117c17c4a698f6a 0x3b543184a8189f6 0x2a4e3ad83cf01aa))) (q (q (w 0x1a540eb8d691f59 0x2bee471892a95f3 0xec422f8e831a7d 0x15ac0598d889773) (w 0x86c33c4bf18902 0x238c39c46798d9e 0x20e44984c3f898a 0x79c10c81c90c6a)) (q (w 0x20e614f85ff0eb6 0x32d653682e51515 0x330653e82e514bd 0x2f463918bd10e41) (w 0xe5c6b4c267107d 0x8341478dbb0be2 0xb9454845f1851e 0x10d404a84789b53)))))) (q (q (q (q (q (w 0x8326fcc71b0e42 0x27f2388c7111b76 0x2447d54da99b52 0x1bcc20c84791b77) (w 0x1c4638887231bf6 0x10d423c80691b75 0x17c4388871b0e42 0xa3c3c08bf51b7e)) (q (w 0x17c65c88071100a 0x185a107c043041d 0x192c1d88f5515f6 0xed45b547118bfe) (w 0xb4431a4dbb875e 0x381623083f69bf7 0x35ea704cb611a01 0x175a6bdc64b0bfe))) (q (q (w 0x23c107446188c2 0x83e311890a811f 0x2dda736c7651779 0xaa46124b778c96) (w 0x2612741c2bf1d03 0x33346654c1d983a 0x2fbc0598d469d33 0x260a5f7c1910abe)) (q (w 0x3004311861f095e 0x1b4c64e44af8f02 0x36a453949838ca2 0x32d44c18f209803) (w 0x2a22768c7610ec6 0x3b5651a8a6b05c6 0x3ee27d878501f5 0x3c5e17282ef1441)))) (q (q (q (w 0x3c5c52b82e9143d 0xe4c13f8f649e57 0x23745084f818722 0x3092508c9891df6) (w 0x3dac5684efb9996 0xadc743870b0e66 0x2e2c48e88dd11c2 0x2624343869716de)) (q (w 0x3d1460789851316 0x1d4c3698651176a 0x15743c2845f09f6 0x2e8c387863a856f) (w 0xc941368a43071e 0x3bc68085cf062a 0x15440c6818707be 0x29fc53c8561133e))) (q (q (w 0x290e5b08a888b9f 0x226a2e7cbc50b9d 0x6340ca85cf1e5a 0x29e44cf8a7f0f0a) (w 0x159450285510ac2 0x2f4c6e48e968b9f 0x13ec2e78f0d122e 0x173e2d182e50f0a)) (q (w 0x175c0c681951e59 0x25f45e9891d1d2e 0xf642d185cf12e6 0x3efc792877b1e42) (w 0x3cac2ae85610aa2 0x1e1422f84fb07be 0x3bc7688d531802 0x29e44cf8a7f1342))))) (q (q (q (q (w 0x2bb4544456185ca 0x3c947df80fb094a 0x17642d180f91e42 0x25f4679891d0ba2) (w 0xb9422f84fb12f2 0x3bc7688d531802 0xb945e287850f5a 0x3bc7688d531802)) (q (w 0x290c1d645618ac2 0x3c847928fbf01f6 0x158465a86511306 0xb9453f899f14f2) (w 0x3b446a98c0109f6 0x2d84535456181de 0x3c947df80fb075a 0x32d432889831e42))) (q (q (w 0x3b446a98c0109f6 0x266c52d8a6101de 0x3e45a145cf8ac2 0x25f4679891d0bb2) (w 0x29ac5b087ad12f2 0x117c27d80fb0aba 0x107c66340f98f0a 0x3724756489b8f8a)) (q (w 0x1bd44ce889a9487 0x3e47df8f2507b2 0x30042b0899d0b9e 0xf7c0778ed11aa6) (w 0x29c41768a5681f3 0xb941798a8e8ac3 0x3e466045618ac2 0x3bc795856100e2)))) (q (q (q (w 0x3bc0388b7a81f3 0x226e1c382d88b9f 0x31aa53fc3451b79 0x3eb2576c7fb068e) (w 0x297a5b0c1d70d2a 0x132a5d1ca2905de 0x300616d8bc58e8a 0x28ba635c7911849)) (q (w 0x146c2d18a3d01ee 0x1dfc5188d5309ae 0xbbc3b287531d1e 0x2f9c7ac8a3081ef) (w 0x354c51e8f2f145e 0x1d9417780f7146e 0x32d65f080f881ef 0x299c5298c171b7d))) (q (q (w 0x135c28d850f14ca 0x173c5d180f7196a 0x290207bc0f90ee6 0x3d469245cf868a) (w 0x29b207ac3330556 0x1d544c185a31486 0x29947928a6707b2 0xf7c53580fb0d22)) (q (w 0x267407b866b08be 0xbbc6a98a730f0a 0x29b2521c0f90eca 0x294e4c18e971b92) (w 0x3c945d1c3ad14c9 0x34bc1e68a5314ce 0x252c4a78bd3119e 0xc422f84fb0e1a)))))))))) (w 0x296c53080f70cd6 0x354c53987851336 0x32d617780f90eca 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(1,2064508),(8,130868728892618215167950853),(25,9740061028098951421956),(26,9740205143287027277828),(27,9740205152083120300036),(32,92369178460297),(33,109961364504713),(34,65289373713512167852130448),(39,1582216129874555527191914881269764),(49,14942214005766452543494),(56,136902687924376),(66,995364245246484533),(71,109962505535640),(80,1022564164152757960321387364371),(103,1022569604466520189188582965283),(105,59489889687644719326815724927050891286),(109,10256632915856673923093),(110,10256777031044749778962),(111,10256777044239291965458),(115,968378385771675807),(116,100066162573463),(117,117658348617879),(118,117659959279767),(120,58492969240458362000006767995570003993),(122,626473226818890292473888170136),(123,75262273670896483157213209),(124,6715425560589775937561),(125,314474553079768624538829004825),(130,6494015113553058668695),(133,109961968525449),(159,841825826218405930010635640852),(164,435807185773713844141019537461),(167,2150158270771006118235230364327970),(169,837765198806908986),(171,14794640053176776130566),(177,12986944727638819987479),(179,14093884496544901898271),(189,74356538807131809554604166),(196,703177749821822150881258446868),(203,193132549993065123368197554182),(212,88521223381088),(221,14499438098204019703812),(225,130869835760325128897200163),(239,7221300422609028972433429892464660),(245,10846928735012546469922),(246,10847144907794660253730),(247,10847144912193109418018),(252,100067236446375),(253,126455515512999),(254,126456052408487),(257,6957158679035360798895278043725865),(263,1605732),(266,309521885453440587979123294228),(270,3137913),(273,37783433377474536360345636),(274,128655344099495),(303,77380624486822979907141840),(313,742796666782169733297973993489),(320,8892258482369363951750),(334,118779396986073866154590212),(342,619044377214654560521313239220),(347,11602063196713695703502215557024046227483980406790),(348,1042379669217645936607092088885),(359,1022576860345939323076309852215),(364,104465886920854),(368,609128765760422809684480827526),(380,309517654397539374763851620377),(388,855787295844155546),(391,69823436044569111323549849),(392,9445872508951535927484),(410,12550840493),(420,99517413433492),(433,58492928143315869642779649264419635225),(434,927846539149312134),(435,12819325054),(461,67),(466,1613958),(467,199),(468,1728646),(470,11602063196714526613006161938706478144710674423814),(477,11953868503918762827780),(478,11953940561512800755716),(480,129757741686985),(481,135252212596871),(483,116561924391109),(484,125358017413317),(485,125358554316997),(488,179226167279687),(489,179227241021511),(490,179227241136199),(492,117661167575174),(493,126457260597382),(494,126458200121478),(498,9076770979996205891679),(506,812120101421584147896101642248),(509,141303955308656),(511,126941897095542867908812885),(520,14942340130748496445506),(521,1143997876692525109),(522,1679494),(525,1711437685778513980),(526,1794182),(527,1925254),(529,128657491853447),(535,126941195970631135958433804),(549,1080978823225868432),(550,8412688192243150422164),(551,1004400035360940166),(552,1076457628526428294),(560,106389051217824415410814993),(563,12396644407632368042000),(564,12396716465226405969936),(571,1080987069898653896),(572,1008921229187940496),(573,136905775177862),(574,1080987069898653840),(581,20740322732754371146143315303440215204886242904478281329852420),(584,5152341173534668555024111376777366),(599,1153058409174073525),(614,999917878962077846),(615,10201538613),(617,85770296074293),(672,124826092304153396034289690),(675,8154447273364238590130),(681,106390158035981287140491293),(688,136351657132057),(695,2150173130585465956269840052797468),(698,107598235323379625314517013),(713,1135030266232471708),(715,9445881515048527388806),(716,277332120402588647808542720046),(718,58492968690803916396138685208862466117),(725,1416241615616677107347849597960525432068636678),(726,12913153249393756520478),(727,12913288357932669026334),(735,1008928926708973726),(736,1144037465621479582),(737,1144036915530088606),(743,1139514621653581868),(746,12987512183940916576288),(750,9298154428528259072029),(755,927846538880876678),(756,963853891261898837),(759,7969961814378463568008),(760,136905372278936),(762,193137688850243785514731831302),(764,77380144799411771899748512),(775,100065961246871),(784,1697925787183448124),(801,108203214782563847118823462),(823,13134581738870691110980),(824,234973840395912376422046390803157348393671558875545618),(825,9076653868811560542377),(828,8518914125059426593619907929661485),(831,92369178271797),(850,132506923606212),(858,13208440776058035019814),(860,139104127131760),(862,9335178527112722612397),(874,4103490942106170490968169530094585216715964422),(878,13503521126143666995246),(879,13503584177088541573166),(880,13503584176538450182190),(887,1080995317913796782),(888,1144046262788374702),(889,1144045712696983726),(892,314474553079750607391741894705),(893,14094388937636923261046),(894,12987503211926369583192),(895,1607853793696514108),(900,13577880060690826919984),(903,141303285129407),(904,2089338279663635848318868003258393),(917,1080989263283986477),(924,15790962431127678763058),(954,9408767324130752200838),(978,8670825501939333480618),(979,57430913249737598852890775),(985,103915996815404),(999,1720444884026638398),(1000,99135754527523827993837585),(1002,129659803073003585993244677),(1003,636378258290456873903437832345),(1010,1153061708313116862),(1011,62870636635070971071570060),(1014,17114800369),(1016,927838841360072838),(1025,136905372737752),(1030,927846538478362758),(1031,14352044320389790793794),(1032,35893476559417857741561012497716887612),(1033,1825580282690812405835944039596036),(1034,14647012050793696116740),(1035,1112493574183149722),(1036,127241951433774327643832325),(1037,15089733908562725355524),(1038,15237560108916392214578),(1039,1715937986401337432),(1040,14610172612439680614406),(1041,765084727195193116863389728804),(1042,1148550408412987552),(1043,14351918195407746891782),(1044,3514709),(1045,127242468005662085500534803),(1046,3547417),(1047,193140408490553001469529890820),(1049,3252489),(1050,3350793),(1051,63477898215840277688793395428265082942),(1052,257522661737771761182796259363),(1053,14462598659850004201478),(1054,124825206662251983023669283),(1055,126456052433063),(1056,129661279064764051601522700),(1057,1121500773102297238),(1058,128452353245149422426816524),(1059,128452869835063674763231274),(1060,3252503),(1062,3350807),(1063,2695449),(1064,115153431089379335219609608),(1065,14020088513050473963580),(1066,3219739),(1067,9224218816401341014189),(1069,234973840395912376422046390803157348393671558875545623),(1070,3547421),(1071,58492968690803916469930165103328043077),(1072,940937193163656650380506791956),(1074,124826092376219787239112746),(1075,15385134061506068627506),(1076,15532708014095745040434),(1079,3186983),(1081,3252519),(1082,10884011393588184809488),(1084,3547433),(1085,3219755),(1087,3383611),(1089,309521886043610277204814233612),(1090,3547437),(1093,3350833),(1095,3416373),(1096,119859250946199),(1099,13134626775416653520932),(1100,3383607),(1101,1157525721427787926),(1105,2576168111189487141387865214869552),(1106,113945870599076777038413844),(1108,3547451),(1109,3350845),(1111,108203030288100962167349295),(1112,3350847),(1113,7),(1114,3187015),(1116,3219781),(1117,3252549),(1118,3318085),(1120,14499618272979467206722),(1122,3252551),(1123,63475626843485819319231773257329754230),(1125,19608344260406572436250161416688418884),(1127,3449161),(1128,3481929),(1129,3514697),(1130,4989982851225225242723798423306374),(1131,1693419987324903511),(1132,14610298737421724516418),(1133,4361228153512207949545118010441862),(1134,3481959),(1135,15053020595190753755202),(1136,3481969),(1137,3514711),(1138,3285329),(1142,3318111),(1143,14093884496544566927454),(1145,79),(1147,15533189884961551458324),(1148,8412688191692790612104),(1150,1884262),(1152,4612172439626294001684),(1153,2535568626940816239309221714796604),(1154,633902378359595186578265948374),(1156,207),(1157,1867876),(1158,1153054011597389993),(1160,1753174),(1161,127006882062505),(1162,2292174757820739162940198795452420),(1166,3514721),(1167,95668115996806),(1170,110512261349529),(1171,819738703185747992),(1172,3121509),(1175,2393604140929073032062179803185200),(1177,3449191),(1178,990909030103941254),(1181,990909028023566470),(1182,8412471988114417819676),(1183,990909029164671124),(1186,16711606396),(1192,2531773935528479268854081369311158564116229034123961876484),(1193,1067470223769706644),(1195,309521886523486864888958779480),(1196,963880281621602393),(1197,83571004678233),(1198,117655865073689),(1199,117657945710681),(1202,77378853360664284933316752),(1203,62266579616690820172947590),(1207,855787294904623264),(1208,117659959255191),(1210,139100369076372),(1211,8855234388183685071007),(1216,25942680003081725013854013281011702741382419578886),(1217,4685981958111478079561),(1225,1277980),(1234,92368037421109),(1235,15369666760),(1237,1661896990164615260),(1240,107598567378293647781240873),(1242,30830781559934586322026502),(1247,111225344855152482161369129),(1267,13909331477518141128740),(1269,9076793500193768792262),(1270,106179065807071620372715647736749119029252),(1281,963874229877833756),(1284,140754200232151),(1288,4270822756007058008496357569113677248999268420),(1299,127005875372201),(1301,1490998),(1302,7822230223157177032839),(1313,616563054977237296579753615385),(1314,8412553061708635938874),(1315,1409068),(1319,2039934),(1321,519992334432427156660197960341916360450100),(1322,13490266257),(1326,1474612),(1329,93091900251237576618647572),(1332,20771662155537440301522509057554415676),(1341,99136086609449551411879961),(1343,1153060605579862185),(1344,309519165960682791220285775897),(1347,2535603285634585296712882928779284),(1353,18278994567686643269904583095247888409),(1355,1153024870512328767),(1357,1107994371125469286),(1363,9445732885816805687392),(1365,812119194395164532798566768648),(1366,18777495616067495222860172620810403846),(1367,107598567364772951415431204),(1368,12617949205),(1370,1736788),(1372,138001327235220),(1373,1835104),(1375,12544200349672429223955),(1376,100065759666229),(1378,17181909207),(1380,2031736),(1382,10200997929),(1384,21103644608692609047026881621257224198),(1385,1153060609002799277),(1388,12544200349672563974164),(1398,76473745497016142551818374),(1399,16711950551),(1403,1153060059783069782),(1404,279805582444863566835836362772),(1405,2924887),(1421,1157562007659872340),(1440,16577429685),(1441,12544817345020604096532),(1442,1080990369707925609),(1443,1157562007794090070),(1444,139653412757623),(1445,117659958976631),(1446,963853891261964377),(1447,106389641527145573267013661),(1448,7221379648655332684584615657373716),(1449,1026913077574344741),(1450,12148162733),(1451,193133457167108237248782532614),(1452,3088741),(1453,3121529),(1454,1711436585125773371),(1455,3449141),(1456,13134590743870720876589),(1457,100066833408053),(1458,1153060609606910133),(1459,9445872513900143747253),(1460,9445872513899808170197),(1461,2150158270771006118228631549427716),(1462,16980517093),(1463,3416405),(1464,3481957),(1465,2924853),(1466,1582191371073917402547305542893572),(1467,108203214751036998446268454),(1468,7379521872338403115080),(1469,1638472),(1470,3383655),(1471,2941285),(1472,96768365895825),(1473,7379490355936701775896),(1474,117110136520857),(1475,117110270763161),(1476,1153058410315030681),(1477,3416445),(1478,3121461),(1479,2474709017822220544144454808125460),(1480,2089209),(1481,16175112365),(1482,633902378027238503340131426438),(1483,11812544551),(1484,130857387614409),(1485,106390084249006641569333277),(1486,15089787958356128956422),(1487,13208332683067693391913),(1488,117110606307481),(1489,1299690922247233364615346543623807258799983472186228940806),(1490,959370086871089309),(1491,252563344724350988826827685894),(1492,1711436583582261277),(1493,12580949703387970306068),(1494,3121467),(1495,309521886412716319656584380466),(1496,9076798002144061595846),(1497,3547445),(1498,14093884496544566927422),(1499,1008889887535603797),(1500,18777455061153924259860108591612723208),(1501,3137879),(1502,1108012515215204521),(1503,9335178530960543547549),(1504,9076838516396282683542),(1505,106390158035981836896362528),(1506,9076798002144061472947),(1507,3088743),(1508,113945612425733335698653222),(1509,3449209),(1510,14093884496543493054526),(1511,12617965749),(1512,77380624486819679626985646),(1513,3383679),(1514,136905708183705),(1515,136903493574809),(1516,16711876823),(1517,14161453204),(1518,16980025492),(1519,139102516584601),(1520,16711876791),(1521,139100771754162),(1522,139100771770549),(1523,4686035998007800537113),(1524,3121521),(1525,9372054006909684719814),(1526,9076770979996407218326),(1527,250093207633782277213681590297),(1528,2535603290470288584192343247396889),(1529,309521885637935054162676383776),(1530,17181909223),(1531,9445872513898264363165),(1532,972894631594459205),(1533,140754200355032),(1534,309521885305853122939820679193),(1535,17181909171),(1536,609133602681357529796379599014),(1537,2150158270771006118235229424582662),(1538,115457101795695840444506167),(1539,106390084249003342833516576),(1540,140754200223957),(1541,1112506218566819993),(1542,2576168112700238546999185020272672),(1543,2576168112700718175857000131002448),(1544,140754200232119),(1545,1153054011731607721),(1546,977365239832690760),(1547,1157524068603199540),(1548,7859218298441441656968),(1549,132502493905032),(1550,14130777986340447813677),(1551,1013420427345838216),(1552,8117540287062857916569),(1553,129757741752521),(1554,1523770),(1555,3449189),(1556,954858789118541908),(1557,977391630326628436),(1558,16980582616),(1559,139104932995288),(1560,140754200109209),(1561,1532085),(1562,846776245948989464),(1563,70620227320833667381390249028343111728),(1564,1376296),(1565,3088725),(1566,137455463710854),(1567,2474746155116704740840080767598614),(1568,9445872513899338105005),(1569,97318121373740),(1570,761199605618442284),(1571,95119098560648),(1572,1966192),(1573,11879653488),(1574,102763159216205215224274964),(1575,127008023060646),(1576,114852565098906732856778781),(1577,594278926672802243065335120008),(1578,2292169807874376606242710715834388),(1579,12544330953511867547668),(1580,103368729025234195102449734),(1581,33615953909756450349072306871418365109981552033798),(1582,9445872513900143411373),(1583,16980025522),(1584,1876102),(1585,1135009364772757533),(1586,2292169807269766059423063941128228),(1587,3416421),(1588,3023205),(1589,12483289211),(1590,139104932667545),(1591,118761148981384),(1592,113945870599076777038479420),(1593,95668787273831),(1594,11342512263),(1595,100617059377302),(1596,136905171460262),(1597,609128765760427308884987871366),(1598,21103644608692609157716357112402395142),(1599,309517654065484471737709207577),(1600,9372067517708566831302),(1601,2924885),(1602,130857387352233),(1603,11400556267445663858724),(1604,123314344747336099095494722),(1605,118760745795718),(1606,1153061709118554295),(1607,11812544521),(1608,1121520012542263432),(1609,13134626772667739963428),(1610,107598235323386772274618404),(1611,1245208),(1612,1607853794636169308),(1613,1080995317913796785),(1614,38387453524891685003911241),(1615,9335043381186522153100),(1616,1711436584052031547),(1617,107900983300638041969311782),(1618,14020097521898190503981),(1619,8523368657784919367830),(1620,1873563973359304792),(1621,1144019321196298385),(1622,139100369076397),(1623,59157542089216054855065195877165727765),(1624,9445872513899271094469),(1625,1085478022726099097),(1626,5050765688110972895829053202047001),(1627,125908377215085),(1628,17614238568164229386743450646725435398),(1629,16712081624),(1630,1121523314097307816),(1631,1085463728806477960),(1633,9187437901749918285960),(1634,140204713124056),(1635,9372054006909886062790),(1636,135252481073302),(1637,14093884491596093177915),(1638,3137917),(1639,38388006945223344514359351),(1640,9445872513899069669533),(1641,1153060609606721693),(1642,14093884482798926413883),(1643,940942028867007175288410308644),(1644,9335025397028340605081),(1645,12544222866021097381913),(1646,963870383936290869),(1647,140200014921878),(1648,13171484235866900856880),(1649,1153024871250714800),(1650,8523395679382683590806),(1651,15368822853),(1652,111225861386506744800010320),(1653,860284297596444808),(1654,16174620808),(1655,12214804533),(1656,9076761955202617360536),(1657,3449173),(1658,3121493),(1659,131403384955016),(1660,9150611980239077974053),(1661,94905362591999278646181930),(1662,103367511432038939215175702),(1663,1080995318115123374),(1664,1711437685778645052),(1665,111225344855152483302244369),(1666,881451091072486304541118472233),(1667,115457101755155197662519358),(1668,609136322764451669309830652057),(1669,107598382910851810972770345),(1670,1085480771773513862),(1671,110512731136153),(1672,132504641413273),(1673,17181909046),(1674,7969898756287098986644),(1675,69823066965559801787056262),(1676,1153060609606779061),(1677,7600855791170697257094),(1678,12581165904211053658148),(1679,1697925787183579196),(1680,309521886523486867637536489532),(1681,1153025969554137233),(1682,1126003273486491802),(1683,3383639),(1684,15938455309578213556260),(1685,16712122609),(1686,9076766458802244731033),(1687,812122821504678280811744927752),(1688,7708197100478522779962659396091940),(1689,1693419987928932440),(1690,2080894),(1691,16980598910),(1692,102761941677051505598177305),(1693,9076766462650871070873),(1694,12581147888163075162148),(1695,102762421346446116274118676),(1696,102762421305910970848714772),(1697,7221379649562506678158901750562836),(1698,2190757759251544668352068463411268),(1699,102762421346442267177754644),(1700,102762421346442267177951261),(1701,136905708200089),(1702,107598567396306945705582628),(1703,136905708085401),(1704,74356907868128918665355417),(1705,16980582646),(1706,107598382910852910686052425),(1707,107900466539568310081847304),(1708,139104933036273),(1709,12544457057050414456914),(1710,1153060606855192764),(1711,16980599033),(1712,299617156803705809000379121700),(1713,9076838520244908998825),(1714,1153058410314932377),(1715,122610177753243),(1716,126456656478375),(1717,959370086871089305),(1718,1139527815861256345),(1719,108203214782563847118823494),(1720,886403455692537632955302600777),(1721,125908645748885),(1722,106389051208817216625811481),(1723,14056905430107817787460),(1724,927838841628508294),(1725,108203214751036999385817126),(1726,309519165960714326864380264496),(1727,309521886228293921512698118192),(1728,15532644956004581916740),(1729,16846364913),(1730,12433402761948549922820),(1731,14056833363716612964372),(1732,2535603290470436162648534027829268),(1733,1107986123713830951),(1734,12544339963460102823956),(1735,102763306790159455309414420),(1736,7969898772232433639577),(1737,9187383881097264046233),(1738,128654404575399),(1739,2576175537318417996189787459264548),(1740,309517654655852345188011106340),(1741,1130507972357013670),(1742,100617126535337),(1743,96768366002185),(1744,12147990676),(1745,972894630655205524),(1746,116011094679700),(1747,1711436584052023349),(1748,1135007171857055797),(1749,309521885637908029815931764756),(1750,2271892346101135253292025345753104),(1751,13134568225872584024105),(1752,990910129817329812),(1753,9335025395928627650708),(1754,14020097521897922068509),(1755,14020088499303021502493),(1756,16711999704),(1757,17614319690372887953074616393892249606),(1759,17181909175),(1760,1144031965311123575),(1761,9445872513900143673549),(1762,3088753),(1763,905320293467472025),(1765,13872496543863264813144),(1766,13872496541113680330839),(1767,1703910595355922394415119149875204),(1768,8377244302627620397415859707633746),(1769,14093884498194169839678),(1770,103367511445551387431854150),(1771,11363757331797655191572),(1772,905320293467472017),(1773,1085478022457639057),(1774,842272648067260564),(1775,17249017982),(1776,15839567941),(1777,1040449724912951465),(1778,995414278663643334),(1779,1153058407226867766),(1780,10200981545),(1781,103367511405016791560798230),(1782,77378853360671982387200134),(1783,111225344855152483302449200),(1784,100615582834774),(1785,777463219122592087540249108499),(1786,1139539913710731452),(1787,103370499912665271219429398),(1788,77380144857959665224777889),(1789,886400735277397600362400505879),(1790,14093884494344469569567),(1791,111225861386506195044180016),(1792,12544222869320035377172),(1793,13134590746069945851940),(1794,812120101421584147895967424520),(1795,103365905481791),(1796,1711493761006018620),(1797,16712081591),(1798,77380144713824684798640262),(1799,77380587435679704377720966),(1800,119687825596956837415600194),(1801,115759001155155279460712518),(1802,65305546110558776927524043133746167844),(1803,285857938265479719560913029391482421943627179597365254),(1804,14093884494345543311407),(1805,170161456236168507727740851050985552158726),(1806,1860053724232704050),(1807,1720444884832141391),(1808,124826276897697671475273754),(1809,1157564204535758900),(1810,1531272257522393108),(1811,14094172729670101770343),(1812,16980041909),(1813,12544182333624451440660),(1814,1585320401054588960),(1815,1657386792259280944),(1816,103366375415956),(1817,17249050750),(1818,106389051217826065685323808),(1819,15237830327094399754299),(1820,106389051208817216625811473),(1821,13134568226422339739683),(1822,118479416146543790589607942),(1823,819754096349077556),(1824,103367622112503381472485398),(1825,9335119953372283437108),(1826,139104127590512),(1827,139104126632036),(1828,9445872513900143747292),(1829,14094316844858177667134),(1830,254428528097405331522144441145297219694344225702330372),(1831,886400735609457011388431745094),(1832,1531274456747122755),(1833,1585320401323098191),(1834,14020088513050473832525),(1835,777463219196383572383053897751),(1836,115457101795695841719967806),(1837,7822320273704750841881),(1838,12544200351321898524740),(1839,17248952416),(1840,115457101795695841518247991),(1841,402943173672859391269022351191967659212808),(1842,1032473428561955796012945801221),(1843,10201538601),(1844,596739390880813279877905686581),(1845,2048768509300306193827614299308036),(1846,1121523314097316009),(1847,13134568228071808999492),(1848,126035018231859363464044579),(1849,14462751817976563679278),(1850,13134563722822712401961),(1851,12544182333623511449619),(1852,309521886228302930912586891324),(1853,37782178872757490272149529),(1854,1022576860345939324725442863133),(1855,102763306790157805840179220),(1856,12148170810),(1857,12617949242),(1858,2535581006341135288114679483015193),(1859,106390084321065884673318929),(1860,12544200349122673451028),(1861,108205022599515166275854406),(1862,309521886043776930733535469588),(1863,16711868617),(1864,1157562008465178720),(1865,309521886228275893918706802729),(1866,7221379650771543236788617971671108),(1867,14093884496544365551703),(1868,14056991003448674074683),(1869,107599010100150317097525289),(1870,1153054007906115744),(1871,1607853794636169276),(1872,309521885896220999688657412137),(1873,1121528810514522272),(1874,108207678930658481849253958),(1875,14056927951404959334448),(1876,314474553079809162984064254000),(1877,14130714927699797540944),(1879,9261373532570816012486),(1880,851282596301586460),(1881,9777152703221035737092),(1882,7969961830873688367257),(1883,2150150844642001512495152994762756),(1884,130857387475123),(1885,68916889258320926755881160),(1886,100066363900055),(1887,262470492332633250670297276482),(1888,309519166034501308108228821040),(1889,12581165904211053412388),(1890,1121518367436087494),(1891,17249017968),(1892,1135009372893569078),(1893,15839568006),(1894,7859258841836089974932),(1895,972894629648343174),(1897,140754200305817),(1898,1026920782679572580),(1899,63641780342962859048645261961871302704),(1900,1126035161202991282),(1901,13171389648178554486852),(1902,2190757759251544686370865824809028),(1903,2810197),(1904,292182262422707962826025648148),(1905,2393564522011522253559766091800596),(1906,1153024870042566801),(1907,1153024870042542225),(1908,14056991003448674394150),(1909,106390158035981836896362576),(1910,1153060607526346940),(1911,111225344864159682825420845),(1912,111225344864155832655675433),(1913,633902075796053851399306125517),(1914,13134568224771864559652),(1915,14093884494345342271579),(1916,108203214782563847118676038),(1917,14094150211671360856126),(1918,2576170576490284032236265043787782),(1919,314470925970277396723616292937),(1920,4259615215139179625607818890244983145778774022),(1921,990910679707459780),(1922,103367511432038939215175750),(1923,65289890285396626838331528),(1924,74356907868128918665347224),(1925,125359158362309),(1926,106389641527148872540430368),(1927,633887566730624879716010795142),(1928,12282405037),(1929,972894630655205529),(1930,37783396461468940426248280),(1931,100066832850969),(1932,13208440776058035019846),(1933,119989097704049228950732823),(1934,309521886043776935682948923472),(1935,4783975407857349893058365734189857319774994505),(1936,963870387895713817),(1937,309521886228262383120697229360),(1938,16711868629),(1939,106390084249006641569308697),(1940,111225861386506744732852297),(1941,100067639099417),(1942,21103786620220644551435978661649580038),(1943,136905708183753),(1944,136903493492919),(1945,1711436585461702716),(1946,1711436585126092892),(1947,940942028867007175288410570820),(1948,2535581007550171788191001263603741),(1949,2941269),(1950,17114800344),(1951,16711950552),(1952,140204444393625),(1953,140754200223897),(1954,314474553079800153585719410768),(1955,103365904687137),(1956,15384998937023700680772),(1957,972894628037730454),(1958,12544817345020604096594),(1959,38388006967746293205270566),(1960,14130692406402655993924),(1961,136904701427878),(1962,846782119958074001606855548953),(1963,12148162717),(1964,136904701567177),(1965,1711436585058664493),(1966,113945612425733335698423846),(1967,59489889687644719326842747075712040998),(1968,1153024870512304281),(1969,13577312604388730216457),(1970,927837191555752070),(1971,107598382910851808959569961),(1972,982954919004746136508650536964),(1973,108203214755541699262816303),(1974,65803925439721997258920861099498930182),(1975,972864940955304072),(1976,7969817686545936883848),(1977,13909331477518141374500),(1978,968391031162069145),(1979,106389641527148872808988745),(1980,13134568226422340083780),(1981,7221379650771543236786418746949652),(1982,940937193163728710173769506836),(1983,777463219196379063835288641562),(1984,77378853369681930152550534),(1985,1139543212849496233),(1986,135255433863337),(1987,309521885637935051961773850653),(1988,954846687443263509),(1989,102763306745121806009704468),(1990,309512818362206000576156958740),(1991,14056991010046750736446),(1992,63307059467369319275949677232547176537),(1993,8117526769666905841817),(1994,117658147291287),(1995,2531773935071782318824901025359072595191216594176228704262),(1996,110512731136145),(2002,108203214796077944535818278),(2006,13134590746619634556964),(2007,93696437024585678579875862),(2008,314474553079809160235083857968),(2009,1393962652311525052474366037397012203276894229),(2010,65139919988403118505392991128179048454),(2011,13134644792563942072356),(2012,9445881521099734130863),(2014,11812544647),(2015,954863188640956441),(2016,990910679573217414),(2017,1157562007659970644),(2018,4482726996053589017030599002013728),(2020,1157562008867831910),(2021,141303955292272),(2023,14093884482798926389303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x233c5b7891b06c5 0x117c27d83f7119a 0x3c945328de10aba 0x290c07b866b0062) (w 0x1d946a98a730d06 0x29b21b1c2ef01f2 0xf644c18a531dae 0xf7c65a836314ce)) (q (w 0x3dc335845f09f6 0x354c5398785133a 0x290c17780f90eca 0x1ab46f083f6996b) (w 0x294c4c58cc711a6 0x12f44c183d914da 0x117c1ef86f50f8a 0xd8c5d146ad933a))) (q (q (w 0x29043568a671e4a 0x1e145218cb504ea 0x296c4cd8d5314e6 0xc4177866b14c2) (w 0x3dc27d80f90eca 0x1ab63b28f8486c7 0xaac0f8837305b5 0x2906077808e86e7)) (q (w 0x1ce2f380e700e5 0x187c1d586831d19 0x2d459887850c46 0x29040fa8b031aa6) (w 0x23f2520c7651e4a 0xf62521c0f70ca2 0x7d43208a538046 0x3e43b28a411486)))) (q (q (q (w 0x3dc3288a5d07be 0x331c33d8eca9487 0x25e21ecc3d90c76 0x33246128da711ee) (w 0x2d42ae8beb0992 0x28f41ec8f25145e 0x290c4cb8a371aa6 0x13ec1ef86f50f8a)) (q (w 0x3dc3288a5d06c6 0xf6607c87650efe 0xf6451a86ad1649 0x3dc07c86510cba) (w 0x260c48843d986c6 0x3eda521c8fd11ef 0x39e44a682b518ce 0x1b4c3c2869119d2))) (q (q (w 0xd843ce80f4856b 0x2d846348ce881eb 0x18446744a618d2a 0x28445d988e1057a) (w 0xd4c3e5898d1312 0xc645308a4d14fe 0x3d461287910536 0x2bb43fd8a0f0162)) (q (w 0x26f458782b5162e 0x1d4c369898315d6 0x117c27d876501de 0x290e52180f681eb) (w 0x3e45218a531cd9 0x3e2521c0f707be 0x2bb450a46ad8d5a 0x13ec07d8bef1662))))) (q (q (q (q (w 0x3ee57a89c708be 0x2c0c07d8a411649 0x3dc1ef80f91e4a 0x3ee3568a4314ba) (w 0x3182356c94501f1 0xad448549458042 0x3dc22f83d901f6 0xad21ecc94514ba)) (q (w 0x117c5818b010ca2 0xa40e58e4c928b 0xfdc6a1801b088a 0x2d41d88e251196) (w 0x2ad2520c5ff0cba 0x2936786859b1d8a 0x2c245748aed1419 0x29340c88f2515d3))) (q (q (w 0x24744a58ce91482 0x2df45b78c6711a6 0x3d47d28931126e 0x117c27d87530da6) (w 0xf643564aeb8cba 0x1ab65768a1287b3 0x2bcc73f8cdb1656 0x117c15a8aea95eb)) (q (w 0x18a41ef83db0ca2 0x24cc4c38cca856b 0x3e941a98c2515d7 0x7c4e282d91992) (w 0x2e8e36987530eca 0xad65d182b51215 0x2ad400186830759 0x3b2c1cd88f31166)))) (q (q (q (w 0x2e8e3b28d5309f6 0x2e8c00f889b1f79 0x226e6df8a431e4a 0xf6452e80f9056a) (w 0x3e215ac0f70ca2 0x3dc32883d91136 0x233c52082b89137 0x25344a78b6f18ce)) (q (w 0xec46cf83f68573 0x2cac2af86ac9483 0x2bcc4e28c070bb2 0x9ec34c8b2a8d5b) (w 0x209c509888715da 0x1ab40c68191032a 0x29044e28af315e2 0x33a4385826d048e))) (q (q (w 0x33cc46888e11236 0x1b4c22f84fb11f6 0x3e32356c0190ca2 0x22b440d835f0372) (w 0x230446f83b30b4e 0x1a5c2528c0f04a6 0x157415b83ad0d0e 0x1944369875308be)) (q (w 0x2d47128e010032 0xf9c07f42b789f6 0x20b426a8631019a 0x245c490859b16fa) (w 0x157c2ec84a5181e 0x2cac5768a130322 0x1cbc3998485056e 0x2bc457a83db08fe)))))) (q (q (q (q (q (w 0x1d9416489c515e6 0x18a422f84fb07be 0x194407a86d30ea6 0x213c07f42b7816a) (w 0x213401680df07ee 0x322456885a70b92 0x111434282470f92 0x33a4385872f090a)) (q (w 0x34fc50884a11196 0x17fc77f83b10572 0x2d43568e25056e 0x1d4c22f84fb0592) (w 0x644c186510da6 0xd845e98efa856f 0x293453f891706a6 0xf6c53081911496))) (q (q (w 0x25147e18b0915d2 0xf7c15b89b91602 0x3d4314845f09f6 0x226c07a8f250ca2) (w 0x3dc07c8651056a 0x3ec1ec8a5d06c6 0x287a07ac3631872 0x29c207bca3b05e6)) (q (w 0x29ca07cc2f505de 0x3ee34886950b9e 0xad634a826f0e09 0x3afa15bcb8b0f59) (w 0x3a5a15cc5a30b3e 0x1dc47ca43639776 0xf661798ac8875b 0xf9e1b082ab05b5)))) (q (q (q (w 0x29722e4c3b10941 0x131207ac0f507b2 0xf666938b7d1df2 0x2c1a2e7c651079e) (w 0x13b44fd8b151d6a 0x1ab626b84fb09c2 0x213e1a786af0f85 0x221e2ff864b0c29)) (q (w 0x226e583848d1629 0x3e5a456c4310895 0x260c53347018e02 0x1d7c69a48cb94be) (w 0x19c01c8f069243 0x26e60158b74928b 0x1e02508c9290f69 0x19441f84a4187f6))) (q (q (w 0x1abc3de4a4388be 0x2ba628f8c2c949b 0x3ada578cf6f01d9 0x131436783f108ae) (w 0x24ac69385cf11a6 0x233222bc3cf1246 0x248c30b4af39e92 0x94051811495eb)) (q (w 0x13141f984a1019a 0x24ac69388d31052 0x192c1d886171246 0x136c1e784810bfe) (w 0x18d479d84a0898b 0x12041e784db0762 0x3b6c6aa44a18bfe 0x1ef43df86830a9a))))) (q (q (q (q (w 0x31725bac3b10e76 0xd041884ba38fee 0x237c1e88e4e8623 0x120c242881b1192) (w 0xf6e01183da9777 0x11ea1eec02307b9 0x1ffc569447b8046 0x2fae05f8c9695a7)) (q (w 0x3da5f7c0c51569 0x201c74840f781f2 0x1ae635c8a4681f3 0x39024dac01b1369) (w 0x1e3c7104c0f89ba 0x33063b88d50996b 0x3eba6a1c7f31f71 0x192c6aa4d518eae))) (q (q (w 0x28615080a09aab 0x39f2067c2a3019d 0x136c7aa4d9f8f2a 0x35c63238d709b7b) (w 0x34226dbc3211b6d 0xf0c63d4d098a22 0x31563288c5498f7 0x34126e4c39d1b9d)) (q (w 0x13646d54d058ca6 0x1c4627487109b57 0xf6215cc4470571 0x31bc62943d98eb2) (w 0x2b462238ad098a7 0x3cb2556c4431559 0xd0c7874c6f8892 0x240e32589029b9f)))) (q (q (q (w 0x31f2167c4d9059d 0x19745dc4c7d888e 0x2a4e2748a929773 0x13126ddc39d1b75) (w 0x19ac63244c58eb2 0x3c626c80f098cb 0x16726f0ce2d1ed9 0x111c2d5459d890e)) (q (w 0x1b5671786d48b57 0x1c02463c76d118d 0x387c70b44438886 0x115e32884568e03) (w 0x122a4a8c39d12a1 0x10643654447888e 0x1b4c234448b8d86 0xf4c212882711ce))) (q (q (w 0x17440408821118a 0x5b422480170ba6 0x217c5e6825719fa 0x33cc24e897d123a) (w 0x1d542d184c112f2 0x3a5c26c8d270902 0x1e143d8897317a6 0x1dbc7c246c38aba)) (q (w 0x28605380a08d97 0xae242fc7711a11 0x197474242b9873e 0x2ee62768bb89a13) (w 0x3bca632c1cf18c9 0x1d4c7c84e178d66 0x16ae1cf85aa9c3f 0x28aa380c7570e01))))))) (q (q (q (q (q (q (w 0x1d6422b4e21854e 0x111e70e844688af 0x1de2712c0390221 0x14944014e2d9242) (w 0x201c28b8c109007 0x377605f8ddc9c5f 0x30f420f841d0f51 0x55c42580de8f53)) (q (w 0xcdc1548ba481bf 0x1e9633e87a49097 0x1e2c6eb8b8d0f69 0x393614783989c83) (w 0x393e5b78b8b1ef9 0x1a7c736c3b114d1 0xb1615482c49cfb 0x1f22031c063128d))) (q (q (w 0x220a742c7cd04ae 0x1292748c69f039e 0x13cc7bd4ead8aba 0x3ade3308eb58762) (w 0x3afe2ae84ef12ad 0x3292762c48d1d75 0x10d438d4ecb96b6 0x3146d04ed18e42)) (q (w 0x31961d88c649daf 0x338248ac9150469 0x1bdc2e84ef38da6 0x3be63c7859f0f92) (w 0xfd277dc0a7157d 0x10fc3df402f805e 0x149c52943f58f7a 0x1a4430d4eff8a26)))) (q (q (q (w 0x28e43238a369e0f 0x197c5974f0f946a 0x194c5934f2d8c9a 0x2c967878f2d164a) (w 0x3c3e5378bb514d9 0x2cdc796c7851799 0xb8c4f04f3b9672 0x2cd43488b3a9e93)) (q (w 0x1d946964f559652 0x3db63b283e69a5b 0x1f2a7c6c75514cd 0x198c5834f91930a) (w 0x2a3a7caca2f1602 0x335a7cbcb6305c6 0x224c5af8b7112f2 0x74c1dc8f069f37))) (q (q (w 0x2fc1634f9d8cbe 0x3bce7798fac9f3f 0x309c4a7845f0e05 0x294a7d0cd4d0cba) (w 0x294a7d1c5210a16 0x3e027d2cf251e5e 0x3b9e1988ee706ca 0x1a545b0864719c1)) (q (w 0x3e062b2899299c3 0x20fa7d3c15f1325 0x32646aa4fa98c52 0x35527d5c55d1933) (w 0x328e2ff83cf1946 0x168c5e68f470ba5 0x2ec62838bb09e8f 0x34ea7d7c3390581))))) (q (q (q (q (w 0x37744c94d3b8ee2 0x3044c94ddd8552 0x3eee06684c69f73 0x368241ec6031079) (w 0x3f1e4c98fc3817e 0x1a4424e8cf50f59 0x36844c94cf58762 0x3f362a6841a9b43)) (q (w 0x4fa7e8c72f11dd 0x4cc097413d827a 0x3f4e0d3838e827f 0xeb616d83ad05b1) (w 0x3f5623281930bad 0x1eda7ebc6990f5d 0x1eda2b6c6970ada 0x144c26646978d2e))) (q (q (w 0x3f6e1e784c09fb3 0x82a7eec07b07ed 0x21b40ee4fdf8086 0x201c3bd486d8002) (w 0x19442ae8f449fc3 0x196c75f4f4588be 0xa140a44fe38d22 0x3f9e06282c69fcb)) (q (w 0x211a71cc4651c71 0x1dbc3224fe98da2 0x290e1e78a429fd7 0x3fb63fd83330f79) (w 0x1c0a7f7cc6716c1 0x2f52634cd5518d2 0xec469c4bd58ec2 0x3fce2c589929fe3)))) (q (q (q (w 0x2cec590850b162d 0x3fd61d28f029643 0x3fde34a865f1a15 0x3fda7fcc65f0c29) (w 0x1fec6084ff78e4e 0x3ff61778c389ff7 0x3ffe3ab8be11455 0x24604880970421)) (q (w 0x23a800cfa50c81 0x401657e90038a1e 0x236a803c7491aa5 0xd841e181f71eca) (w 0x288c50e82ab1eda 0xc9c18d83251402 0x2d42ae8215062a 0x28cc51e8505145e))) (q (q (w 0x1ca439287491462 0x3ffc26b82ef0eaa 0x40120fbc909200e 0x7d43aa87492002) (w 0x236e0778fff03ee 0x3ffc07780710a55 0x3ffc07790030926 0x7de46d81f703ea)) (q (w 0x142c7d18bbd1461 0xbbc3aa874903ee 0xf0c61e41f79ffe 0xaac1e1817a91b7) (w 0xc9c18d8a15184a 0x1c943a4855d042a 0x5ee48487530e52 0x2d40bd90071661)))))) (q (q (q (q (q (w 0x14142858b03163a 0x1d4c0fb8a371622 0x3ffc26b82ef0eaa 0x7de5b8861282f7) (w 0x5ee3ab817b1455 0x2b2250accb10965 0x30920bdc74b02f6 0xeac25d4a1d87ce)) (q (w 0x1fa63f48d349467 0x30f20bdc17b1a69 0x1bac47e4b1d8846 0x2cc63d18d348dd7) (w 0x5640af85490261 0x1c942ae8cf4977b 0x24241b24cb18e52 0x34364848d0c86cb))) (q (q (w 0x31ea248c9090921 0x242446a4c7b9212 0x2596484896491ab 0x20323bac9090ee9) (w 0x24242f3480d9212 0x259e48489668bcf 0x383a6bcc9091af1 0x24247064e0f9212)) (q (w 0xa0648482809c1b 0x37b268bc9091a2d 0x24247b24ded9212 0x373e4848dce9ecb) (w 0x2bb2039c90900e5 0x24241704aed9212 0x346e4848d1a85c3 0x1fc2188c9090621)))) (q (q (q (w 0x242477347f19212 0x189e25586269213 0x3b9e332864d15b9 0x3b9c514864b146d) (w 0x3e8e27a8ff09dcf 0x2c627f8c2ef145d 0xd4c16c4fff8eb2 0x334802c1e12007)) (q (w 0x201c3f78b22a00f 0x40060fa9000a013 0x23f2599cfff1665 0x3a3c4d34fffa002) (w 0x5ee3f7817aa003 0x402e57f85851419 0xb626e7cdcf1bd9 0x1dea806c01f0042))) (q (q (w 0x32320bdc74902f6 0x32c457245978b2e 0x2cb45858b391646 0x8c2684c8d967e) (w 0x5ec564500f803e 0x40463f58cd282f7 0xf14809c4230749 0x405623485d0878b)) (q (w 0x2b6a80bc3c50c45 0x3e1280cc6670cb6 0x198456f501b8e92 0x186280cd019164e) (w 0xfe425c4b7396e6 0x1d3447e43f9896a 0x2c2418d8a9ca03b 0x7d46f1808ea03f))))) (q (q (q (q (w 0x1fac3cb8596811f 0x2d265a48b3c8b2f 0x396a810c0a30975 0xbcc0bd4e5b89ee) (w 0x3bfe77f8c8082f7 0x27de4ff875313ed 0x2ccc3a987551621 0x2cce3a4877e9623)) (q (w 0x27de4fb8d4b1621 0x352e4ff875513e1 0x27fe4ff875713c1 0x37043ab87551509) (w 0xf4c45a88b69b83 0x3d366798f4ca047 0x1eba812c5271b71 0x339c24e4ea79d4e))) (q (q (w 0x6960d2811899cf 0x692813c03b123d 0x138456a41a58076 0x13b456b502995fa) (w 0x32c2814d02909b2 0xe9c7ba4cb189da 0xf0c3ba88d4a057 0x235674789e88eeb)) (q (w 0x251a5b4cb691575 0x1ef2000c6e10002 0x15e41e2502d8676 0x23ec67387ac878b) (w 0x339e394872512f6 0x4640718039123d 0x141c66c502f8226 0x36e477f8d4a99b3)))) (q (q (q (w 0x34bc1028c369dff 0x1574673845f11a2 0x27cc4fc866b0e92 0x27bc1e6808f13b6) (w 0x27fc4fe89e91902 0x3bfc2898e8f1e4a 0x20144038db909ae 0x23e0bd87ef0ff6)) (q (w 0x81659f8755162d 0x27fe59187551619 0x27a2586c0e51991 0x27cc4f78f591962) (w 0x32c456b49f393ea 0x1d5457e8b47161e 0x27fc293851f191a 0x81626b8d4b040a))) (q (q (w 0x14144fc89f313f9 0x23c59982050a26 0x1fbc3fd8805100e 0x1d243f789f702f6) (w 0x1d243bd408f82f6 0x2cfc3ab8a9082f7 0x23e047817a840b 0x5ee0d7819f123d)) (q (w 0x842047c08f1591 0x1c8a4f9c1f505c2 0x13411d49f78526 0xd1c06549ff8d36) (w 0x30e4178808e9647 0xfcc3e880329667 0x28ac80d8b32986f 0x23c80e808f0ea2)))))))) (q (q (q (q (q (q (q (w 0x23c7c68a74811f 0x32363fb8dbe9667 0x32c6585875515f9 0x2b2242dce5710b5) (w 0x1e147c34ce78a26 0x30f63ce8c3c9a5f 0x262c5b788e31e3d 0x28ba6a5c481130a)) (q (w 0x1ef272bca310d86 0x32bc69f4eff8f3a 0x32be1d88c6716de 0x2d4430086031971) (w 0x2dbc0e88617195e 0x1ae25a8c3b118ce 0x30455a46b98dea 0x3c7e21e83c89973))) (q (q (w 0x5c00d8deb1375 0x11162228ba69f1b 0x11825d3c5a31e09 0x25843bb41938326) (w 0x157c05d8ad888c3 0x1e142d18b1695b3 0x2802782c7cb0f9e 0x303a80dca231b6e)) (q (w 0x198c3bb501d8b46 0x40ce19486c2a063 0x409a81ac26103f5 0x6c2635027803a) (w 0xf3c5055037802e 0x2adc2d184c0a073 0x244281dc39f0742 0x147c57e503d8b46)))) (q (q (q (w 0x1e74816503f962a 0x410628f8ab4a05b 0x3e42101c3b10405 0x3e4630286d910ce) (w 0x410e16080c31569 0x17fc1d88edb0c2d 0xcde19b82c69db7 0x11fc3978e4b09a9)) (q (w 0x24d61d489349c97 0x1ccc3e690050c69 0x349c5be84c10e5e 0x4116324881ea00b) (w 0x2daa802cbd32009 0x232c5375047813e 0x3b8e05d8ee29197 0x2cfa824c81f0f61))) (q (q (w 0xe9c660504b9ab2 0x38d2827c745209b 0x114c2ec4e358b3e 0x414e7f98a0ca0a3) (w 0x3b663ce87711db1 0x454089808d18f5 0x283282ac77101ca 0x193474d4a0d9972)) (q (w 0x5b426150578bfe 0x416e23f84c0a0b3 0x3eee6938fbb2009 0x2582802c98316f5) (w 0xfc6454fbb9f76 0x39482782dca0bb 0x3eee7dd8776a0bf 0x36ca5e3cbc70eed))))) (q (q (q (q (w 0x7408a4db38182 0x19541e78fbaa0c3 0x3f467e884c29f77 0x2f4c319872d11dd) (w 0x1364583506396fa 0xec4649506589c6 0x41a61dc8616a0cf 0x7de47d872d03ed)) (q (w 0x3092835c42d0c35 0x2fc19b506d8f3a 0x3ebe1548fae866f 0x2f8a837c7611ab1) (w 0xaa461e4be38552 0x41c60f28d7a987b 0x2ad25e2c73f1789 0x74c834507389de))) (q (q (w 0x41a60f2864283a7 0x2afa5a8c4ed16a1 0x121406e4abf815a 0x2bcc1f840dd8902) (w 0x418a579c65d0762 0x391430f50638da6 0x252422d8b9c9c8b 0x116e55686dd0b32)) (q (w 0x38724a4c43b0d89 0x3dda83acacb0f0a 0x3d7a83bc5a309c2 0x3d7e2708659079e) (w 0x262c4c488e311ba 0x1eb44948f66a0f3 0x33827b3c6910cbe 0x2b473b507b8da6)))) (q (q (q (w 0x1ce641487389cef 0x2426b7c6491add 0x11f623e8069107e 0xb1c41fc0bf1325) (w 0x41fe558849ea0fb 0x309c6798ef50939 0x4206133830a9deb 0x11f277acef512f1)) (q (w 0xfc6c9840b077e 0x2a144c18a7c88fb 0x2a2e5458d93951a 0x37ea7eecfdd0bad) (w 0x17fc4338c3f1262 0x20da61fc3cf0c96 0x20de3698b7d17a6 0x27ba1a4c0bf0691))) (q (q (w 0x41aa5dbc4fd176e 0x34e44f244298852 0x34e61d0839d1566 0x37ee3c7859f0f99) (w 0x1634835c6bf0f81 0x420e39882bc8b1b 0x2072842c3b70949 0x94c3195087890a)) (q (w 0x2b444789014a113 0x2fac16348f1973a 0x2e4e5c98a46a02b 0xe8c1ce86191579) (w 0x42361538caca117 0x23f2836d06d0f7d 0x2f8c61241f583ea 0x3bd677a87aca11f)))))) (q (q (q (q (q (w 0xcd452350918762 0x37a849cc25066b 0x2ac425240df802e 0x28f284acb6f062a) (w 0x121409450978be2 0xd410341298a7e 0x358e3b78d628a7f 0x426624084dd093d)) (q (w 0x426e2ff864d1a15 0x329434f8929112d 0x73c34a8ef2912f 0x3ec63698fb0a13b) (w 0xf3c3e38f5d0eed 0x12827aecfbb0caa 0x15543d844a18c96 0x428618a8ab0a13f))) (q (q (w 0x428e48f826b0e41 0x429624084db1fb5 0xe7e1cf83a30c61 0x322a853c4f30eed) (w 0x322e01f89250042 0x42a65da821d1a65 0xec43488e9f1e0d 0x244e48988fc9d3f)) (q (w 0x17fc5bb8d8b1039 0xe408c4b7796fa 0xfc23d88f89b17 0x3de425150ab8efe) (w 0x3a7e32e8e9e9ef3 0x36741408f99123d 0x4469442818502 0x4602581d90052)))) (q (q (q (w 0x1c8439186a70de5 0x292634c8a488053 0x184a694c6532139 0x7b26cec39d0746) (w 0xba454441bf837e 0x385e20c8e169f33 0x350284ecb6d1215 0x31645bb4d4189b6)) (q (w 0x23f25bbc3cf1a4e 0x17fc7a84c598ede 0x358c47e4f51976a 0x277c84689dca15b) (w 0x42be39984a293bb 0x3b4a858cbeb1f5d 0x11ec7d24ed3900e 0x3e963ce8fec88f7))) (q (q (w 0x3e5a7f6c33d058d 0x15fc55d4f9783fe 0x2ede2e28bb68aff 0x3892859c0bf14b9) (w 0x13e43564e25835e 0x39364028e4c8d5b 0x35ea7c2c73f1f09 0x6c2224d7b8eb2)) (q (w 0x42963ac90a4888b 0x39022c6c34f0b19 0x1d642504e418636 0xc3e288830e8943) (w 0x2e9a838c75d20e1 0x19348344ba78eaa 0x1f5e3b887d6a0d3 0x19e2530c64714c1))))) (q (q (q (q (w 0x1d642e746798f26 0x1e4e3258ca28b9f 0x39aa651c4d91dc5 0x1d6483c4e6b8746) (w 0x20de3a988369dc7 0x42aa831c75320c5 0x6c2d550798a4e 0x31a63288c688b57)) (q (w 0x3e4282fc77120bd 0xc9c6974f918ea6 0x392e3948e4a9a5f 0x3bca7afc7591ebd) (w 0x147482e4ef38c8e 0x352e2708d4aa0bb 0x4222dc44908b5 0x19945a84011876a))) (q (q (w 0x30fe3ac8c3e96a3 0x23c25ddc7291775 0x1e5c80848f19ca6 0x2c363b88b0c8f2f) (w 0x1dd2188c7ff0621 0x13645d347758ed6 0x2b6626c8ad8974f 0x19e2729c75b20d1)) (q (w 0x1d643c946798d12 0x328e0478ca28f27 0x3b6a4f9c76f13e5 0x13b46574edb8c96) (w 0x3e463c68f90995f 0x42694c2751a51 0x192c5ba4011815e 0x2dd62408bba815f)))) (q (q (q (w 0x2eee1db86931ef1 0x23f27bcc1b910d9 0x1dbc5e050118c8a 0x2af432d86169783) (w 0x38da834c39d0746 0x37a54aca950f22 0x18d204fc169013e 0x12d206fc01b0032)) (q (w 0x3142c5834d1b4a 0xb0c3a2844c82d3 0x369601f844c869b 0x3a12855c2e31455) (w 0xa6c61250b597a6 0x365e34f8d96a16f 0x264a85ccbef058d 0x1f1c31950bb818a))) (q (q (w 0x42fe2f88a30a17b 0x30e2860c1e10d69 0x2fb2861ca2b05d2 0x194c51450c58ec6) (w 0x19ac56e50c78ca2 0x18c251bd0c7146e 0x35cc1614add8c0a 0x431e0eb8d969ae7)) (q (w 0x43262aa84830429 0x432e351868f11bd 0x106c7ad842d0add 0x36fc541456f9a02) (w 0x392431387809eb7 0xba450246278d62 0x3d463238f509c93 0x102866c78510a5))))))) (q (q (q (q (q (q (w 0x210a020c40908e6 0x33c4037826701d6 0x3f02204c765054e 0xefc80950cf8752) (w 0xa9c67850138966 0x15fc3df50d18eca 0x2f0e2728bc2a1a7 0x34ea30cc7350c31)) (q (w 0x278c54f90d5854e 0x39762aa8e5ca1af 0x29b653683d714cd 0x3e7e7cf8be3140d) (w 0x436633084e70eed 0xa8e151821919f5 0x427a86dce6b0c2d 0x159c34b509f8f12))) (q (q (w 0x1a8e35187b68d2f 0x216286ec6811b29 0x159c351485991ca 0x23966d589108d47) (w 0x429286fc2a72159 0x502870cd411dbe 0x78c06750e38abe 0x99437740cf838a)) (q (w 0x193c31941c58d02 0x9962c185f883c7 0x7ea2c1c16f0b5d 0x71c0dd41fb8812) (w 0x16be32989b08813 0x174a203c03d080d 0xa6c53b45f989e2 0x156c84246818532)))) (q (q (q (w 0x42160eb8d4c9363 0x1c0a7c5c0b31f15 0x24843bd50e588a6 0x1eb43968ff8a1cf) (w 0x43ae79a8614a1d3 0x1f52738ce710779 0x76c7b450ed8766 0x1a7c0eb88869ed3)) (q (w 0x43c63488a80a1df 0xf1625b83c50969 0xe9c00e806518a5 0x43d628b8abaa1e7) (w 0x18e22480630dbd 0xb6a224c4f71b95 0x188469946df854e 0x1edc3c58a448c43))) (q (q (w 0xa9c46d4a458f62 0x31d600e8c7491b7 0x4526e5c01f20c1 0x1a7c66b411595e2) (w 0x335e2b2904895e3 0x3bf2830c6651d35 0x43de3e487cf0492 0xf341a9859b1801)) (q (w 0x3c645da88ef03c2 0x30065be8bd30d6a 0x1b22641cc831a81 0x1efa87cc4170842) (w 0x108436250fb8f3a 0x1cd47fc50fd882e 0x35c287fc2bd184e 0x3e6c841510196fe))))) (q (q (q (q (w 0x9443e550838446 0x33c2881c35705fe 0x7ee153876503f6 0x2b72882c65b1e0d) (w 0x1a7c8484add8d9e 0x212e42589d8a123 0x385a77fc3331dfd 0x5ac3e651078c52)) (q (w 0x57a0b5c3590602 0x131a0afc33f018a 0x2e2c43051098b46 0x22ec475486196de) (w 0x1e1c34587aca217 0x1a6419487b6a21b 0x9e41388c02a21f 0x35de6bb87aca223))) (q (q (w 0xaf2697c1911a5d 0x34f46a04c87990e 0x444e48d8bc29a7b 0x2f46034847317a1) (w 0x2072235c46b04bd 0x20a425251158f16 0x15ac3d6897d0166 0x39863c88e60a22f)) (q (w 0x144c69687451981 0x349c5e98fd09a5b 0x254c1e44fd18eaa 0x186a88cc7410972) (w 0x10ae350823b0856 0x291a867c423219d 0x1d3c533434b8696 0x40475e511b811e)))) (q (q (q (w 0x5ec1358df88203 0x1f4a75ec3910732 0x32ac23c4e139c26 0x3b446fc8721072e) (w 0x1ccc5cb86389957 0x262447188dd0982 0x32ac36687d31316 0x3af41998a9d0f22)) (q (w 0x2bfc57e85a3079e 0x2c2c3b184d71f7a 0x30bc14788030eb6 0x2c0c16487ed1a56) (w 0x2ba47ad8b0515aa 0x18e63fd8c3117ea 0x32743258e091601 0x2c2c56a8bf51606))) (q (q (w 0x2c2c78289851716 0x1f4e18a8afd1612 0x1d7c6a1817b1729 0x2ba61478fbd1b06) (w 0x1b345748cb10fa5 0x3ef475e8aff158a 0x1f4e618828f1006 0x221e6bd8b7f110d)) (q (w 0x3b443908b8108f1 0x30c414788030fa6 0x1e023e9cb1b160a 0xc9c53748038a3e) (w 0x2f8423e4ae99b6a 0x2ba223ecbd50a3e 0x3d2c39f8a17170a 0xf3c88480cd0efe)))))) (q (q (q (q (q (w 0x238c23e8adf09c2 0xf744c2898b1716 0x1d4c5ea84bd1e5a 0x2d1a23ec51f1482) (w 0x201c07c847d1e4a 0x200c7e488051f96 0x11f631c87d317aa 0x2a8c7a58db7142d)) (q (w 0x2a2c8848f6d019a 0x7840f28b8b11c6 0xf3c77189851316 0x2d1c2d18f2d09c2) (w 0x28e459787531e4a 0x2b7c7a08b390a3e 0x2cdc28f8db901f2 0x3d7a07cc51f0f02))) (q (q (w 0x227444f88dd11c6 0x30b407c46398b46 0x3b4c58f40f98a3e 0x22767f68a508fa7) (w 0x415c3db8cb7164d 0x15944c28c671716 0xcfc59b8a171e5a 0x3d0459c83150682)) (q (w 0x30c44e87d3165e 0x2c4c07c8a391742 0xb8c7988a8c8fa7 0x1f4c5378a3901f2) (w 0x26145c58db48fa7 0x1f4a44ecf2d064e 0x3cba3e9c0f91d1e 0x2c1407c87d30ec2)))) (q (q (q (w 0x1f4e34f8a1081f3 0x2014401489fa0c2 0x290660e8f2c9423 0x2a0a528c1af0731) (w 0x2a2e7058a2f05c6 0xd0452590571611 0x2a8e40283991d46 0x234c103802f1371)) (q (w 0x24dc06b86db10f2 0x354470988391272 0x18e42d183cf20e2 0x14942898aff15fa) (w 0x26dc5598ae709ae 0x17fc3a981cf0cca 0x2a74022879103ca 0xe4c541836502fe))) (q (q (w 0x20146188ad51c1a 0x9b451787ed1616 0x584035828b1496 0xa4c1418c29033e) (w 0x2c243c28ea0926f 0x17fc49b83150682 0x20146188ad50cca 0x2a2c53287ed1616)) (q (w 0x24de1458a4b145e 0x2a8c584810d12e9 0x24c47718c671e5a 0x2bf40f290710b46) (w 0x2bfc2898a830e7e 0x3b4c3c08e0b0ef6 0x1fb45858c3115aa 0x24dc4028bf51606))))) (q (q (q (q (w 0x2a2c5328bf51606 0x2c22086c805145e 0x187c77186b11e5a 0x2bfc57e81e50b46) (w 0x3b4c49087631506 0x2fd46958dbf1606 0x30c456a810d1602 0x3e44028a11145e)) (q (w 0x47c4f640f988fa 0x1e441808cfb023a 0xe440d78364821b 0x1f4c82b447d8732) (w 0x1f4e2b2910e8d63 0x207249bcf851ac5 0x24e6047829b0f22 0x3fa22a5c54b1acd))) (q (q (w 0x18524dcc7910436 0xefc7c949ed9e2a 0x341de43bf8b12 0x292e5ad87b6877b) (w 0x2a2e6338b8b1a61 0x2a8e348865d0c25 0x2e2c63381cf15e1 0x106c85a89729567)) (q (w 0x30464f4ae78f0a 0xc045d687ae95d3 0x2c0e6138aa295ff 0x1fc258dccf32225) (w 0x2c7e1cc839306d6 0x174a597c55f1ae9 0x1d42334b478316 0x2e56141839096ff)))) (q (q (q (w 0x2eb60d688090731 0x2aba0c7c18f0289 0x1d8c6954c1d9906 0x28608f80a09907) (w 0x3f5a64fc54b02b9 0x1e446024cab863e 0x32c634c89be980b 0x32de3c485510f59)) (q (w 0x34c624685070969 0x350e19883611fa5 0x428a671c33319c5 0x10060bb808d0802) (w 0xe642008d690421 0xd92200c28f0722 0x358e1c983990526 0x6ac7b283651729))) (q (q (w 0x41b25cac3311ac6 0xcee17d833b0ff6 0x1e7419987fb0f7d 0x35a63c490c89acf) (w 0xe641c9828906c9 0x17be28885ee9bf3 0x380a5a3c55f168d 0xd1435e4e099ed2)) (q (w 0x5ec0838c768d7b 0x31bc87b870a820f 0x158c2eb81930316 0x117c2a990770b46) (w 0x20847048c028327 0x15743488f7c9c13 0x27b415d87b69c27 0x2dbc2ae86911c26))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc4b18b8b18ce 0x157465042bb811e 0x40d40d387a693db 0xd841558967065e) (w 0x12d23d3cf6d1992 0xd145264bd797ae 0x25f449590e8949b 0xd84155830a9943)) (q (w 0x259c42b817a9c27 0x28da42bc3450f3a 0x1fec3be4a379a9e 0x17bc63b817a9a9f) (w 0x1bca751c03f01ca 0x1e2c6554ebd84d6 0xe4c14683649da7 0x429a771c33308fa))) (q (q (w 0x2ad44d78f058cce 0x3faa798c5070a22 0x23bc3e489c70d9a 0x26827adc0230042) (w 0x1b40a98361201a 0x54e4d0806b00ca 0x3d7e4d08e210785 0x3db664b82f3139d)) (q (w 0x7c5f68f750a0a 0x3d7c4ce89a10046 0x272c07a8aba9efb 0xdb46958aef13ae) (w 0x7c17982d9139e 0x3d7c4ce89a10042 0x374c66689ec95df 0x14344eb859b1576)))) (q (q (q (w 0x413c1a9836d09aa 0x264416f82d90e8a 0x8c010801f15de 0x267418d808f1342) (w 0x3df455a81531ebe 0xf0c4d04aef93a6 0x45c0d989c08787 0x7400f84d709c6)) (q (w 0x2aec44e8992999b 0x264a7bec1b3034e 0x32e6361889d1972 0x375c3d7822b029d) (w 0xbfc88181c10cee 0x2f4c49c8bb31716 0x25844b6896310fe 0x23c3c589a91366))) (q (q (w 0x2a6a0a7c31b0536 0x159c0a790a70caa 0x2ad42408d69042a 0x270460f8519135e) (w 0x44408b80a31972 0x7c2678ccd1efa 0x1e2c0118021003a 0x70618d808f137a)) (q (w 0x36ac0648c911381 0x28c00e801f0926 0x8ac62289968193 0xbfc3d782ef01ea) (w 0x2ecc4548b8b1bae 0x32e44c68985192e 0x30a47178abb179a 0x19400e80a30192))))) (q (q (q (q (w 0xa6c3c5806d00d6 0xd4c0a9899d0636 0x8416c836d13ae 0x2fd2064c9a1003e) (w 0xf3c78689c71d8e 0x146c33889af031a 0x130c26384b50912 0x14e4216885b0a9a)) (q (w 0xc043d787b109ca 0x2e2c471891d192e 0x26144c58cc31152 0x2f342d18993131a) (w 0x26cc7178abb113a 0x23c3c5801d1352 0xd4c0a9831b0536 0x8416c836d13ae))) (q (q (w 0x27020c6c9a1003e 0x63455a86c31fc2 0x275c0e089cf0192 0x1d1416c835306da) (w 0x2684010801f0786 0x267418d8aef137a 0x3260a989d31ebe 0x272a0c6c1a71325)) (q (w 0x1efc5e587ff1e62 0x17043e68543130e 0x8c00f84d50b36 0x411a0e0c7c500d6) (w 0x6f4607800f0cee 0xc047008c571c56 0x219c47182bd19f6 0x262c5d988a916de)))) (q (q (q (w 0x168c5e6898d130a 0x2aec0e089bd0902 0x23c4d489b30026 0x3342007c7910536) (w 0x45c051800f1002 0x7c1a381a70222 0x3c6e541bd803a 0x32c05d81b30706)) (q (w 0x26740de8993145a 0x264a007c353156a 0x157c3df80cb868e 0x168c5e68d4b0a9a) (w 0x149c55d89bd135e 0x1fec6088c911a5a 0x8c00e800f139e 0x1d0c3c8808f0192))) (q (q (w 0xb641a982df0e8a 0x3d7c4ce8153156a 0x3e4d0801f0042 0xbcc4e787fb1b7d) (w 0x2674064800f192e 0x273a007c9a11ebe 0x403c4de84dd1ff6 0xb7c3a2800f09ae)) (q (w 0x2684010801f156a 0x354c064400f8192 0x1efc2d18fc4837b 0x61c0d983831576) (w 0xe0410841c186a6 0x44408b84ad0f7e 0x333417889970382 0xbcc4c88f75137a)))))) (q (q (q (q (q (w 0x26740478023003a 0x8416c82df0e86 0x19144e341c1803e 0x1f04115d0a90e1e) (w 0x44408b84ad09ae 0x8c010801d003e 0xe244e584cf06a6 0x1d0c0e087ff070a)) (q (w 0x8400f82df05b2 0x3c0de89cf133a 0x1e447af80c91342 0x3d2c4af400f82a6) (w 0x8c00f84d717da 0x334c1158bbe837b 0xb7c16c874306a6 0x6f40118021003e))) (q (q (w 0x1e6c35f8422837b 0x162c66987c3109e 0x8ae10e8f5a8383 0x7043fd81bd139d) (w 0x6f62c58ad31396 0x1efc526857b0845 0x42a454d41c18b1a 0x2aec4e589cf09de)) (q (w 0x70440087ff0ff6 0xb7c16c874306a6 0x291c4c981bd156a 0x3c18a83170632) (w 0x8c010801f0f22 0x3d7c4ce80c91342 0xdb4806400f82a6 0x3e4d0800f1a6a)))) (q (q (q (w 0x268400787651ed9 0x195c60d89968193 0x1dbc47e8021003a 0x26840078765139e) (w 0x70600e8c1a837b 0x333416fd0a91396 0x1d944e78771137a 0x1e44064876f11fa)) (q (w 0xd4c007876b13ae 0x268400f802105b2 0x1d944e789a502a6 0x274a064c9a1001e) (w 0x26641a081cf1b2e 0x1dac4eb8f11179e 0x17fc3b289cf0cae 0x2684007876f11fa))) (q (q (w 0x2ad42b590488787 0x273c3a480c3199a 0x1e443b889bd0eca 0x2684007876b13ae) (w 0x131e064899d02a6 0x14e639d87ff18b9 0x3244ce83c31389 0x195c2638e668787)) (q (w 0x1d944e7876f11fa 0x399a263c9a1001e 0x131c71883830222 0x7c01082d9003a) (w 0x3c4d08765139e 0x2d9a263c0c9133a 0xf0c26389d30ffe 0x3244ce800f0e76))))) (q (q (q (q (w 0x399c4e740c99326 0xf0e4d0800f0eca 0x272c1e18ccd2151 0x273c3b788fd0192) (w 0x1e443b889bd0eca 0x54c007876b13ae 0x7c01082d906a6 0x33344af40c99342)) (q (w 0x1dc44de8765139e 0x265a1e1c9a1001e 0x1dbc47e80c905be 0x275c3c88765139e) (w 0xd4c0a9800f0ed6 0x268400f802105b2 0x3c444ce40c98786 0x32418e8319148e))) (q (q (w 0x3264d081531326 0x272c115c22b1a65 0x2aec21185a30d4e 0x2ad42c2857b09ba) (w 0x2fdc3de87bf07ea 0x1dbc47e87490e76 0x1dc44de8765139e 0x3c3b589d70f22)) (q (w 0x8aa16fc1531342 0x2aec4e584e30b46 0xd1c16f88010ffe 0x273c3b788fd0e92) (w 0x1e443b889bd0eca 0x2684007876b13ae 0x1dda115c0c902a6 0x1d944e78749037a)))) (q (q (q (w 0x40320dec9a1001e 0x2f4c6e982df86a6 0x138c2d181bd12c2 0x26f43a48abb1016) (w 0x275c11589d30ee2 0x3c3b289cf0ed6 0xb7c85444239342 0x54c3c8876f11fa)) (q (w 0x1d944e7876b13ae 0x20244e589a1001e 0x42cc73342df8846 0x28c24086a3029e) (w 0x26645de831f0ade 0xa3c1458057132e 0x1944d489b3175a 0x2e2c09982fb00d6))) (q (q (w 0x6b413285a912c6 0x1dc44de8bcd1382 0x25845e98dd30b36 0x32416f8749037a) (w 0xb641a990a91396 0x1e441e1801f0042 0x274c0a9876b13ae 0x23f43b289cf0456)) (q (w 0x53e4d0800f0ede 0x216c40e862f1bd5 0x10b42b7829b0902 0x1ebc20d8999133a) (w 0x53c18a8343067e 0x374c3e58bcd0b52 0x21fc6938bd31716 0x272c0de896112c6))))))) (q (q (q (q (q (q (w 0xf0c16c83532152 0x324099822b13a6 0x844d489b3003e 0x273c3b788fd0e92) (w 0x1e443b889bd0eca 0x2684007876b13ae 0x4b44c9400f82a6 0x4b61a18a468193)) (q (w 0x291a0a7c7eb1a31 0x6542ec41539fda 0x6f65f78992832b 0x53a0e0c0210381) (w 0x4420a7cd351a6e 0x69c00e801f2166 0x99663a89968457 0x325a16fc00f05d6))) (q (q (w 0x10dc22543c385da 0xb7c3f689ce8847 0x10de566800e885b 0x265a263c2e9001d) (w 0x385c4e2456f886e 0xf3c5d382030b1b 0x2aec26b8513137a 0x7400f8c911b96)) (q (w 0x1bd44e78ec70eae 0x7044cb800f0c52 0x36822d4c2df13ae 0x28c2d48c970166) (w 0x11ae20c846a8b53 0x3b1c314841904bd 0x10b416f89cf0dea 0x26f47ec899084bf)))) (q (q (q (w 0x8c00f84a1098e 0x3c0f282df139e 0x17042c681c1132e 0x1ac2d4825f08da) (w 0x18a423589af082e 0x273c21686f51d8e 0xb8c007425f85be 0x97c4ce81c1132e)) (q (w 0x10b67a989c684bf 0x273c011802104be 0x847a9425f85be 0x11ae16f89cf0046) (w 0x3b1c40181c10add 0x30a416f86f5139e 0x1b4035806504be 0x8432c842c84bf))) (q (q (w 0x10b616f89cf0046 0x23e2236c5271599 0x26744c88c190a4e 0x7c1e082e305d2) (w 0xb7c4e7800f003a 0x3f644de43c18046 0x324455d85c11306 0x1ac011801d003e)) (q (w 0x15be4eb82df139e 0x23f41e089af159a 0x3c01180210c7e 0x1b420c86f1082e) (w 0x3c721e0c25f1396 0x264c3c286910aca 0x45c6a781a713a6 0x7c00e8c911576))))) (q (q (q (q (w 0x291a2c6c2df139e 0xc8474945a996aa 0x8ac5aa89931332 0x274c61282e3133a) (w 0x1e0c69b87a308be 0x144c48289af0e86 0x1df451b86ef0a4e 0x105c007806d17ea)) (q (w 0x1f140ff89cb0832 0x324455d87ef0ebe 0xb7c4e7801f003a 0xb7c79e89ce8c5f) (w 0x131c31789908c8b 0x273a12fc25f0782 0x35521e0c2df1e7e 0x1a540ec81c908ae))) (q (q (w 0x27144cc87110762 0x2fd42578c4711fa 0x744d489b30026 0x26bc16f89cf0042) (w 0x992009c00f01aa 0x15bc47e402184be 0x30c171899c84bf 0x273c007851f0976)) (q (w 0x8421d843f05be 0x101222bcc75132e 0x273c011801d0a4e 0x8421a843b05be) (w 0x32042c689c48caf 0x117c2b789c70ec2 0xb7c4e780230dea 0x275c55a89af09da)))) (q (q (q (w 0x1e147d5456f8c8a 0x2fec4e989c511fa 0x272c76386b70d66 0x13344de85a30ade) (w 0x7c32289d70b82 0x1a0c20b806b0046 0x2ad432b89af0042 0xb7c4e78abb08ae)) (q (w 0x3b0c24e456f9322 0x26642ae83b1039e 0x1acc35d89d3138a 0x10b401086830d6e) (w 0x7dc24e458d89da 0x13b42ae8cf503ef 0x32f412f46458762 0x12042c689cb0c5e))) (q (q (w 0x26bc2b78513137a 0x265c22b8ab50cae 0xb24011899118ea 0x105c16f89cf001e) (w 0xba4132425f9576 0x101212fc25f001e 0x273c011801d0a42 0x8421a843b05be)) (q (w 0x324421b402184be 0xb7c4e7801f003a 0xf0412f426584be 0x115e2638996880b) (w 0xb7c4e78525086d 0xb944ce443784be 0x10dc4cb80138026 0x325c55a89bd100e)))))) (q (q (q (q (q (w 0x135c29285170a16 0x273c00789cb080a 0x86010825f05be 0x840e08265132d) (w 0x97e5fa88fc8043 0x1bca132c62907b5 0x18a41ee43db8c52 0x101637288fc87bb)) (q (w 0x23f221bc6291689 0x190447e44c78c76 0x163631e88fc8adf 0x1bba317c63f11f9) (w 0x18a40fe463b8c52 0x18f63b088fc83fb 0x23f231fc76d11f9 0x1b8c47e46418ece))) (q (q (w 0x19c637688fc8caf 0x23f2351c6e711f9 0x7cc47e43d787ae 0x1a9e5fd88fc83e7) (w 0x23f2359cca711f9 0x345c47e46b7989e 0x1b8e75c88fc8d77 0x23f2372cdd111f9)) (q (w 0x36e447e46e798f2 0x1bbe7ac88fc8ddb 0x23f2379ccc711f9 0x1b2c47e470f9732) (w 0x1c4642f88fc8d97 0x23f23a4c8c711f9 0x18a4787475f9902 0x1d9e67288fc8ec3)))) (q (q (q (w 0x2c923b6cde311f9 0x2f5447e476f8c52 0x1ebe4f988fc8f47 0x2c42187c30f11f9) (w 0x18a45a447c18c52 0x213e7c288fc9013 0x23f242dc6291dcd 0x289c47e485fa0de)) (q (w 0x24165e088fc918f 0xa24c8cc8511f9 0x18a467f40298c52 0x24de49b88fc932f) (w 0x23f20fdc62903f5 0x18a40e24999a04a 0x26763148c9a838b 0x10024d0c62917a1))) (q (q (w 0x18a43d344018c52 0x18a63148ebc8f4f 0x272a235c46b11f9 0xb7c4e741c18382) (w 0x23f64d3890a85bf 0x135c00780130381 0x201c290850b1222 0x1b403585171852)) (q (w 0xf042928c9700ca 0x149464b845705be 0xa009c2df0782 0x39f447e41c1868e) (w 0xc523855f0f16 0xd0419e8993184a 0xb8c52e822b065a 0x3c1ef842d09da))))) (q (q (q (q (w 0x30a461c80131576 0x325c032806d00d6 0xb7a1e0c31508ae 0x28c770442d9862) (w 0x1cfc49082c10b46 0x4c55d84ed0ef6 0xf3c007875b05be 0xabc11589930abe)) (q (w 0x2972115c0131576 0x2444115851785c6 0x3c1e0846b1e86 0x10b45bd8c3905be) (w 0x1ac6148457192e 0x43ca115c06500da 0x3c402846d0026 0x26ac794400f85be))) (q (q (w 0x242c235861d0d06 0x2aec2ae8ec71a12 0x1fec00187850026 0xf0616f87ef1a6a) (w 0x2aec216c98308d5 0x1d8c248446b8026 0x325c23589110a26 0x1fbc7638d350782)) (q (w 0xb7c0358023003e 0x3c5bd83c70026 0x1ac0328c290456 0x3e61c802100da) (w 0x8c00f85052189 0x10b469a401f85be 0xb7c0098abb0fde 0x7e007801f1222)))) (q (q (q (w 0x7e00f8ec705bd 0x325a010c51f1c59 0x3c16f84571006 0x30e200fc01f00d7) (w 0x2014629406d85c6 0x194011801d00d6 0xb7c00f8b7b0a36 0x3e63a8013001e)) (q (w 0x191439787331aed 0x157432e83b10d22 0x1cc439b8d888027 0x25e46c687b4803b) (w 0xaf444a8b5f1052 0x15ac05d8327003a 0x7e1a08398803b 0x173c0669003106d))) (q (q (w 0x8e1e786550da6 0x30e2032c473080d 0x1ae51586631226 0x43ea115c2750e09) (w 0x140c26542df8672 0x169c0b385d28673 0x43618e810c8783 0xd92203c00f123d)) (q (w 0x3c2274365801e 0x113e0078d0c885b 0x1072228c00f08a1 0x3c406441d801e) (w 0x11ae00785e688af 0x259a0a4c00f0291 0x3c20a446d801e 0xea600783a8882b)))))))) (q (q (q (q (q (q (q (w 0xe9220fc00f083d 0x3c49d43a5801e 0x173e0078d788923 0x38322f3c00f1c1d) (w 0x3c35d4645801e 0x20360078dec8d77 0x3b3a47ec00f1ec9 0x3c039491f801e)) (q (w 0x24ee0078fc080e7 0xb824b3c00f15d9 0x3c68d42e1801e 0x1ea600787a8934b) (w 0x24223f8c00f0fe1 0x3c3d74909801e 0x26a6007902e8f5f 0x165a0bdc00f02f5))) (q (q (w 0x3c61e4597801e 0x26be007905c9357 0xa0249ac00f1269 0x3c6304281801e) (w 0x26f60078fe49367 0x3fd223ec00f08f9 0x3c20049c1801e 0x27160078d628803)) (q (w 0x373a4e3c00f1729 0x3c6fc49cb801e 0x41e0078106939f 0x215a3d3c00f0f4d) (w 0x3c7514857801e 0x275e0078ee293a7 0x39a24f9c00f163d 0x18fc3a3400f801e)))) (q (q (q (w 0x89c2454a27891a 0x28b62d18d2e8917 0x173a51bc28d0fcd 0x2a6e4e7847d033e) (w 0x96c0ba8093080d 0x2df406940938726 0xc9c6da40d39a4e 0x37ac57d8d5484b7)) (q (w 0x34c2576c3cf0eb2 0x2f47354aef8186 0x1bec16d4afb9cee 0x2c467f789308df7) (w 0x1a9a58fc3190579 0x3842034b258a4e 0x24960fa8924968b 0xe3c186812b0fe1))) (q (q (w 0xf3c74580229693 0x8e5be86d30c9e 0x1fc45aac0e105b1 0x8b43824b67870e) (w 0x11ac1cb422f845e 0x24dc01c846a972b 0xccc23e47af8f5e 0xe441b4817a9733)) (q (w 0x7c40824bad8c8a 0xc32082c17b18ee 0x5d41ca430d86ca 0x11aa5dec0e902fe) (w 0x1ffc6e14bc19702 0x2f5601c811697a3 0x3bfa5f6c2a30219 0x15fc8094bf59c8e))))) (q (q (q (q (w 0xe4c13f89a497f7 0xccc67183611a4a 0x140c35949a58f3a 0x306628390548d67) (w 0x2eb460dc19f089d 0x307e0e78aae975b 0x3092614c56b1cf9 0x208c15e4c3d9866)) (q (w 0x311618d8b5c9047 0xe5a627c0e10089 0x11ac49b4c53834e 0x436249bc1f51bb6) (w 0x17fc8634c579d96 0x258a62ec3250c92 0x1aea630d0311566 0x19848534c75835e))) (q (q (w 0x32060d78d8a98f3 0x3c12642c29f2229 0x2d6e3c58cab16b6 0x1c943968f730eed) (w 0xeec88584669923 0xcfc5d24c9b884a 0x32ae62c83e6994f 0x3ea265cc3a50971)) (q (w 0xcf41c84cbd84d2 0x1ccc5514cc3850a 0xe5a251c3b10946 0x208a663c7ef06da) (w 0xcf416048239b32 0xcbc54d4ccd854e 0x15341d4893a9537 0x338e1478dc699a3)))) (q (q (q (w 0x2aea672c7ef1861 0x1e6c5fd45218a42 0xe525fdc7410f32 0xa3c23e4cff851e) (w 0x2aea684c3330ffe 0x200455d45158a2a 0x1fe63fc8aba9003 0x2aea0d6c1ad1575)) (q (w 0x1fd455d450b8a16 0x201e4038aba8feb 0x2aea3fec7fd1575 0x146455d45258a4a) (w 0x176e2ed8aba8a33 0x2aea2c2c5851575 0x15f455d45818b02 0x177e2ef8aba8afb))) (q (q (w 0x2aea2dac5b51575 0x16e455d45b38b66 0x16de2db8aba8b73 0x2aea2f0c5e11575) (w 0x11c455d446f88de 0x17962f28aba88e3 0x2aea23ac4751575 0x148c55d45ed8bda)) (q (w 0x14262848aba8a47 0x2aea286c50d1575 0x178c55d45018a02 0x6ce0d98aba8bc7) (w 0x2aea2f5c5eb1575 0x15cc55d45718ae2 0x16c62d88aba8ae7 0x2aea0d1c1a31575)))))) (q (q (q (q (q (w 0x67455d41a18342 0x6d60da8aba833b 0x2aea0d8c1b11575 0x17cc55d45fd8bfa) (w 0x17de2fb8aba8be7 0x164a2fdc5fb1575 0x17142df45938b8a 0x17062e285c08b7f)) (q (w 0x11e223bc5c508ed 0x171429544798b8a 0x14c62e285308a57 0x16422c7c5c50b1d) (w 0x17142ca45918b8a 0x6de2e281b68b2b 0x14ca296c5c50a59 0x171429445338b8a))) (q (q (w 0x17162e2880a8a53 0x402a404c7531011 0x1a40bd480b8afe 0x34364028c309577) (w 0x30125fdc51517f5 0x1d5c7304c058eae 0x28de0d78a369a2f 0x442268dc6952109)) (q (w 0x69c5744d2d8eaa 0x34be3ac8fda95d3 0x2d42698c325218d 0x1e440b54b5191e6) (w 0x358e0b2819682d7 0x2bfa6bbc7912205 0x1a446504aff8f16 0x8e3a980229943)))) (q (q (q (w 0x3d726bcc7531f75 0x1d645bb4d8b8ea6 0x2fb618e8bec96ef 0x365e29181b30bf9) (w 0x101c22786a30e41 0x17f40bc81b51b43 0x2fec8694db98be6 0x1cfc20f86f29b87)) (q (w 0x1bce1888341057e 0x12ea6e5c46f0e45 0x14943c04dcf874a 0x1fde3fb8ac49ba3) (w 0x1d8c6f1c50b0ef9 0x17dc04a85f29bdb 0xce61eb8338812b 0x1e026fcc1b30225))) (q (q (w 0x14242014e0d8a42 0x148c6454e0f87ae 0x157445287769c2f 0x428472748a589de) (w 0xc848244e2b8f6e 0xa3452a8b829c5f 0x2eb65d686449707 0x405a727c5a311dd)) (q (w 0x25da730c7990f36 0x2ec541497780de 0x39de0da846a9cd3 0x299a745c1f50b19) (w 0x23cc4c04ea389ba 0x20be479882e9303 0x2362410c8f31041 0x23cc41348d991e6))))) (q (q (q (q (w 0x20ee479883a904f 0x2e720abc8f302ad 0x23cc46f4b9d91e6 0x230647988c091bf) (w 0x1042407c8f3101d 0x23cc70a441191e6 0x254647989509c2b 0x38f2601c8f31805)) (q (w 0x23cc62d4e3d91e6 0x386e4798e1a98b7 0x3c02027c8f3009d 0x23cc7da4eb991e6) (w 0x32264798c889d7b 0x2d5a6ddc8f31b75 0x23cc5ba4b5791e6 0x65e479819696eb))) (q (q (w 0x39aa2fac8f30be9 0x23cc77e4e6b91e6 0x27e479809e9d87 0x2daa765c8f321b5) (w 0x23cc8654b6b91e6 0x36b64798dac9d9f 0x43da086c8f30219 0x23cc6b14ee391e6)) (q (w 0x3b9e47991109ac7 0x3822708c8f31c21 0x23cc0c94e0991e6 0x2bee4798afa8327) (w 0x131a479c8f317d9 0x3acc01b4bed8d9a 0xeec45d88d8806f 0x18fc24683389177)))) (q (q (q (w 0x1d1a759c59b0673 0x368277ec2a718b2 0x368672f81b50346 0x383c2fe8de50795) (w 0x11bc28483d71b42 0xcfc0d686448797 0x36862378da09c1f 0x44a780c78b0d61)) (q (w 0x11ac69d4f0f8186 0x45c8278f1d8076 0x313a798c0e50366 0xbac5154c4f80ce) (w 0x3cfe366870e9e7b 0x2bf2405c80b0f7d 0x142c5294f4b89d6 0x6d41b24f538a42))) (q (q (w 0x3d6619789cf0722 0x272a131c263080d 0x11d42fd49cb8686 0x3d763a790d89eb7) (w 0x101a7afc21d0f91 0x27aa7b2c1a3036a 0x27ba7b6c63f07ae 0x10843604f7d85da)) (q (w 0x1dc460046c1882e 0x9040bb82629803 0x132a131c243010e 0x10842c84f858b6a) (w 0x68c3f84fab8d8a 0x2daa7dac3910726 0x27ca7ddc11f0246 0xe5a7dec46b036a))))))) (q (q (q (q (q (q (w 0x22f44a34fc18fe2 0x202a45ec6e10776 0x5843f8480b8f3a 0x15643e3854082c3) (w 0x31bc027810d1f76 0x1e470c800902d6 0x186c75487350e66 0x3fdc73a8e3b0856)) (q (w 0x197c7498ea11d22 0x1e1434a81cf04ea 0x13e5e9887f063e 0x15663698eab1995) (w 0x1f1e0ec83b50c2d 0x35e627385a31af1 0x10ce2fb84330bf5 0x26825aec31f16b9))) (q (q (w 0x10946d642918522 0x195e32b89909343 0xf6441b90070c6d 0x1c321ecc6d316fa) (w 0x23845b8861b1936 0x113628c844c906f 0x3a565b78c671d29 0x15d4755c1c916d5)) (q (w 0x129424184850172 0x15d65b78c67093a 0x206c2ab856911bd 0x180c00580ab093a) (w 0x3ad430d8e6f0e66 0x13cc33083b10c26 0x1a843468eaa9f8b 0x32fe0f98cbe9d57)))) (q (q (q (w 0x17bc0728abb18f5 0x31ee237840c9577 0x95433786f700c5 0x35543e883f102de) (w 0x42946f58d7b0c62 0x349c5be8c6711a6 0xec44b0896312d6 0x3a72031c3cf0bfe)) (q (w 0x19cc039416f9cbe 0xeb2039c77108d6 0x19be1b08d251fa6 0x4122339c03f15c9) (w 0x46237bc4f90cc2 0x42bc0e947d182f6 0x3d627e4c0b90772 0x3dcc8184fd3900e))) (q (q (w 0x194c2ff81cf0d2a 0x1b8438346538e9a 0x32ae0fa8caa8dc3 0x2bca7b9c80504bd) (w 0x3742579c481079e 0x13e43bb4fd7a012 0x3f6e72f8fbc9fb3 0xa3c7ed8e5f0721)) (q (w 0x68c3f883909fb7 0x3ef640089f31f7a 0x3f8672f81b3072d 0x29ca7f2c0810ba1) (w 0x2a927f4c9fd1f86 0x30c64b4feb9866 0x3fd65ee8ab51fdf 0x3fee7e78f2d1fd6))))) (q (q (q (q (w 0x406a801cfef17b9 0x24d2803cc331f86 0xb1c18a80031f9a 0x3b5c4ec4fcd8186) (w 0x27f461989e31b6e 0x2e2c7fa8ab51f9a 0x36de1768ffb130a 0x3f3601f851d0231)) (q (w 0x36de1738db714b9 0x174430584250779 0x27d21dec49f093a 0x19dc30083071f3e) (w 0x156c2af88c1024e 0x22e442a83bd0a9e 0xf4c43386f31186 0x36406b82cb079a))) (q (q (w 0x238c81d8c0f174e 0x26344c2898b1152 0x168c25e87c5179a 0x245c47a83df0902) (w 0x36dc1a089610eee 0xc1e3a884e305da 0x3e7c4ec90b113c5 0x22a60518bdc8cef)) (q (w 0x1e4433b855f093e 0x36dc2408341060e 0xc1e47a84e305da 0x26363c287911fd5) (w 0x15742af8fe91431 0x230c45c83bd1f3f 0x2e9c16583d310ce 0x26144c588e3181e)))) (q (q (q (w 0x1ddc183898d179a 0x168c47a891712c2 0xb9c6db83df0902 0xc1e3a884e305da) (w 0x1b341a086e3057d 0x2e9c3e7898d079a 0xc1c6938bd3059e 0x28f2183cdb70b46)) (q (w 0x28d42ae8a390622 0x28a486c8d4b0cce 0x282a188c4e30eee 0xfa42af89e91ec2) (w 0x7c0c385d70ba6 0x1bcc80c828f0ffe 0x408c1de43e98682 0xc421dec4811a96))) (q (q (w 0x219c1de8f9f07d2 0x1ddc6078ba70596 0x23d448b896111c6 0x2f3416789851316) (w 0xbb42d184e30f8a 0x12043a882e705d6 0x12f41838a531b6e 0xc1c3c8908e860f)) (q (w 0xb9c52e8307131a 0x1ffc65e871a860f 0x390c52f828f19c6 0x34cc32a864914de) (w 0xc463a882c90eee 0x341c52c8d0914dd 0xc444b08bd31f9e 0xb9c27189df143e)))))) (q (q (q (q (q (w 0xc4618382ed05d6 0x174c04084251d85 0x2dbc48e849d0ba2 0x157c3bb896312d6) (w 0x36433b86db0c5a 0x303c5d38fcf0f9e 0x2f4c167903b206e 0xc1c2d184bd1a4e)) (q (w 0x138c17683410902 0x3b821dec3110ea2 0x19dc316855f1562 0xd042d18fcf0f9e) (w 0x174c04089a087d3 0x19dc2af849d0ba2 0x3e4443387910f1e 0x303c5d382cb0c56))) (q (q (w 0x26144c588e32076 0x1ddc699865507d2 0xef447a891712c2 0x120418385a3097a) (w 0x1d4427182ed0682 0x25cc80340818622 0x276c51e8785059e 0x219a188c2ed05d6)) (q (w 0x303c5d382cb0c56 0x2f344c2898b11c6 0x120418385a30ea2 0xef6040898d0597) (w 0xcb47d481fd2101 0x27f45718ce30552 0x341c79d8783154a 0xb3c8528fcf1e5a)))) (q (q (q (w 0x1ddc4b08d2717a6 0x1d441648311077a 0xbb42d184e30f8a 0x11820fec081060e) (w 0x29cc3c282cf0596 0x138c3a8808103fa 0x3c32040cdb705ce 0x24745e98193032e)) (q (w 0x40ec4b488e112d6 0x25846939037097a 0x3f942e941fd8b46 0x8861108a468597) (w 0x5ea167c3a7098d 0xcb4758430784fe 0xef6147838e8623 0x3a0a1f4c55d1569))) (q (q (w 0x3092315c08106aa 0x18ac0408355065a 0x212c4f1408194ba 0x416c1fc462b93de) (w 0x3f740fe43f9879a 0x168c271866708be 0x18b64b5891d11a6 0x19de16581970ba5)) (q (w 0x130e24480d70985 0x1c62371c2e70101 0xc444e246f388de 0x148c68a4719940e) (w 0x212e72f8cfe8f9f 0x3042fb854b02b5 0x27f24c5c5810a32 0x17f24c6c9df0636))))) (q (q (q (q (w 0xd924d0c51508de 0x11c42fd4a0788ea 0x6842034a0b8362 0x1da47c241a18362) (w 0x1b2a607c501091a 0xe45ca4cbd8caa 0x307267fc20b020a 0xf644b04c1d8176)) (q (w 0x201c56484e70eee 0x29740478c9d079e 0x34563698651054e 0x2b247ec906312c1) (w 0x144c28681e10b36 0x39482782d909aa 0x1d1439f8d151222 0x23c01c846b04ca))) (q (q (w 0x1ebc32882a714ba 0x1b1a68ac03f16f6 0x242c4c986250686 0x2b243c58d2119ae) (w 0x1fac66386ad0006 0x194468a8d350fea 0xe943d782651892 0x105401f8b7b083e)) (q (w 0x297404782ab184a 0xe3c18a8397054e 0x189601c846b020a 0x2444824902b07d1) (w 0x35e435686550f16 0x3f8456480031a6a 0x189469587ff104a 0x4141cb838f062a)))) (q (q (q (w 0x2dec3d782650e7e 0x11ac1558c25007e 0xa9c52e808f0072 0xfa410482e087d3) (w 0xc5c57c42e18e7e 0x3094523890b07d3 0xa141478c4914ba 0x4441d286230146)) (q (w 0x1ebc3f8819f01c2 0xb8415582a7052e 0x2b8c0118b168c4b 0x15ac43046ad967e) (w 0x1ab63568b368d8f 0xb8617086250425 0x2bf43c28d8b2151 0x2c2c5848ad5160a))) (q (q (w 0xb642e281e10a32 0x34ec3b984d719be 0x2dec6bc8d348c4b 0x1ad457247eb9222) (w 0x1eba412cadf15b6 0xb8466f8d3b0fd6 0x1892430c519070a 0x21842948fe11002)) (q (w 0x34ec1c587730f5e 0x84a430c2e1070a 0x21861c588610212 0x23046f5890f0b05) (w 0x42941e786971e66 0x427c58c8b39159e 0x1a5e0118c488b07 0x1a64501490f8f5e)))))))))) (q (q (w 0x106c2b5890f1626 0x1ab45c585831a02 0x429c4b089631a4e 0xc543d7874d197a) (w 0xd0c52445839a76 0x2e2c2b590391a02 0x25844b1862107b2 0x2b5c3278d330f0a)) (q (w 0x160c56f8ae515c6 0x14a43fa8fe11002 0x1dcc26b88610926 0xe2c18a87af0e9a) (w 0xf6617083851a76 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,20937592543552548705730212672303054852),(1,2064508),(7,72844163925875579257790517),(8,257522057164194992526507319301),(9,4612194980717128228937),(14,37782916756040582982565917),(15,1153060604975906976),(16,1153058408099946622),(17,8377088290750377728064530516992073),(20,633902076238798212869196726375),(23,812120101421584147896101838865),(25,9740061028098951421956),(26,9740205143287027277828),(27,207996898847158481117142654980),(32,596752388641456837677311918232),(33,109961364504713),(34,65289373713512167852130448),(39,4605588495435695112572272367068230452659953670),(49,513166747051290671220402105835452795265030),(50,8892235975917911220369),(53,7305455646475100659766),(54,11274739765),(56,136902687924376),(57,968374537145360528),(64,4686017983609290809396),(66,995364245246484533),(71,974901),(72,114910307860625),(73,9445588753034463469719),(74,9445732885817342435424),(79,3173083200348500451344),(80,124824727087445609443172371),(87,42540427926346234526523019085673545801),(100,120409073868828),(101,16980090908),(103,15237474508084322050083),(105,8376927351593282970459234346778646),(109,10256632915856673923093),(110,10256772556582583205911),(111,13208400238713586335751),(115,968378385771675807),(116,100066162573463),(117,117658348617879),(118,117659959279767),(120,7140255034235639892578951104208921),(122,810717759499149337),(123,136351522816025),(124,1121480427371659326),(125,6973679969924859863092),(128,100066363891861),(130,824255500174762137),(131,977381735796056217),(133,109961968525449),(134,3501389870579092290673567386909221339546042372),(138,7969957310228610580616),(148,10404346509174138716187),(150,12684861484),(158,102761941677051505128251421),(159,119857371897885),(164,53199119357137855168815157),(167,139102986346622),(169,12147916844),(171,1805968741356404742),(175,8117526758669373644940),(176,11879653407),(177,12986944727638819987479),(179,14093884496544901898271),(180,1139529467276206237),(181,945881095376874730880709836831),(183,1085467027609747552),(189,11678261401),(196,703177749821822150881258446868),(198,10805780508),(199,703177749821687039593298403340),(201,285879954698489965113258796356429416505147352338898950),(202,106389051208817216625778705),(203,13903864545800483934175238),(206,88521357631584),(208,95668317397088),(209,10805829728),(210,7969898749689559416977),(212,88521223381088),(214,10805813344),(216,88520954880096),(217,10805780576),(218,10805715040),(219,5940563246247708852321),(221,14499438098204019703812),(222,99515802222620),(223,10847144907794861588519),(224,12684861564),(225,130869835760325128897200163),(226,131957435752551),(233,107598235323386772274356229),(239,7221300422609028972433429892464660),(241,886401642488316187993707397158),(245,10846928735012546469922),(246,10847144907794660253730),(247,10847144912193109418018),(249,96218610196582),(250,100616656707686),(251,2495003807733439070947687925432388),(252,100067236446375),(253,75263528301732462700200039),(254,34438048587561561346478013827378494446695044284432),(257,6957158679035360798901875314835497),(258,1144052856032034935),(263,1605732),(266,309521885453440587979123294228),(270,3137913),(272,102816082649132),(273,37783433377474536360345636),(274,128655344099495),(277,111225344864161882049978409),(279,111225344864159680141041701),(301,14020097521897922011165),(303,17181909094),(305,8707723493685641715873),(306,13423403111),(313,742796666782169733297973993489),(320,1085478023397187742),(328,77380624486803734090883175),(334,118779396986073866154590212),(337,94905362591999278646140963),(342,619044377214654560521313239220),(346,111225344864159682825412653),(347,1878069772278399068),(348,38387305919409498479984711),(349,2535600816101957646817432355643445),(354,103366643851412),(357,12986944728738600517649),(359,16510730342),(364,104465886920854),(367,1153060607593242805),(368,100617327812761),(380,309517654397539374763851620377),(387,97318121775257),(388,855787295844155546),(390,9224218816401005297808),(391,7933005282983690838118),(392,103915996004380),(410,12550840364),(411,102816485187737),(412,999917329072070758),(413,1139547609687875757),(420,99517413433497),(421,139100905971756),(422,8412688192242479177876),(433,12655038458795020525655),(434,12819325072),(435,12819325054),(441,1107988324952694953),(461,67),(463,13208400242012188368963),(466,197),(467,199),(468,211),(470,7010587004609114628248),(477,11953868503918762827780),(478,1085471976418779296),(479,959379434061930649),(480,7748752016770491319457928920629279),(481,10201538615),(482,70730610029136197289484436),(483,116561924391109),(484,125358017413317),(485,633898146307430170249290104928),(488,179226167279687),(489,179227241021511),(490,179227241136199),(491,118210990497894),(492,636366771797948465360927924345),(493,1144045712696524903),(494,14362927207),(498,9076770979996205891679),(499,135252481073318),(500,279805582444859063236208992276),(506,1153060609606656188),(508,56828959477341169534609391404070928471),(509,141303955308656),(511,126941897095542867908812885),(512,633898145901538737037482729575),(514,140203907735654),(515,11678236816),(516,973051398690409051113929097220),(520,1824016129241743426),(521,1143997876692525109),(522,205),(525,1711437685778513980),(526,219),(527,235),(529,1080978822956974221),(532,13134550210374026240036),(533,7221280614359363798183568682098724),(534,122607426191521),(535,126941195970631135958433804),(537,9445732883617581105248),(539,1080989263015518311),(545,37726371512884956802973384372658518878577282498566),(546,3763460089245669244944),(547,309054892253195809515466024032834398810279675540062212),(548,113643491687327865349251097),(549,1080978823225868432),(550,68916630976875146406690912),(551,16174686366),(552,131403519107230),(555,12819243169),(557,18445188629502782599727253331441336326),(560,1855549574849822808),(563,12396644407632368042000),(564,12396716465226405969936),(565,12819292304),(566,842273747243368601),(567,132505178546272),(568,114912455172192),(570,132505178087520),(571,1080978823225868385),(572,941364485729419361),(573,16711852231),(574,1153024871250657433),(581,1135039063399366701),(584,120960574709908),(592,31133566489239492302782484),(593,7221379655909810011544118534676500),(599,1153058409174073525),(609,103367511432038939214929939),(610,534836342184368728903346888740),(611,135255903748198),(614,999917878962077846),(615,10201538613),(617,85770296074293),(640,119311441764448),(644,119311441666144),(645,136903762042976),(646,119311441272928),(650,119311307448416),(651,12080046121),(652,119311307055200),(656,136903761928288),(657,119310501748832),(658,136903761535072),(660,9150562459341049888865),(661,8006850814871858249825),(662,9150562459341049495649),(664,9150562459340244189281),(665,9150562458240732561505),(668,1139546511585542317),(671,402938189067800919618494819228475361198084),(672,124826092304153396034289690),(675,8154447273364238590130),(677,14966800539),(681,106390158035981287140491293),(684,314470926117855854011290730555),(688,136351657132057),(694,14020088508100255383581),(695,135253219131494),(696,121510733455456),(697,139103053766752),(698,38091568504006427437466809384741607941358917754886),(702,121510330736736),(703,139103053717600),(704,121510330343520),(706,139103053258848),(710,135255903486054),(711,9298154428528259072097),(712,8154442781860312612961),(713,1135028616360591457),(714,9298154428527721807969),(715,140204712624311),(716,277332120402588647808542720046),(718,7140254967139149950700523096711237),(724,12148162604),(725,2576128491667399616553449010085904),(726,12913153249393756520478),(727,13134590743870720811049),(728,122610245099616),(729,140202699612256),(730,140202699579488),(731,122609976205408),(732,140202699120736),(735,1004422578033639521),(736,1144036915529629793),(737,1144036915530088606),(738,9482770506747171700833),(740,102762421305909871135760404),(743,11879686302),(746,12987512183940916576288),(749,122610379333728),(750,9298154428528259072029),(751,141302211256416),(752,122610378874976),(753,122610110439520),(754,122609573568608),(755,1153060605110100128),(756,963853891261898837),(757,121510598811744),(758,141302076940384),(759,7933005275836261277832),(760,136905372278936),(761,9445732885817342951520),(762,19042721724462630468452358),(763,9445732885817342558304),(764,106389051217826615239376921),(765,9445732883617782431840),(766,9445723876418527690848),(775,100065961246871),(780,13134568224770857787428),(786,23478180270229774592601505154086295284432505725012),(787,77380587633874376429707477),(788,1144045712696664167),(789,6678405948009598910488),(790,4203863353472385339302774303158764913952014360),(791,130855172620390),(796,770037091630745471645229850662),(797,1080995317913337959),(798,16712130662),(799,16577650790),(800,17114783846),(801,108203214782563847118823462),(802,1153054008375959712),(809,36574175471429483755839529),(811,1085496715094859878),(823,619026846056118565188301799581),(824,140203772993638),(825,9371707181903312306248),(827,58487999441028388546135400738057289734),(828,126941380505638513257439277),(831,92369178271797),(832,102266795630643),(843,8377229432840039132978358996623433),(849,132507191599206),(850,132506923606212),(851,140754200232038),(856,309521885859327508242703425577),(857,7933059333877948137574),(858,13208440776058035019814),(859,118210990227558),(860,139104396091436),(861,824256598612508774),(862,1139548160047939757),(864,1135039063399366875),(865,4686035998007800537148),(867,126035128777207019330576404),(869,12282306662),(874,500914421643819640010762882085025894088710),(878,13503521126143666995246),(879,1107989974220185766),(880,500956458844291995273170048441107347800110),(881,572023679639806007),(882,8377244271195364529922771522347090),(883,136905170927718),(885,140203773485158),(886,16711876710),(887,136903627710566),(888,1144046262788374702),(889,9445818464107209760864),(891,2535603294400404365641304639086652),(892,314474553079750607391741894705),(893,7748489607334336541080172905840758),(894,12987503211926369583192),(895,1607853793696514108),(896,4259615216634763967248433248561690547450937350),(900,13577880060690826919984),(903,130856313757798),(904,7933045818130055766118),(908,77380144601219299138813980),(917,1080989263283986477),(924,12581228962302216781874),(932,7748415323679420728317234843140198),(943,9372067517708432359526),(944,945858732204607298538649927732),(947,8191322758109136601190),(950,968384433085554790),(951,1080989266169634919),(954,9408663734191557648528),(969,32644797613785568709779494),(971,140204712829085),(977,136903493099622),(978,8744815141316982169778),(979,616568495401932214012220743783),(980,1144052860327510194),(983,100616656592998),(985,103915996815404),(992,139652338999399),(995,107598235323386771469082629),(999,7416352313939464454240),(1000,972873187292512392),(1001,14020088508101597437981),(1002,129659803073003585993244677),(1003,77682892722613246647263385),(1010,1153061708313116862),(1011,62870636635070971071570060),(1012,141304224751742),(1013,76774685652813039190990945),(1014,17114800369),(1016,11879653534),(1018,17249067104),(1019,139104932995287),(1020,141304224751712),(1022,141304224686176),(1024,17249050720),(1025,140754200207513),(1027,17249017952),(1028,139654620700775),(1029,77380587354617104940302364),(1030,1153024870982197408),(1031,1751958535203815490),(1032,35893476559417857741561012497716887612),(1033,1825580282690812405835944039596036),(1034,14647012050793696116740),(1035,1112493574183149722),(1036,127241951433774327643832325),(1037,15089733908562725355524),(1038,15237560108916392214578),(1039,1715937986401337432),(1040,1783450743219552262),(1041,2535568626940742411780187117355028),(1042,886441843773341891834067615782),(1043,1751925545827958790),(1044,3514709),(1045,127242468005662085500534803),(1046,3547417),(1047,21762362033678585266511876),(1049,3252489),(1050,3350793),(1051,4739062180264293245549874890880678384057319428),(1052,257522661737771761182796259363),(1053,1765436344710070278),(1054,124825317342716425280978979),(1055,99516071190556),(1056,129661279064764051601522700),(1057,1121500773102297238),(1058,128452353245149422426816524),(1059,128452869835063674763231274),(1060,3252503),(1061,8892186430822639992928),(1062,3350807),(1063,100617327812710),(1064,115153431089379335219609608),(1065,14020088513050473963580),(1066,3219739),(1067,1139513522344272025),(1068,2760987),(1069,900812291498106981),(1070,3547421),(1071,139104932995174),(1074,124826092376219787239112746),(1075,15385134061506068627506),(1076,15532708014095745040434),(1078,1338767792904755849467804898082820),(1079,3186983),(1081,3252519),(1082,10884011393588184809488),(1084,3547433),(1085,3219755),(1087,3383611),(1089,309521886043610277204814233612),(1090,3547437),(1091,32644797613785567904186404),(1093,3350833),(1095,3416373),(1096,119859250946199),(1099,314474553374925539114781876260),(1100,3383607),(1101,1117008714118381652),(1102,38388006895679900456755229),(1103,2535603288355037357259617449910313),(1105,2576168111189487141387865214869552),(1106,309521584181288440346035322900),(1108,16980025365),(1109,3350845),(1110,1080978822957408400),(1111,108203030288100962167349295),(1112,3350847),(1113,7),(1114,3187015),(1116,3219781),(1117,262470492258837264976979705860),(1118,20937592543552549369948128208811835396),(1120,1769972933713297474),(1122,3252551),(1123,100617126486118),(1125,594275903767840261855075115060),(1127,3449161),(1128,3481929),(1129,3514697),(1130,1121514514916376600),(1131,1693419987324903511),(1132,1783483732595408962),(1133,137455463751861),(1134,3481959),(1135,1837526928123854914),(1136,3481969),(1137,3514711),(1138,64682143584893574792577044),(1142,3318111),(1143,14093884496544566927454),(1144,263409273004556988532299159350387844598478189591920646),(1145,427415755685924351888863206407067406483460),(1147,7895778482829684121673),(1148,8412688191692790612104),(1150,11678261405),(1152,4612172439626294001684),(1153,309517654618958859791048974396),(1154,824256599686299750),(1156,140750039097501),(1157,1867876),(1158,1153054011597389993),(1159,68626263513838295479164395757150855241),(1160,1753174),(1161,108863933456486),(1162,224496974553724874300888997703458408766718074733953028),(1166,3514721),(1167,118761551470745),(1168,16712130686),(1170,905324141758062694),(1171,819738703185747992),(1172,3121509),(1175,2393604140929073032062179803185200),(1177,3449191),(1178,14765695124),(1179,1085478023397187686),(1180,15237582615918338859061),(1181,120960776315090),(1182,8412471988114417819676),(1183,990909029164671124),(1186,65289890285401574774874257),(1188,8855504637150434468012),(1192,37726371519691933227391262780672832271979590500356),(1193,1067470223769706644),(1195,309521886523486864888958779480),(1196,963880281621602393),(1197,83571004678233),(1198,117655865073689),(1199,117657945710681),(1202,9445579735388707283088),(1203,1139547607204700317),(1207,855787294904623264),(1208,117659959255191),(1210,139100369076372),(1211,1080961228892078239),(1216,3166831053069703132748883200831401373210902534),(1217,4685981958111478079561),(1221,633889682350822708968854593632),(1222,9297969744649518538776),(1224,130854166012006),(1225,1277980),(1227,1080995318114664551),(1228,136902687793254),(1230,1080995317913362535),(1232,77380144776888824685133920),(1234,1153060605378617513),(1235,15369666760),(1236,65289927142860925175013524),(1237,139104731226293),(1239,117111478624409),(1240,102762421346443917250895892),(1241,229),(1242,3763523139640452431888),(1244,1052287420956796606389116428333),(1246,52292277418474293611372597),(1247,111225344855152482161369129),(1248,120960776331477),(1250,1153054008375992480),(1251,140753663123613),(1253,140749770694813),(1255,1153024871250632864),(1257,968384433085554841),(1259,9445872479260695068825),(1262,9334876743595215650840),(1267,13909331477518141128740),(1269,9076793500193768792262),(1270,14020088499304699232315),(1273,1153024870982164640),(1275,1153054011597389969),(1279,742798178566701107933872422941),(1283,1085482421980717152),(1284,140754200232151),(1285,77379443782593024921575520),(1286,954847243641978908),(1288,136905372639385),(1290,5192923331760982463072209833967816),(1294,135252212498490),(1299,1126018118638256230),(1301,1490998),(1302,314474552489414261885261553689),(1305,990910679572709445),(1307,936841641494454412),(1312,314474552637028746872188534829),(1313,812122821726079750340384202820),(1314,114856365416451480232886332),(1315,1409068),(1317,1697925786243924028),(1318,1153060609606901933),(1319,2039934),(1320,1153024870512271505),(1321,14362935495),(1322,13490266257),(1326,1474612),(1328,38387564200851426981093421),(1329,93091900251237576618647572),(1332,20771662155537440301522509057554415676),(1334,7416487432919978786868),(1341,99136086609449551411879961),(1343,1153060605579862185),(1344,309519165960682791220285775897),(1347,2535603285634585296712882928779284),(1349,1032479775680835256241600561188),(1353,2231322579063310946032723608133657),(1354,15237848374478862467139),(1355,1153024870512328767),(1357,140750039130265),(1361,107599010140682713744089156),(1363,9445732885816805687392),(1365,812119194395164532798566768648),(1366,2292174757820739162940200003551238),(1367,107598567364772951415431204),(1368,12617949205),(1369,126035128849273409461657641),(1370,1736788),(1372,138001327235220),(1373,74356870911575531713667208),(1375,12544200349672429494291),(1376,100065759666229),(1378,17181909207),(1380,2031736),(1382,10200997929),(1384,2576128492272046993798200480104454),(1385,139104395952301),(1388,12544222867120810532893),(1390,108203214796076295335501894),(1395,38388006990259342935556143),(1396,9335043410323580330124),(1397,13245334264205453803579),(1398,267426182052135883570458206230),(1399,990910129817165977),(1400,940942028866989159237881798692),(1401,2292167331389503088786219503059017),(1402,15200585546629831491620),(1403,1153060059783069782),(1405,462800802524104501441175937416931626360838),(1407,37782916638933249178353690),(1409,127244054709420437833064516),(1414,118210050842777),(1416,13245271208312978186285),(1421,103065612032041606598361113),(1422,9224480051020600803506),(1423,93089465064845414636953620),(1424,9298136362446528184406),(1425,1139527266642329749),(1426,1153058407294640230),(1431,106389051190801168848887833),(1432,16845856894),(1433,139652339499127),(1440,16577429685),(1441,12544817345020604096532),(1442,824254399589310608),(1443,106389051217824416216113181),(1444,619027450555939875048347926685),(1445,117659958976631),(1446,963853891261964377),(1447,106389641527145573267013661),(1448,8458014897930269614547881758629894),(1449,1026913077574344741),(1450,855784545655709849),(1451,14811038588914364519153670),(1452,3088741),(1453,309521584181328966144806576173),(1454,1711436585125765165),(1455,3449141),(1456,13134590743870720876589),(1457,100066833408053),(1458,1153060609606910133),(1459,9482450709936640147609),(1460,9445872513899808071776),(1461,262470491963644302907209203716),(1462,16980517093),(1463,3416405),(1464,3481957),(1465,11400574281844173340708),(1466,32702359268957250212457692545293912996525304233988),(1467,68626385208281710666014948444579971145),(1468,7379521872338403115080),(1469,1638472),(1470,3383655),(1471,12396865092260781981768),(1472,96768365895825),(1473,92918463922200),(1474,117110136520857),(1475,117110270763161),(1476,1153058410315030681),(1477,3416445),(1478,3121461),(1479,2474709017822220544144454808125460),(1480,2089209),(1481,16175112236),(1482,1153022121733259408),(1483,11812544551),(1484,1153060605378560153),(1485,106390084249006641569333277),(1486,1841997538375368710),(1487,13208332683067693391913),(1488,117110606307481),(1489,9335178538109248176301),(1490,959370086871089309),(1491,12618144956902162473030),(1492,1711436583582261277),(1493,12580949703387970306068),(1494,1153054008375959705),(1495,309521886412716319656584380466),(1496,9076798001594171441305),(1497,3547445),(1498,14093884496544566927422),(1499,954846692007223385),(1500,279804977834523939713377796104),(1501,7221379652282700511306904238661652),(1502,9445579742536606613655),(1503,9335178530960543547549),(1504,860288145954250905),(1505,106390158035981836828803097),(1506,999917878962077875),(1507,1616858794599186520),(1508,113945612425733335698653222),(1509,3449209),(1510,14093884496543493054526),(1511,12617965749),(1512,1139548160853246157),(1513,3383679),(1514,7969754636150751019153),(1515,9187469459386929455252),(1516,16711876823),(1517,14161453204),(1518,16980025492),(1519,139102516584601),(1520,16711876791),(1521,16980074677),(1522,139100771770549),(1523,4686035998007800537113),(1524,3121521),(1525,99516339626008),(1526,135253218680934),(1527,99516339626068),(1528,2535603290470288584192343247396889),(1529,309521885637935054162676383776),(1530,1153060605378035812),(1531,9445872513898264363165),(1532,972894631594459205),(1533,1139548708729856096),(1534,309521885305853122939820679193),(1535,17181909171),(1536,8377170021391626054010497508630629),(1537,262470491963644309505084358662),(1538,1720444882952609847),(1539,106390084249003342833516576),(1540,140754200223957),(1541,1112506218566819993),(1542,2576168112700238546999185020272672),(1543,1148536116775272544),(1544,140754200232119),(1545,1153054011731607721),(1546,977365239832690760),(1547,1157524068603199540),(1548,7933059319032997683348),(1549,132503030735001),(1550,2292162375397847256624197068423197),(1551,107598567364772951415431209),(1552,8117540287062857916569),(1553,129757741752521),(1554,1523770),(1555,3449189),(1556,20771662145633012813227876524625338397),(1557,977391630326628436),(1558,16980582616),(1559,139104932995288),(1560,140754200109209),(1561,1532085),(1562,846776245948989464),(1563,54503702640835042062978554688285376516),(1564,1376296),(1565,3088725),(1566,1482810),(1567,2474709017822220544142805876269106),(1568,9445872513899338105005),(1569,97318121373740),(1570,1711436585125765173),(1571,95119098560648),(1572,1966192),(1573,11879653488),(1574,102763159216205215224274964),(1575,65289373781070560779034777),(1576,114852565098906732856778781),(1577,1153025970023932057),(1578,279805582444985181619504750612),(1579,2576175541247943418765349703090221),(1580,16577388646),(1581,4103509998749566693001990584835884055947100166),(1582,38388007003775090223915053),(1583,16980025522),(1584,2535600817613114921330769142325289),(1585,1135009364772757533),(1586,34155881083312061513310249),(1587,3416421),(1588,279807698323495990643430916169),(1589,12483289211),(1590,139104932667545),(1591,2576145827663652890332513010057222),(1592,113945870599076777038479420),(1593,95668787273831),(1594,824256599149453414),(1595,100617059377302),(1596,13872496543862459375689),(1597,8892303531561588949088),(1598,2576128492272047016320048250077190),(1599,309517654065484471737709207577),(1600,972870438513442961),(1601,16712081623),(1602,124826203092707527279206455),(1603,2109620692288900978903601092263956),(1604,15053020599040051159106),(1605,118760746066073),(1606,139104932995255),(1607,11812544521),(1608,37178933551661625973080100),(1609,13134626772667739963428),(1610,107598235323386772274618404),(1611,1245208),(1612,309521886043803961129003819081),(1613,29017319088586640263872516),(1614,38387453524891685003911241),(1615,67405731857687003958321292),(1616,129359674893746038485884964),(1617,29319919505400516405796893),(1618,14020097521898190503981),(1619,117110136520861),(1620,1873563973359304792),(1621,102816619503718),(1622,139100369076397),(1623,1032473428561996332260836057124),(1624,111225787599528249327460393),(1625,1085478022726099097),(1626,15237582615369187237914),(1627,1711436585126076507),(1628,120960574963860),(1629,16712081624),(1631,1085463728806232166),(1632,7969961829224420925593),(1633,1153025970359607465),(1634,140204713124056),(1636,135252481073302),(1637,14093884491596093177915),(1638,100617462063252),(1639,38388006945223344514359351),(1640,14497259613),(1641,1153060609606721693),(1642,14093884482798926413883),(1644,1139528917520195737),(1645,12544222866021097381913),(1646,963870383936290869),(1647,140200014921878),(1648,34156213151735780800331821),(1649,1085478022457639065),(1650,140204444295321),(1651,119311441272952),(1652,111225861386506744800010320),(1653,860284297596444808),(1654,16174620808),(1655,12214804533),(1656,9076761955202617360536),(1657,3449173),(1658,2535603291981925496576195246571593),(1659,131403384955016),(1660,9150611980239077974053),(1661,94905362591999278646181930),(1662,103367511432038939215175702),(1663,9445557221239465230489),(1664,1711437685778645052),(1665,111225344855152483302244369),(1666,107599010140683813456879657),(1667,115457101755155197662519358),(1668,1139543209426624665),(1669,107598382910851810972770345),(1670,136905372541081),(1671,110512731136153),(1672,132504641413273),(1673,17181909046),(1675,1720444884026351671),(1676,1153060609606779061),(1677,107598567364772951415496749),(1678,12581165904211053658148),(1679,1697925787183579196),(1680,309521886523486867637536489532),(1681,1153025969554137233),(1682,1126003273486491802),(1683,3383639),(1684,4685981958111746170921),(1685,16712122609),(1686,103367843486943064869093398),(1687,103366958029716727928602697),(1688,38388006927212796845662253),(1689,1693419987928932440),(1690,2080894),(1691,16980598910),(1692,12544740816812287483957),(1693,968378385771675801),(1694,2109620692289602067779389063725076),(1695,102762421346446116274118676),(1696,12544240881519320178708),(1697,842273747444670617),(1698,2190757759251544668352068463411268),(1699,102762421346442267177754644),(1700,102762421346442267177951261),(1702,107598567396306945705582628),(1703,139104933036248),(1704,11437553315291882373142),(1705,16980582646),(1706,13134568225872584286281),(1707,107900466539568310081847304),(1708,139104933036273),(1709,12544457057050414456914),(1710,1153060606855192764),(1711,16980599033),(1712,299617156803705809000379121700),(1713,19042278908019373257129990),(1714,1153058410314932377),(1715,139104932823227),(1716,4612095894377694986260),(1717,959370086871089305),(1718,1139527815861256345),(1719,108203325499060384929980486),(1720,108203546837467422882717769),(1721,1031443625975128242),(1722,106389051208817216625811481),(1723,945881095376874730880709836847),(1724,55313042265356193239851081),(1725,13208332683068834390054),(1726,309519165960714326864380264496),(1727,309521886228293921512698118192),(1728,15532644956004581916740),(1729,16846364913),(1730,12433402761948549922820),(1731,14056833363716612964372),(1732,2535603290470436162648534027829268),(1734,12544339963460102823956),(1735,102763306790159455309414420),(1736,7969898772232433639577),(1737,594275903767849269054329856054),(1738,128654404575399),(1739,9445723872020011360352),(1740,309517654655852345188011106340),(1741,1130507972357013670),(1742,1603340847951945795),(1743,124826276785104381853261853),(1744,1085478021920243808),(1745,972894630655205524),(1746,564565947767651419570452988041),(1747,1711436584052023349),(1748,1135007171857055797),(1749,37783433305408145155653652),(1750,277330608654923735874344075280),(1751,13134568225872584024105),(1752,990910129817329812),(1753,9335025395928627650713),(1754,14020097521897922068509),(1756,77380144776890474421862496),(1757,262473817026188621641226010630),(1758,103366957998189880329822233),(1759,17181909175),(1760,139652339515511),(1761,9445872493556493942880),(1762,3088753),(1763,905320293467472025),(1764,207996898847158477818741964804),(1765,9445818463005349118048),(1766,13872496541113680330839),(1767,120960776315028),(1768,140754199715936),(1769,14093884498194169839678),(1770,103367511445551387431854150),(1771,11363757331797655191572),(1772,905320293467472017),(1773,1085478022457639057),(1774,102816485154844),(1775,17249017982),(1776,8032705742153564118512365650313222),(1777,1153058410315047008),(1778,995414278663643334),(1779,1153058407226867766),(1780,10200981545),(1781,103367511405016791560798230),(1782,140754200223840),(1783,111225344855152483302449200),(1784,100615582834774),(1785,777463219122592087540249108499),(1786,1139539913710731452),(1787,103370499912665271219429398),(1788,972861642219094112),(1789,14093884494344469831742),(1790,14093884494344469569567),(1791,111225861386506195044180016),(1792,12544222869320035377172),(1793,13134590746069945851940),(1794,812120101421584147895967424520),(1795,103365905481791),(1796,32519671564290554878401720823532250727829821587462),(1797,16712081591),(1798,140754200109152),(1799,9445818433866948649056),(1800,14610330273066020192322),(1801,1126003273486491818),(1802,7971868421699069449160649796501540),(1803,110512261242976),(1804,14093884494345543311407),(1805,20771662138204163540961468759979401222),(1806,1860053724232704050),(1807,7727912532637671866965966688362585),(1808,12148170806),(1809,1157564204535758900),(1810,761192459732680849),(1811,14094172729670101770343),(1812,16980041909),(1813,1032556847395154903053548322901),(1814,140754200232062),(1815,2535603294400404379149354473578525),(1816,103366375415956),(1817,17249050750),(1818,106390158035981287140532256),(1819,15237830327094399754299),(1820,106389641527147773028442129),(1821,13134568226422339739683),(1822,14462819345579271913478),(1823,819754096349077556),(1824,37782916774040687840886804),(1826,16980418672),(1827,139104126632036),(1828,819740896840089625),(1829,945860546884928576610397478974),(1830,1121528810984251552),(1831,115457101795693092269727831),(1832,1531274456747122755),(1833,13208364209366676987945),(1834,14020088513050473832525),(1835,529902416081260367648156778536),(1836,115457101795695841719967806),(1837,954873080286224409),(1838,12544348970109601751108),(1839,17248952416),(1840,139105067114709),(1841,402943173672859391269022351191967659212808),(1842,1032473428561955796012945801221),(1843,10201538601),(1844,7822239172075402272789),(1845,30529029805961730265759748),(1846,20771662155537440301522509057554456636),(1847,13134568228071808999492),(1848,567644824232700796430320122344783795740676),(1849,14462751817976563679278),(1850,13134563722822712401961),(1851,105015642693728),(1852,309521886228302930912586891324),(1853,37782178872757490272149529),(1854,20771662145633012960815346511126167597),(1855,102763306790157805840179220),(1856,12148170810),(1857,12617949242),(1858,14093884496544902397999),(1859,106390084321065884673318929),(1860,12544200349122673451028),(1861,1108016362499154022),(1862,309521886043776930733535469588),(1863,16711868617),(1864,309521885785355860172880551948),(1865,309521886228275893918706802729),(1866,1032474637598514425730978979908),(1867,14093884496544365551703),(1868,14056991003448674074683),(1869,107599010100150317097525289),(1870,1153054007906115744),(1871,309521886228262385869476298788),(1872,309521885896220999688657412137),(1873,7896017178007041646644),(1874,108207678930658481849253958),(1875,309521886228302930912586727472),(1876,314474553079809162984064254000),(1877,2211032737889233837254991509766148),(1878,102763306790159455309299732),(1879,9261373532570816012486),(1881,968391031362732127),(1882,7221379654700699738004498948890644),(1883,881516071130456509336536031252),(1884,519972560441794387891505622361117085007878),(1885,68916889258320926755881160),(1886,7951650389209365051915210374381574),(1887,309521886523486864888958820437),(1888,309519166034501308108228821040),(1890,68916889258322026468835528),(1891,17249017968),(1892,1135009372893569078),(1893,59152755433118627688743013153593409540),(1894,7859258841836089974932),(1895,15053106174029839482925),(1896,1153054011731583152),(1897,1711436585461309485),(1898,1026920782679572580),(1899,14295670941),(1900,9335020892327456989362),(1901,255046176864330879080394727460),(1902,2190757759251544686370865824809028),(1903,2810197),(1905,519972560543223766163619605086582148825094),(1906,1153024870042566801),(1907,2292174755704602402217194485432326),(1908,14056991003448674394150),(1909,106390158035981836896362576),(1910,1153060607526346940),(1911,111225344864159682825420845),(1912,111225344864155832655675433),(1913,38387564223370526038818852),(1914,2535603290470768222057908778074148),(1915,14093884494345342271579),(1916,63477776521382655778766344296101273688),(1917,12544200349672429264915),(1918,1126015367845945446),(1919,140754468831419),(1920,309516143387856812470385877033),(1921,990910679707459780),(1922,13872496543863264682057),(1923,107599010140684363212816420),(1924,74356907868128918665347224),(1925,125359158362309),(1926,106389641527148872540430368),(1927,7969952806079697199254),(1928,12282405037),(1929,972894630655205529),(1930,37783396461468940426248280),(1931,100066832850969),(1932,13208440776058035019846),(1933,119989097704049228950732823),(1934,7933005275837469237385),(1935,125357748953229),(1936,963870387895713817),(1937,309521886228262383120697229360),(1938,16711868629),(1939,106390084249006641569308697),(1940,111225861386506744732852297),(1941,100067639099417),(1942,14093884498192760496190),(1943,136905708183753),(1944,7969961824275611721824),(1946,1711436585126092892),(1947,940942028867007175288410570820),(1948,2535581007550171788191001263603741),(1950,12214804521),(1951,118210989776998),(1952,140204444393625),(1953,140754200223897),(1954,314474553079800153035560886345),(1955,63477776672428870512534530815850905687),(1956,819738698622246936),(1957,7896161293195117494297),(1958,15533189884961551458386),(1959,38388006967746293205270566),(1960,314473646385435442063948152894),(1961,136903761911904),(1962,9298276037813899034733),(1963,12148162717),(1964,1153024320756621408),(1965,77380144785897670455730272),(1966,1693419987123494985),(1967,13909417055807807012958),(1969,13577312604388730216457),(1970,11678261344),(1971,309521886228262389717431394345),(1972,119989614136321549866778630),(1973,108203214755541699262816303),(1974,8154447287659701805158),(1975,972864940955304072),(1976,7969817686545936883848),(1977,16712081510),(1978,968391031162069145),(1979,106389641527148872808988745),(1980,1338767792904755858476653420265476),(1981,7221379650771543236786418746949652),(1982,954846692007116855),(1983,777463219196379063835288641562),(1984,85770296369245),(1985,1139543212849496233),(1987,309521885637935051961773850653),(1988,954846687443263509),(1989,12544348967910376710169),(1990,12618536781614682906631),(1991,14056991010046750736446),(1993,8117526769666905841817),(1994,9150611997834485768276),(1995,136351656091689),(1996,1026920777309823001),(1997,93394131737694472273100836),(1998,107599010140682712871411717),(2000,279807698323486981245152862244),(2001,102762421292397422382063641),(2002,139104932954299),(2003,8117414157133011845148),(2004,100067236438119),(2005,4868365157371948305787367806173281),(2006,13134590746619634556964),(2007,139100771754132),(2008,38388006967746293205008432),(2009,1393962652311525052474366037397012203276894229),(2010,1153025970829336672),(2011,13134644792563942072356),(2012,117108257234972),(2013,2150123604822501335320604474130436),(2014,1139514072100053088),(2015,954863188640956441),(2016,1153025969554194590),(2017,12147990681),(2018,59157542131308132142980326755477463046),(2019,12147957788),(2020,7221379649562506696173298448048133),(2021,141303955292272),(2022,7859218291844841676948),(2023,14093884482798926389303),(2024,1022576860013924954645904154646),(2025,1121499123365027936),(2026,106389641527148872540069905),(2027,136899466346592),(2028,13872496543862660800585),(2029,1085470876571607136),(2031,7379490355938111717520),(2032,1085471975613341792),(2033,309521886523486867637536563285),(2035,117110606307485),(2038,12148121748),(2039,117110136283160),(2040,954855485616857113),(2041,139103053717532),(2042,139100368306200),(2043,13134617770966043172905),(2044,107598567396306946577735716),(2046,11274723353),(2047,9187586551325960511590),(2048,136904567349460),(2049,139102516584472),(2050,7379269648765816676439),(2052,141303955308640),(2056,1108016363505762406),(2058,103366241001496),(2060,1080989268317249641),(2062,103367843595034403728433174),(2063,9298113878530835587125),(2064,990910679573102613),(2067,905319193217540233),(2068,963886881912397913),(2069,118211795673241),(2070,1153060608666984621),(2072,13872496543862459400233),(2073,38388006895679902000193565),(2078,117656267792479),(2079,8006850782430895980628),(2080,136903761535060),(2081,846776247694598228),(2082,14056963984599689240664),(2084,309521886523486862689130184764),(2085,9372067521007771959420),(2086,972895731106373785),(2087,972895729294401689),(2088,12987449133546133454880),(2089,1139532212229275676),(2090,7969961814379671527572),(2091,13134644787066249257001),(2092,846786653651262990050518360095),(2095,972895729764196505),(2097,124826276857169123925016614),(2098,1117009262330716247),(2099,107598862521694126921556004),(2100,13135108667724278554660),(2101,9335178522163913654445),(2102,1153060607593250874),(2105,116556353511513),(2106,15238145581817094758450),(2107,106390158108042179981795401),(2108,9187505485984119988377),(2109,38387564200851425169113133),(2110,103366240968732),(2111,102765631458217310636646482),(2113,20771479613851007510316186828466847764),(2115,124826092412243085223149587),(2116,886400735498763035597200678959),(2117,1603406818917769252),(2118,139100503318701),(2119,16980025402),(2120,2535603288354815978322932367990820),(2121,12147179564),(2122,126037194830559324255322173),(2123,9298280541958181978152),(2124,12544330956260780974100),(2125,13134568225872583958569),(2126,16980516964),(2130,12618036868861838139465),(2131,13872496543862660702281),(2132,38387896323316145659248702),(2133,12214247465),(2134,855784546461098086),(2139,12482682931),(2140,103366241001556),(2141,117110136283164),(2142,7261417110544425563686476643295270),(2143,9187564033875498418216),(2144,13208620927740382339173),(2145,12215189529),(2150,14020097521898996146236),(2151,8634067138275356352716),(2152,9187442419645075996824),(2153,9445872513898264363104),(2154,968378385771700377),(2155,57430839444748549134696472),(2158,131403183644839),(2159,855784546662424678),(2160,31133566520765790011596820),(2161,703179261901438377002587602964),(2162,13577744952702140252264),(2163,17181909118),(2165,940942028867007175288410570788),(2166,1062178246073909862077512613893),(2167,107599010095646715792498733),(2168,309519165702428374188352053273),(2170,136903762026592),(2172,1135037413527871660),(2174,1080994217999425708),(2175,69956870540146216128191507422349918228),(2176,107901315382563765589041225),(2178,107599010176718108034105380),(2179,9445877012551163289703),(2182,1711436585059000412),(2183,14020088508101261893661),(2187,309521886043736398336889167897),(2188,75868839964450594655633556),(2189,117659824758903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf622c1c6b5161d 0x2c621ecc38b1a1e 0x31222c1cb130b06 0x188669a85a320c6) (w 0x1ab63a6877712c2 0x1ab43278e45086d 0x24443b985c50f5e 0xa345b3877503c2)) (q (w 0x274c26b82e11a1e 0x3dd43f546ad9a22 0x2f041c747eb84ca 0x280e1ec810710c3) (w 0x1dd403987eb0a51 0x1ebc3568a03051a 0x2cb2294c77305c2 0x20942c18d41121e))) (q (q (w 0x25844b18b7d16de 0x1ebc3a684370eee 0x44431280a3134e 0xe1c07081e10412) (w 0xb843d787f116ce 0x1fd4286810709ae 0x200428c85231cbe 0x41c1ec88610a52)) (q (w 0xf662928ac8820f 0x41c16e87651591 0x1fc4109410785c2 0x41c07081090a53) (w 0x11ac1c38b80820f 0x35e44004107820e 0xe1e5b3820c8213 0x5ec6408b450225)))) (q (q (q (w 0xe403989108c4b 0x5ec1708df1022e 0x1ab6083838703e2 0x1ddc72f869712c1) (w 0x1d3432a84e71af2 0xfc5bd86ad0f5e 0xe1c0f8817b022e 0x34c2304697820e)) (q (w 0x384081852888c3 0x7c431286970207 0x1182294c107070e 0x139c1e786550e9a) (w 0x33466f8d3488c3 0xe1c0f082e108c2 0x45a230c5290f5e 0x11840818cdf0ce6))) (q (q (w 0x7c4312817b05c2 0x40e2948107070e 0x1ca230c7d71221 0x2c62312c0e517aa) (w 0xf74294810308c2 0xe1c0f8817b0c4a 0x40e3d782e1020e 0x41c37a8be10b89)) (q (w 0x41c7638ac8820f 0x1fec56441078206 0x2b22083c103020e 0x41e0818107100e) (w 0x40c08387ef1591 0x1dd41b68d228207 0x2e0a083c10305c2 0x41c59e898301de))))) (q (q (q (q (w 0xc1c08243878f5e 0x34d42d19062820b 0x193c3ac877712c2 0x3dc426b8ac908c3) (w 0x38416c81e10412 0x41c3d787f10702 0xb66081810513e6 0x11ac1c384e308c1)) (q (w 0xb6467f839703c2 0x41408381030f5e 0xe1e8028d3485b3 0xb660818dbf05b1) (w 0x101a230cbc1072d 0xb5e07082d71a46 0x33fc3f8838116a9 0x14a6081810513e6))) (q (q (w 0x4140818c4b08c1 0x7c408182d688c3 0xb6423042d78a52 0x1ddc10e8cd485b3) (w 0xfc2918116843b 0xe41048b9488c3 0x82629481050206 0x2b7c58284a1164d)) (q (w 0x2b845e388248c4b 0x2ad432387590942 0x258485344a18c4a 0x2cb4580864f0046) (w 0x18942508b2915b6 0x7841cb828f134e 0x2f22011c7590146 0x1b4c85487770e5a)))) (q (q (q (w 0x436151810c8943 0x146401183810425 0x1ebc16c84610a4a 0x14a408189f3020e) (w 0x824088811709ae 0x127a011c10505ae 0x2f4c5b7855f1c96 0x18961048cec85b3)) (q (w 0x285a083c1071a69 0x12844b0896305b2 0x99432a874d214e 0x2ad445281c107be) (w 0x1dc42868d3b06a6 0x27cc18a82e12056 0x135c29481e10206 0x82408880a3022e))) (q (q (w 0x1d34312810505ae 0x24443d78655020e 0x8c48841c18046 0xd4c32784a085b3) (w 0xb644e98d3b15be 0x1ebc3a681070382 0x135c29481e105c2 0xb5c0828209022e)) (q (w 0x45c67381078c4a 0x41616b81050412 0x41c0828dbf1629 0x433a011c1030046) (w 0x107c20e84150b2a 0x17fc3258c948207 0x41e14d8b1e820b 0x4620e0c98519a9)))))) (q (q (q (q (q (w 0x3732104c1b30a32 0xfa216bc77320ca 0xdac5aa42d98536 0xfa63c28a8685c3) (w 0x283c50d86c31431 0xe9c1d48cc08943 0xa9c48245299222 0xbf439883028c4b)) (q (w 0x48c08e8c0285fb 0x16bc0e78d568607 0x2ec5d545af8c9a 0x1fc46ec467395b2) (w 0x30a234bc36b08d6 0x21446da46ad89ea 0x1a7c5f847758322 0x19ec31447af89be))) (q (q (w 0x3b4a3ebc7210e46 0xeb440b47eb9d32 0x21462728a2c904b 0x4332430c64b1a61) (w 0xe1414849059dd2 0x3d941cb429188d6 0x41c61243859cbe 0x12414f810c921f)) (q (w 0x14646fc410d8096 0x2214613804e93a7 0x43344b9897f12f2 0x18f46a9404f863e) (w 0x13642d186e493e7 0x15fc50a46e58902 0x1e6c2478a149407 0xac5b5448f8aee)))) (q (q (q (w 0xfcc303860508aa 0x375431a80d707e2 0x349c5be80d311a2 0x120424e88f511f6) (w 0x19641e781e50eba 0x3e9421f8faa8057 0x1b3c75340d39ace 0x43d43bc45778f0e)) (q (w 0x1e1437c88a28ef3 0x1e1e28d86ec8df3 0x3a1416583c1032d 0x228e2cf878f1c6a) (w 0x14543fe846f0be5 0x28562cd85a30afe 0x7aa46dc73d11b5 0x956318863504aa))) (q (q (w 0x1c0a50bc5011e05 0x1b4c78c861307c2 0x190c0fa4a2d8bfe 0x430416d464383c2) (w 0x20048694a49a15a 0x2be60418b56950f 0x2c0638287030492 0x1a5a585ce5f1b95)) (q (w 0x984337469783ea 0x384c155838d11fa 0xe360d1844e84c3 0xe42049c0930721) (w 0xe3672f8393071a 0xe622f7d0270bdd 0xa84843466f835a 0x1c1457c87028543))))) (q (q (q (q (w 0x3f64657896291fb 0x125c40e4af98cc2 0x1e644a484b2892f 0x252686987c30e82) (w 0x237a58cc8731041 0x2c7e88687ad0d3a 0x3f3259ec8010f85 0x2b745b54b458186)) (q (w 0x2d5632786d495bb 0x1c825b3cda11341 0xec3e84b8188ea 0x20046e147d18186) (w 0x2eae4f58db0972b 0x20042bf87990f7d 0x15946ba4bc18682 0x2f262e38702978f))) (q (q (w 0x275a5eac1f31b8d 0x12342984307860e 0x275e7008b6a8a63 0x35742208c9f154d) (w 0x29725f0c58b0f86 0x325664b8c4b85e6 0x43d45648935018a 0x1e643cd8be1219e)) (q (w 0x6b4543880b1316 0x202e2c581331002 0x334a4c5c1d70c35 0x162c4d987c32232) (w 0x327e20f86c497c3 0x254c25d8ae90a61 0x14c62c5843b0882 0x82a4a9c3a90971)))) (q (q (q (w 0x3145f04caf83e6 0x331e3ff8cbd94ba 0x335e27d84f913f5 0x124265ec7fb1979) (w 0x2e9452e44918b16 0x277a248c3470922 0x124406280c101ee 0x12461ef8347197a)) (q (w 0x336452b808114cd 0x29c407a89df0046 0x12447f38a7514de 0x1e5c1ef8cc7197a) (w 0x2efa040c3471016 0x10f429884b90e82 0x56c4b88e2500ae 0x2ba40d380c10046))) (q (q (w 0x10f61a3858b19b2 0xabc2b08ac113f5 0x14c62678ac88923 0x27ea21ec3df087a) (w 0x25c615780f70cfe 0x384c04482590529 0x9661a3879d1a86 0xeac03a893f0d75)) (q (w 0x38646fe862d03fa 0x288c3bb896117a6 0x28c412c86671306 0x13e45b18a39147e) (w 0x2f843ff8ac905e2 0x25c466c8ae90182 0x162c1ef843d01ee 0x23c1578797068e))))))) (q (q (q (q (q (q (w 0x1fec6af8cd283fb 0x202c04081fd04b3 0xaac5a44081868e 0x2ad20fec26106c2) (w 0x3bdc46c40818102 0x986344869b0572 0x11645ce835d1d71 0x98467487050106)) (q (w 0x1b4c1e888c9118a 0x27bc0388ff08107 0x36cc39e8d4e84c3 0x69402b435d8a3e) (w 0x2b845748c2b077e 0x2ad4060858b0102 0x2e5202bcab506ba 0x276c51f834701ea))) (q (q (w 0x30bc0388cc51472 0x259c53e435d8a36 0xd744f48a2905ca 0x25c21aecac9055e) (w 0x15c1ae81ff04b2 0x32f202bcab50102 0x334a12cc51b068e 0x5a46a78c170e76)) (q (w 0x42e20b4c7ab04b2 0x5a45388259868e 0x297202bcab500ae 0x24fc5d241698922) (w 0xb9c52e435d818a 0x2efa1dfc05704b2 0x34da21ec7ff193e 0x312421e8c9701ea)))) (q (q (q (w 0x10f64d987ff0182 0x262a248c7411971 0x9dc681462d8cb6 0x386447784450d37) (w 0x2f4c47084c11bfa 0x1ddc4b089691a4e 0x1e4432d84e30b46 0x388c5358a5914ce)) (q (w 0x7d44b8480ba236 0xeac7c98a2b0b1a 0x258c633862d16c2 0x2a1249fc7730b16) (w 0x135c2718b4d0a52 0x36c432d893f0eee 0x69435d45298b16 0xbcc69989f50a3a))) (q (q (w 0x7d451a41a589c6 0xfe447782f12022 0x6944b08d2717a6 0x2c3c3c884e30b46) (w 0x14a45968a891542 0x36c488d87971016 0x384c51541a58b16 0x1d1423f873d034a)) (q (w 0x19f433d86831972 0x31242c58491177e 0x10f42488bbf0d8a 0x291c3ff83bf1366) (w 0x15c55a858b0102 0x2ad45ca8259082a 0x3140608c94834b 0x162c0d28bf70922))))) (q (q (q (q (w 0x28a202bc057156a 0x2dea062ca7d0046 0x15e1a3808100ae 0x258c5d98c6703bd) (w 0x3eec0a1408192da 0x72435082310287 0x2dc48338d5503b2 0x129447f88fb10ba)) (q (w 0x12720d2c3b109e6 0x3eea0efc4830aae 0xc743c88f7f0546 0x9663768b3a8463) (w 0x19841d88e510ae9 0xefe350868d16de 0x277a12bc2572111 0x120c5b543f98c56))) (q (q (w 0x153c24e443d890a 0x14a629a85d68923 0x174229ac59f1ded 0x176229bc53b0a6e) (w 0x3dd451845298a52 0x19843e3453b8046 0x1136061844c8aaf 0x15d64f7850113e1)) (q (w 0x34ba2e8ca030005 0x349c243881d0a7a 0xe3c0b9812e890f 0xd8469281fd0a8e) (w 0x1af41428c410556 0x2edc76c8b4c82e7 0x1074097453d8556 0x34944d281fd01ce)))) (q (q (q (w 0x4be1b082ab0f3a 0x2df409786210b05 0x3ef429e877712c2 0x32ac4048ac9086e) (w 0xeb40f085970ff6 0xd84155879d1a4a 0x10de4d287ff0046 0x27c229ec2f313d1)) (q (w 0x232c29e810905e6 0x104c53a41098ffe 0x16440978c230212 0x106421086ab1bea) (w 0xeb421b81731b2a 0x384c69281fd1592 0x32ac3ce87fb17ca 0x8c15589a506c2))) (q (q (w 0x34d2084cfbd0b2e 0x2314708412f8b2e 0xe641b887f082e7 0xedc5ba41fd8726) (w 0x353a1d6c5ff0762 0x291a209c7630a16 0x2c640f54421868a 0x14f6403866e886f)) (q (w 0xe4a2a3c8070ef1 0x160e1a081b31002 0xe422cbce21057d 0x7f40bd836f04fe) (w 0x175e26c849c83fb 0x2082310c1bb1c79 0x3a14478462b918a 0x40b4523466f8596)))))) (q (q (q (q (q (w 0x291a355c6830d2a 0x161c5e8432f865e 0xa2e1458a468d7b 0x25e23cbc6911bdd) (w 0x33d43d687331606 0x1f1e1d887850d22 0x1eb2404c0711e55 0x179c523480b8aba)) (q (w 0xf3c1018ba68bcf 0x3a14165883a8407 0x23c63b884ca9197 0x24fe14f835519f5) (w 0x2f4c2a88ef9196d 0x24744b18b8b12c2 0x22c41af496792d6 0x95c0b6879111be))) (q (q (w 0x341c7e888ef0a6a 0x2f4c5be86d30bfe 0x6842fd435f8b46 0x26962d290589163) (w 0x37ba501c6671fb1 0x29ae3338a031b8a 0x29c63a590451949 0x31640fa884f0df5)) (q (w 0x181433c46fb9322 0x213e34c87048cf3 0x31fa2c2c5851325 0x2fa44274a758652) (w 0x325a544c669221e 0xcf480a4ae99ba2 0x2c0c2c98ae89607 0xe6414290c295d3)))) (q (q (q (w 0x2ba619e880d15d2 0x163e20a841d0b1d 0xb1c081c4ad0205 0x2d2687a87809607) (w 0xcf45748fe71606 0x3fb4256878095d3 0xcf40a682c69607 0x17ac5a0877c829b)) (q (w 0x2ba4581814d0b26 0x42e4081414d867a 0x201c2c78493058e 0x3d1a081c33d029a) (w 0x1c44f4414d89b2 0x17c44fc85938026 0x2f48764ae993ea 0x204c03b807b03aa))) (q (q (w 0x38641518aff032e 0x23c4f2898f06aa 0x40045744077864a 0x135c5a1407b93de) (w 0x1d8c2498f890efe 0x25e467986c313e2 0x15743c283270f62 0x27d469f88d483ab)) (q (w 0x27c44bc8cf303aa 0x3e2419386c30f62 0x7562ae84930f0a 0x20144fc8f4d07fd) (w 0x1b0c18d8c251212 0x1ec4f884d90902 0x124c0ea89d915d2 0x40044f8407b8aba))))) (q (q (q (q (w 0x30cc61283210d86 0x4f45cd477f8926 0x136424086c30b46 0x3a3c679891d13e2) (w 0x1eb44f4897912fa 0x15743c286910026 0x100418a86c2827b 0x1e043b1852b13e2)) (q (w 0x20147b98d2b1c16 0x2ac44ef48138926 0xc54679807b1b1e 0x136424086c307fe) (w 0x4c3bf89f49213 0x3a3c5f589e913b2 0x27c403d89df058e 0x4f44fa407b9212))) (q (q (w 0x1ec19f89d90efe 0x1bec03b89e0827b 0x3d1455f88a3180e 0x1e144c784ed08be) (w 0xa6c34c891d0aba 0x309446a808f1bfa 0x27641a18331148e 0x33cc09e8a5d03aa)) (q (w 0x25e44be887f17a6 0x1ec18a87b112e6 0x15743c2890913e2 0x1dc40989f880ef) (w 0x2440348fa880ef 0x1c84768807b88f2 0x1be209ec6cd0123 0x157457141d58d22)))) (q (q (q (w 0x1c4571434395aa 0x201c7e58b3f1306 0x1b2c0118dbf1722 0x1bee61880708df3) (w 0x3bc3bfc52b0f01 0x204e24986fb097a 0x314a451cb971af5 0x286435287210c52)) (q (w 0x441c65183c700f6 0x228c59584af14ba 0xf3c852890711ba 0x2b8c2d187c50df2) (w 0x204c4fe84930df6 0x13947c343c7851e 0x1a963c281910b46 0x2902451c46f1b2d))) (q (q (w 0xb1246ac355063e 0x17da188cc250622 0x26cc485490989ae 0x2c9c3ff8bf495d3) (w 0x218c0cc4b039656 0x3d7c3bb415782ae 0x218e23788b08333 0x1c0a458c74d1add)) (q (w 0x278a125c70d0496 0xca45594b419866 0x299c66e8b149687 0xa46148869696eb) (w 0x196c5578b59214d 0x2d662358390955f 0x6da084c3330211 0x26fa5cac06900de)))))))) (q (q (q (q (q (q (q (w 0x7bc29f49bf8d2a 0x2e6e13a8eee8a7f 0x9ea0b9c17307a9 0x3844381870508ca) (w 0x20c46488c51116 0x3c64457853507a2 0x25a45be8bd311c2 0x17fc369875712c2)) (q (w 0x34641fa85908107 0x2a865818aa09117 0x2972581c17b072d 0x1da469a4bbf8682) (w 0x2f464d98b268ed3 0x291a48fc519123d 0x2f860d9816f82de 0x237a2dac5b51a69))) (q (q (w 0x37624180dd109a 0x2972426cfbb0609 0x1e3472c4be59e1e 0x2fd627c8f7697d3) (w 0x1d2c369864f0331 0x2054738812497ef 0x21540068135013a 0xb2c2e988211172)) (q (w 0x232c700849117ea 0x32d45b7891d0782 0x25844b1896b17a6 0x1d2c0cc87770dae) (w 0x120c2cf878f081e 0x28c45868a22801b 0x40ac51841258046 0x28ac09ac023145e)))) (q (q (q (w 0xbc44ad82e7081f 0x291a45cc4ef09c6 0xc1c5cc423f847e 0x256e0118a2a860f) (w 0x2e6658a87fb060d 0x2fd6037819f1351 0x1ad2575caeb0d69 0x1a7421e4b119622)) (q (w 0xa6c628881d0d16 0x72c0ed808f0f16 0x10f6679897911ea 0x1d946a48d6515bd) (w 0x305e4038780980f 0x30ae59a8c238a4a 0x136459b872b0039 0x2a6c5898a4701a6))) (q (q (w 0x2ecc0838c25161a 0x124c0998c0711fe 0x18246158b350176 0x1cae0118a3903a2) (w 0x2c4c5d98b0d121d 0xc9c6da86c312fe 0x7443958fcb07f6 0x28e461580bb166a)) (q (w 0x96c1fd472b8046 0x1cac5e843fb9f96 0x10f43068c508e57 0x2cdc612878b087b) (w 0x75c52383451536 0x28e40fe8315057a 0x272447f8bb305c6 0x2ce414c80bb1586))))) (q (q (q (q (w 0x1e020fec9b3164e 0x2cd456c8d49182a 0xd164d98b271856 0xd14679897903f9) (w 0x97c8528ade83fb 0x168c7a18b131862 0x23d46938f431626 0x2b647a18b12868b)) (q (w 0x30ac59a81fd068a 0x2b7c6218d0e83fb 0x28e45938d4914c6 0x2ecc67982e31366) (w 0x3f2c1fd897f12f2 0x1cac546829903fa 0x7f605d8b351856 0x2ecc4bc843d020d))) (q (q (w 0x15ac25288ff19e6 0x26f452343458f16 0x10f63f88e0687f7 0x17da395c26b0c75) (w 0x31c4853490f8a1a 0x26f627986610762 0x342a51ccf11148d 0x2dbc633849f0e66)) (q (w 0xc545588eac964f 0x258c5b7855d18e2 0x332419680929673 0x291a5e8c36107ce) (w 0xa24523433d867a 0xa1e1438a468513 0xd42354c6a9148d 0x90c5234351844e)))) (q (q (q (w 0x9061208a468487 0x291a35fc6bf148d 0x89c14a405380a6 0xa161428a46852b) (w 0x1b121a7c34f148d 0x89c36446c5844e 0x1abe3578a468d93 0x16211ec23d148d)) (q (w 0x9f45234059844e 0x1460288a4684fb 0x291a603cc47148d 0x5245234c2b995a) (w 0x11b62368a468293 0x291a569cad3148d 0x25bc52345cf8b9e 0x30be74e8a4692df))) (q (q (w 0x291a406c80d148d 0x2e8c5234a7f94fe 0x31068468a469747 0x291a1a4c349148d) (w 0x89c86e4c479966 0x29161138a4498a7 0x291a638c22721f1 0x1e9c52349cf939e)) (q (w 0x14e629c8a468f4f 0x291a007c00f148d 0xcec523485790ae 0x29365268a468677) (w 0x291a63fccc3148d 0x2a6c5234c9f999a 0x25de11389769537 0x291a131c263148d)))))) (q (q (q (q (q (w 0x3d6452349cb9396 0x32b67e98a469947 0x15a659d06b148d 0x89c0694057844e) (w 0x32de11390fc81a7 0x291a113c2271291 0x10fc25941038206 0xec469e443b8876)) (q (w 0x201c5ff85a89293 0x29363cc8a4c948f 0x2782290c5211975 0x20746f58d7b05a6) (w 0x23d46938b7d16ee 0x12041d885ff093a 0xba44fe42d3879e 0x2ffe5668a2a96ef))) (q (q (w 0x2a4265cce4913b1 0x40f46064b7796ee 0x1e442b2875706aa 0xc71084d70a0a) (w 0x325c0c8893b1a6a 0x42e45d089930e8a 0x309419e81030b52 0x40e19a8493148e)) (q (w 0x353c3a184ad0581 0xd2c29c8ba315a6 0x14e63a18c2a895b 0x40c3fd8ad39a32) (w 0x18f406a8fd09747 0x3036608877d1456 0x303428d838704bd 0x168c2728bc3122e)))) (q (q (q (w 0x414c64b89110322 0x31245d1854d0b16 0x291c3fd8c09095a 0xd2c69a8ba10926) (w 0xeb2081cb910206 0x1fb469a43878772 0x2dec3e3890a895b 0x1d8c784850f0c46)) (q (w 0xc5f3855d1222 0x3b1c3f787fb1a6a 0xe941d383a909e2 0x40c52380c717de) (w 0x31e07782c902a6 0x3012272c7fb15c5 0x2f4c3b1851307ca 0x2ea46d589731222))) (q (q (w 0xe9c1d489930642 0x2ad469a87910006 0x1fbc3fd8beb192e 0x54c0518103148e) (w 0x16a2063d093018e 0x3a22063c0c71c42 0x31c3bd41039636 0x31c39f85a8818f)) (q (w 0x2f4c7138390818f 0x3eb4779892304da 0x311c8188c3887cb 0x1d3c27782d71892) (w 0x157c84c8b6f12c6 0x31c56480bf1326 0x83c0618ab50146 0xc8461e420f874a))))) (q (q (q (q (w 0x19241878c388b17 0x162c45245a98cc6 0x162e0638ac90ea2 0x22cc1cd8083029d) (w 0x105420e80c30b22 0x31241878d33017e 0xc1758c39188e 0x26cc48585a90b16)) (q (w 0x24442888cc11456 0x2ad44c984ef041e 0xf7c05180c3017e 0x2b241d283a70752) (w 0x3942041c153018e 0x2dea05fce1d11ea 0x2ac24f40838106 0x12c4785414f890a))) (q (q (w 0x12c63eb8396841f 0x263c4cf80231329 0x16a62878cba8b17 0x8423ebc0bb0689) (w 0x171c76d42119f52 0x1204852852507e2 0xec41e784c509b6 0x24ac46989231a4e)) (q (w 0x171e0e784c5820a 0x276a3f7cf9913e9 0xb9464b48a585ca 0x291e0638a5c922f) (w 0x2c5a58dcb891569 0x8c5424b899e86 0x80e27082029723 0x11f25d1c8051a25)))) (q (q (q (w 0x24425d4c3931836 0x31c7a1885f0b8e 0x43825f5cab516f6 0x28fc51485a31562) (w 0x1fb41a08beb1462 0x217c42d8ab51e86 0x2fac0368a5c97d7 0x2a82036cdd11746)) (q (w 0xecc0154aa18f56 0x20ec5ce81bb1912 0x2a846a880d901ae 0x18dc30386050db6) (w 0x234446e802f0c6a 0xf3c31c90a5120e 0x2c3c32c81e50b46 0x2b6c4e18abd146a))) (q (q (w 0x2ad4814806d165a 0x3d0c6e887ed0dea 0x28445d1885f0eb6 0x7634f801c8057) (w 0x28a451e8a0109da 0x29745a98ed505c6 0xd92017c2c9065a 0x1b65d4847d0526)) (q (w 0x2a6c4018ab5005e 0xac6e88ba3138e 0x19942ae8a68805f 0x28fc58d83b109da) (w 0xece3f6892115ca 0x157451484ed2121 0xecc1aa80f905c6 0x75c37a869f0f16))))))) (q (q (q (q (q (q (w 0x181e1718a3c8c0b 0xb8c5148d491401 0x3e44f6897919e6 0x13b43eb463586aa) (w 0x286c58d86378762 0x24844ea8acf15ca 0x181c302812d0c6a 0x37445d187ed0dea)) (q (w 0xc540178c250056 0x3e44818ad68c73 0x1a7c1d9835511aa 0x3e21d9c6f50f16) (w 0x28f459f85c706aa 0x216c1d98ae31712 0x29740638f4304be 0x2e8c3f686f50c72))) (q (q (w 0xbc612802b1ba2 0x3d0c58745c7862a 0xd5407c86398d86 0xc542e38b2d1656) (w 0x37445d187ed0dea 0x171e0178c250056 0x196618d831f148d 0x2cac1aa80f90c72)) (q (w 0xecc12f4639965a 0xece32c80c71e86 0x2b3c57286371435 0xd4c31a80f913aa) (w 0xa2c1cc8391034e 0x19641d98a5d0c0a 0x3dca1d9c7ed0dea 0x2cfc1aa80f90406)))) (q (q (q (w 0x8145718b89147a 0x30942e386390766 0x1bd46e8802b005e 0x20145d182c90fda) (w 0x24412f402b9a1a 0x34345d182c904d6 0x20143c08525051e 0x33dc048402f8056)) (q (w 0xbc1cb810f197e 0xa3c6868ba30592 0xac40287810a4a 0x10643148ed0805f) (w 0x844258803908f2 0x1494581817b051e 0x1e04147802f04be 0xb2401588051a1a))) (q (q (w 0x358a015c7ed1746 0x174c1658e850652 0x1e142d186c3179a 0xcb4036402f8aba) (w 0x3e34017891080db 0x25f46938bd3123a 0x1e142ae87ad12e6 0x3d0c3e08ab501de)) (q (w 0x1a0c5c9892109ae 0x14943bd88030c3e 0xac4028f730f02 0xac5b680030fda) (w 0x1fb4490904a8057 0x43e1748a2a81f3 0x43c0fdc1ff03f5 0xbbc7b98a5d0056))))) (q (q (q (q (w 0x28aa101c805158a 0xac64b42059c52 0xac1018c968767 0xac70588088407) (w 0xac3bf4419855e 0x10643fb8493100a 0x11e61018c388833 0x36fc20087630a55)) (q (w 0xd0423c87811ab2 0xac42f841914ba 0x100624983b3100a 0x41434181d704c5) (w 0x204c57b44199aaa 0x80c4028401147a 0x4f454944018766 0x168c5488ae30c96))) (q (q (w 0x2c5c1478dbf0df6 0xecc10180f9147a 0x3dcc2ff88051812 0xa209ec401156a) (w 0x1af403d84b1172a 0x360c6df851b19a6 0xac3f68781051e 0x30e4014cf73100a)) (q (w 0x80c200813d156a 0x28d4730862680f7 0x18743f7413d900a 0x12ac7238d2b0eca) (w 0xa409e86f50056 0xbbc52e420380f6 0x1f0c1a08c970803 0x201401582031c8e)))) (q (q (q (w 0x1ec014813d0dea 0x425a014c8050f02 0xa4705813d96ee 0xba451e40298056) (w 0x320c5488b17078e 0x201401589fd1c16 0xa455a80f91ee6 0x28d2014c07b213a)) (q (w 0x4f203dc02b0be2 0xac4858e0b16da 0x4f619f8e4c81f3 0x28f417281ad14ba) (w 0xac4fe8a911432 0x29741728a048407 0x12040578341068e 0x283c1a3853c815f))) (q (q (w 0x20141478d59015e 0x2ad428584d701f2 0xac0148c9721ea 0x2be01482031872) (w 0x1be451e4347991a 0x2bc1a383c7962e 0x80a057c0290a16 0x217c58b8a3d0df2)) (q (w 0x2be014850b015e 0x28641778e0f14b9 0x80e402802b13fa 0x325c1778e2914b9) (w 0x2ffa101c02b0406 0x2bc01482030056 0x80e0158b76815f 0x73c17489491509)))))) (q (q (q (q (q (w 0x2cc2ff8a5d018e 0x80c64b885f05de 0x43d455a850b0056 0x3e433280af0052) (w 0x32341e342039c16 0xd1e10180290a16 0x23d46938dbd04bd 0x2c5c54880b31a82)) (q (w 0x317c52e43c793fa 0xac2f8447983ae 0x350476f8dbc8957 0x2cc2558a311442) (w 0xd1c1e38c9710be 0x142c55a80af0406 0xa4402802b21ea 0x2be402878101f2))) (q (q (w 0x2dea07cc5eb1a31 0xa60148521015e 0xa2c65190b714b9 0x1eba057c805018e) (w 0x4b429e42038652 0xca435243478516 0x209c12787ca878f 0x239c36c868f10ca)) (q (w 0x109403c84691b5a 0x33cc5e38145094a 0x1ccc48c898510ba 0x25cc4bf89790b4e) (w 0x1b1c6b489bb156e 0x40c6da8bf3042a 0x15740c883290166 0x2f9c50744ab8f0a)))) (q (q (q (w 0x196405188e48963 0x271c19f8c250582 0x32ec28d8ab50b52 0x1cfc29080290f0a) (w 0x12c2160c8050ef6 0x40cc4ec44ab8956 0x370416084ab13e2 0x29740638dbf1ee6)) (q (w 0xa4402802b0fda 0x2ad426b85210b52 0x1bd45bd8cbb0a36 0x30944e389d88583) (w 0x27c4361898d064e 0xa43d588050056 0x146c55a85210b52 0x395a255c2af1976))) (q (q (w 0x1964258c2ef0be2 0x61c4e2453d8056 0x283c2508103062a 0xc9c25844a1938e) (w 0x2d429e8c250942 0xac3f682c10956 0x15742d487ab100a 0x32ec28d8ab50a42)) (q (w 0x2014873802916f6 0x128619486ac8583 0x12ae1b281b51389 0xc5432c838d184a) (w 0x2a12258c029100a 0x187c3418bf105d2 0x12b43c2802b0fde 0x20146df82c109ea))))) (q (q (q (q (w 0x12bc03d45218052 0xb0425883df0a42 0x1ee40287810a16 0x28d409ec1ad0279) (w 0xf7c40284af1426 0x3d5c65c44b18582 0x1cfc6df802b0962 0x1ec4028a5d0ef6)) (q (w 0x17c4795407b94ba 0xb9451544b18056 0x283a03dc07b1c16 0x14864dd8ab7068a) (w 0x375c1a285f11279 0x349c83a8bb31f1a 0x14846a088f511fe 0x2ccc65680b5184a))) (q (q (w 0xa2c057834714ba 0x1eac01587ed018e 0x142c27a8029095a 0xec430488050f02) (w 0x298a057c2c100f6 0x23ec5d98b710c32 0xd160eb869f11fe 0x1cdc3998b7314c5)) (q (w 0x2d40eb83451f46 0x283a1a2c69f0762 0xba46de8a31027a 0x12844918a2b1a4e) (w 0x36fc7b9864b1aaa 0x2bc34f834514ba 0x20143c0850b00f6 0xa425687850582)))) (q (q (q (w 0x2be3588c3880f7 0x201403d8b491569 0x4f60ff8f1680f7 0x1cfc09e8d7314b9) (w 0x20143c0852b0ef6 0x1ec16083df0056 0x4f6641802b0fde 0x24469686cd06c5)) (q (w 0x28041e780d5051e 0x13ec1ef8a0f140a 0x12bc3528b0e81ab 0x31c65380d50652) (w 0x14ac3bd873f0962 0xac09e87811906 0xb043c283df100a 0x382c256802900f6))) (q (q (w 0x98c1c840d59ee6 0x25e420d83150732 0x3a341458cf30d06 0x1e1405a83451a7e) (w 0x326209ec3b10aba 0x4f452e80c70d3e 0x1e1416088050aba 0xa406a84ad00f6)) (q (w 0x3a94048413d9ee6 0x28c41f0828f1b7e 0x13ec1ef8bc30bb2 0x192c256875300f6) (w 0x3547b985ff0582 0x201409e8ab51812 0xd4c5208a0e868f 0xd8e1cc8397067e))))))))) (q (q (q (q (q (q (q (q (w 0xd8c1478ed71401 0x19641a381870322 0x415c3098c33184a 0x25f45be8c27123a) (w 0x1e143d6897312f2 0xb0432584ad00f6 0x2ad46048f730bfe 0x31c34f8805027a)) (q (w 0xd721a3c02901aa 0x57e19f815f1e3e 0x3a841b1828f1401 0xf7c0af87190cb2) (w 0x192c30484ad0f0a 0x3547b985ff0582 0x201409e8ab51812 0xd1c2b2854d018e))) (q (q (w 0x32e20afc02900f6 0x115c0ba8a011086 0x1594015844f051e 0x57c014807b068e) (w 0x5d60fd8cb882bf 0x5d45008dbf0121 0x283c64e86cd02be 0x192c25683df0056)) (q (w 0x302416080d51ee6 0x1594402813d156a 0x246014807b068e 0x4f4048833f2171) (w 0x20144e584b08123 0x17fc0488a5d10c2 0xb0401484ad01aa 0x17c450040d59ee6)))) (q (q (q (w 0x297406a82ef0056 0x214485f40d58122 0x24452e82ef01aa 0x1ec09e8ab51812) (w 0x12b401488050056 0x2e7476740298766 0x49c42a883a8057 0x1a7c1948a8a80f7)) (q (w 0x2e7c4e14091839e 0x14e43de40d58036 0x31d2093c6b90696 0x3fe209ec46d0556) (w 0x57e34888531252 0x325a0bac0291591 0xc940ba800f034e 0x7ee7b48820834f))) (q (q (w 0xb06014847b0ebd 0x5ec1b4827d0721 0x325c1a3c4210bce 0xd8e72f88a286bb) (w 0xcae19588ab11bd 0x3cd21b4c1b308d9 0x2e2c6338e9b0d3e 0x1f2c1a983848767)) (q (w 0x1d2c3c286cd0d46 0x2dbc5588eb487c3 0x343a23dc65b18ce 0x123435944ad850a) (w 0x117c27c83f6895f 0x7640e48dc88963 0x3c4a27dc6150c26 0x1a43e845218a3a))))) (q (q (q (q (w 0x14e676886c88a57 0x1a7c324881f16b9 0x19847ec453d8e9a 0x171e3318c608b53) (w 0xe322f5c7851c9d 0x2da2255ce5f0956 0x3d8c23345f19002 0x201c6f64605840e)) (q (w 0x18763358dee8c33 0x27fa0d6c1ad1325 0x38020e6c275039a 0x290a30fc4ef0176) (w 0x2ec411462789c2 0x1872314c3270ad6 0x353a30ec2750d32 0x420a31ac9210a4a))) (q (q (w 0x264a31cc6470d22 0x354c56445818b02 0xc8c02b89928ccb 0x19ae2888c8a80af) (w 0x12ea096c12d1325 0x1a3e2a685651f72 0x2e2c55187ad0756 0x1e14794894d18ce)) (q (w 0x3782352c5ff0d22 0x1b541e885cd118a 0x1f245da85350e06 0x24740ea83c10c62) (w 0x645be8bd311c2 0x25cc4bd897d1c3e 0xe7434787ad1e9e 0x1b4c3a987850756)))) (q (q (q (w 0x1a9432385ff0d22 0x1f245e487ac83ab 0x309c5e98979129e 0x191c0ea86131246) (w 0x1d4c3c286910bfe 0xf1448541d58da6 0xf1606083a9083e 0x41dc160878715b5)) (q (w 0x25f45e9891d0bd6 0x264a160cd3512e6 0x3344160825b078a 0x34d434c80c714ba) (w 0x1e1416087ac878b 0x3045eb42c19a6a 0xb02060c54d1f02 0x3122060c0c1078a))) (q (q (w 0x30462442c18052 0x30679280291222 0x30469a81d50f45 0x305c55a80291892) (w 0x7560b888fc8183 0xa060d0410181 0x30400143c58ff6 0xe62060c51f185a)) (q (w 0x2ad228fc2850842 0x260c58b40c18182 0x413c82a45cd95c6 0x18c66ee8c248bd7) (w 0x1b0c347c31f0652 0x34a451e46a5818e 0xa356d0791332 0x182435646a58d4a)))))) (q (q (q (q (q (w 0x1b4c63446ad818e 0x2b8c22f82590d63 0x1dcc58b85130d5a 0x1a9406386950926) (w 0x30545ec8ad684b3 0x9643b986a50026 0x8a42d384428d4b 0x95c29a87050887)) (q (w 0x23bc5da80df073e 0x17fc3698fad19d2 0x41e44cc876f0ea6 0x2f4c61388e10d4a) (w 0x25cc4bc897b16fa 0xa412c87851016 0x31c34a86090926 0x6a44c942599846))) (q (q (w 0x1a9678e8aba8353 0x19da356c5130dd9 0xf042d18ad91d0a 0x3bc26b8c151f1a) (w 0x1dcc35686ed011e 0x4c2ae825914ba 0x33cc4b98bd31a4e 0x202c4be891d12f2)) (q (w 0xc34880c10f0a 0x19de69a8c2315d2 0x169c12b846516ad 0x23bc5da8ce90e0a) (w 0x1b4c5b08d0501be 0x238433b85ff0c8e 0x25ec5be8bd3184e 0x1a44405897312f2)))) (q (q (q (w 0x23c61180030f0a 0x30469a825914ba 0xa74461425995d2 0x3c641d683d1103a) (w 0x191c2ff875316fa 0xa744a58b00853b 0x367430981db0396 0x17fc6aa8b611f5a)) (q (w 0x18aa14ec6d30c8e 0x3ca467483d108ca 0x2df44a78f1904ae 0x17fc3a98923184e) (w 0x36bc14e43ad8c8e 0x169c3e58e97075a 0xa7636987530f92 0xeb67a18a7f1461))) (q (q (w 0xae47738aad125d 0x1d4c30b8105073a 0x169c36986470bfe 0x3b9c77882b88c2f) (w 0x2df470e894f1e32 0x74430b8923184e 0x309414d8e19075a 0x1a1434986ab0d2a)) (q (w 0x14d474b87fb053a 0x1f2c1a987c90b4e 0x26ea14ec6d30ea6 0x1b4c74b829d1e86) (w 0x10641cc429d8ff6 0x31b453f828515ae 0x10845428e531462 0xeb63fd8f43068e))))) (q (q (q (q (w 0x15347d682b3093d 0xd3c612906d0d56 0x2b6443489930536 0x2d841d6848109b2) (w 0x261c5b78c6711ba 0x1fec14e89851312 0xa7636985ff0ea6 0x3f0c3a1841d1115)) (q (w 0x1a543fd83e508f2 0xa7452e80c70682 0xcdc069429d8926 0x33f2069c029018e) (w 0x230c0b683d109b2 0x16ac4608aad1d72 0x2df45e98f19073e 0x9bc13b84591a4e))) (q (q (w 0x29847d089230032 0x75c5b08b1119c2 0x5b636986470ea6 0x230c2e984d907a1) (w 0x169c75c88c102ca 0x33a4556846508b2 0x37c78c839f1ed6 0x2df45e9891d129e)) (q (w 0x3e84491892b184e 0x17fc3a98fad1de6 0xd7a0b2c6d30c8e 0x2afc47a8d270986) (w 0x136476e83b716d6 0x5940e581db0b46 0x1b4c1cf85ff01be 0x28c2159c7530c8e)))) (q (q (q (w 0x1cbc7a182b31732 0xcec2a6816503a2 0x1e3c3fd86ab02da 0x30940698a5d0f1a) (w 0x182412c829d0f22 0x34d43b980c10926 0x172c55f42b395d2 0x17c0308b6b1dc6)) (q (w 0x1194460888904f6 0x184c6748705076e 0x319c4a589871b3a 0x24c45be893316de) (w 0x7440ed81cb0566 0x5b419d854d02ca 0x34c52e87fb0d56 0x1e343c8878f184a))) (q (q (w 0x3043048493053a 0x191c2ff875304b2 0x17e69a86d315d2 0x96402f87f91ba1) (w 0xa4624825913e6 0x30660a86ec80bf 0x34e51e80231521 0x225439988290b91)) (q (w 0x5961d882bd190e 0x1a046148d091521 0x29f433081650e62 0xc8c0eb802305ce) (w 0xa6c4a4812482db 0xb9c0b28a210e6a 0xc8c0b68a290cc2 0x23c3bb416583ae))))))) (q (q (q (q (q (q (w 0x5b615e888f12c6 0x2d8c0e5c30f1509 0x2b6462683ab05ce 0x153484c8b7483b7) (w 0x19240ed88a30796 0x1dcc30482af02da 0xaf444a88290926 0x153484c8a3082db)) (q (w 0x8c29188a31e62 0x192423f871083b7 0x2b643bb849f1462 0x5b401181db0abe) (w 0x2254447882912c6 0x75c04782bd02ca 0x75c00e41658646 0x5b6271821c803b))) (q (q (w 0x17643bb83ed0949 0x85448c89630e52 0x3f120edc55f0d8e 0x15743db4215877e) (w 0x966672805e843b 0x85c091811d0055 0x25e417f83010f6a 0x3f82015c78b114e)) (q (w 0x42642d6427b889e 0x251c40a88ed0172 0x3cc451842b39286 0x1a9219bc4d709ba) (w 0x1dd219dc2a70ee2 0x199c40f434f905e 0x14ac35d435f9da6 0x18f43bc43ad854e)))) (q (q (q (w 0xd542d187eb100e 0x264a1dfc699199e 0xb0451d43cb974a 0x28bc0098a2887cb) (w 0xfb66248a3d146a 0x2a4220cc08f1c7d 0x1d5c52b44798c0e 0xec46a244c3811e)) (q (w 0x2ad22d5c5ff0c96 0x33bc52e45ad89e6 0x28aa2eccac90b97 0xbc461c460785da) (w 0x185e17a8c388c13 0x18ae2bf8519219d 0x28ac33bc0231871 0x30e2342c2e705e2))) (q (q (w 0xe64515828f05d6 0x1a1452e83410c8a 0x3f6a352c1b30ffa 0x297461c8a2b0682) (w 0x325c17982f505da 0xbc452e46a58d4a 0x1ab60ff8b628d57 0x1ab635682eb14ad)) (q (w 0xbfc7bf82170605 0x1ace0938a5c8607 0x1ae6300868d0c29 0x1a9601486a51591) (w 0xb8235ec1b30731 0xb9c54146c798e6 0x1be682786ba8dab 0x6860d0850d1351))))) (q (q (q (q (w 0x3aaa37dcbfb16d1 0x319c10a471983b2 0x2daa10ac4f316de 0x33c2398c2190436) (w 0x2a123afc1f518b2 0x2ec0b2476389d6 0x2cc0588a6482cb 0x1dd627b8f4a8edf)) (q (w 0x303a2d8c5b1121d 0x13f455a895d074e 0x2f443d4477b89ee 0xe9c2468f09054e) (w 0x1dfc2ef84ca8eff 0xea44af90cf0ee2 0x105420f841d074e 0x177e3d587c509ae))) (q (q (w 0x3bc2ef877b1a69 0x2dea2efc60709fa 0xbc4062477189fe 0x15ac717477b85ce) (w 0x89411f477f8f16 0x2daa112cc07050a 0xcb425547a39cea 0x15e62bc89928957)) (q (w 0xeb22bdc57b1325 0xcb43d243ad8a3a 0x45c1eb80ec8f4b 0x19c238803b0816) (w 0x1ea672f8b668817 0x69e07781a709a5 0xe32239c47313ed 0x134e72f86451cee)))) (q (q (q (w 0x1ebe4fa865f13f1 0xe4435182670c5d 0xa7c434462f8506 0x6c408c475d8eba) (w 0x264a01dc5230076 0xa946f943498692 0x208460188150436 0x2b646a48c14854b)) (q (w 0xcf4142823e8f83 0x4340c788f28fa3 0x241a7418f853e 0x5040a28d77013e) (w 0x2cc0c8873703b6 0x21fc17a8e7b17fa 0x25e4679897f10ba 0x1d2c4b98bd30782))) (q (q (w 0x15743d8897d123a 0xc02004c78509ee 0x3203dcd7700f6 0x1d0c6cd400d8a9e) (w 0xa3c72f86bc813f 0x1f603e8e0483b7 0xd3e05981910289 0x153e400879b1a31)) (q (w 0xa9c36f809305b9 0x5140258fba8127 0x161c65941458282 0x2b1c0148ac28b0f) (w 0x27ec01489f88f37 0x16ce2d98d348fdb 0x27223f7c1751669 0x2b7a3fbc9cd0052)))))) (q (q (q (q (q (w 0x2b8a3fccae10052 0x1c2c382845f0d32 0x1c2e3528c488d33 0x17a3fec5191841) (w 0x22c211405f9e82 0x108e0638ac88117 0x236a0dfc24d037d 0x15cc2a7424d8e82)) (q (w 0x200e19789ce8a9f 0x282a131c45704c5 0x148c79844578a46 0x204e1478b0a900b) (w 0x1122404c8090ac1 0x1a244dc44498e96 0x13c62788b2e8d13 0x1f2a40ac4db15d9))) (q (q (w 0x1401b481d8f0a 0x18b634a862c806f 0x2e82148c36d0521 0x120c248481f867a) (w 0x3761d080dc8923 0x2e6a417c52310c5 0x197c4df48438cbe 0x1e5e32e879690a3)) (q (w 0x73242ac39d1175 0x199c25841cd8646 0x78e3a681e28963 0xaea1a7c55f069d) (w 0x137c5f842bb89de 0x216e3a78c568ccf 0x16ba42fc4db15e5 0x19a411545af84ea)))) (q (q (q (w 0x19a601187a68457 0x5b23d3c2751511 0xca4614416d8e9e 0x15de343857690c3) (w 0x89a243c759090d 0x1d2c0cc42279366 0x131632584c48333 0x432031c75900c5)) (q (w 0x1d54017410d863a 0x192e1e088ca805f 0xaa343cb8b1c55 0xc7c1df402b863e) (w 0xc0e18e8302877f 0xb4a0d2c31d0349 0x1dac69a42d38eb2 0x1d663cf8d348eab))) (q (q (w 0x34d23b5c7a11a69 0x1fcc69a46418c82 0xdd61ba8d348f3f 0x34d23d0c7dd1a69) (w 0x1ba469a4405880a 0x1f663ec8d348dd3 0x34d23edc7db1a69 0x19c469a436d86da)) (q (w 0x16f62de8d348ce3 0x34d22ddc5bb1a69 0xdec69a437d86fa 0xdbe1b78d3486f7) (w 0x34d21b8c3711a69 0xddc69a437986f2 0x1bae3758d3486ef 0x34d23eec7f51a69))))) (q (q (q (q (w 0x1f9469a45b98b72 0x1f863f08d348fcb 0x34d23f1c7e31a69 0x1f142e147df8fbe) (w 0x1bc63e286f08b87 0x17021edc7c507b5 0x1f141bf45c18f8a 0x17163e285c486ff)) (q (w 0x264a0a3c1471325 0x52c4c9412b8256 0x16262c489928297 0x264a029c0531325) (w 0xcc44c9433f867e 0x6ae0d589928663 0x264a0aac1551325 0x1444c9415182a2))) (q (q (w 0x66e0cd899280a3 0x264a0cec19d1325 0x56c4c947b38f66 0x5760ae899282b7) (w 0x1520acc1591325 0x4cc02c40558266 0xd46099835080b3 0x16422cac1330b29)) (q (w 0x4cc0db45918266 0x6de37487e08267 0x17dc04a819d080d 0x1f1634a8814833b) (w 0x157416b868712c5 0x1f1407983f285af 0x194427a83cf18aa 0x355449588d30762)))) (q (q (q (w 0x40246f140f38d2a 0x1cac3f143f39242 0xd543f546518fbe 0x7a423181fa8e57) (w 0x1e4c2d580d701b2 0x136c26283cf102a 0x36624085d681af 0x13440f4c1810b81)) (q (w 0x1b342cd87de83f7 0x1346153875e898b 0xc422d5c48d0e91 0x3b4c3e985c1a176) (w 0x153404885808baf 0x23bc0ea8bb48123 0x2df45e988e1115e 0x756369897312f6))) (q (q (w 0x12ee7dc85810975 0x316a3a4c3750fc1 0x1a5413a8e19001a 0x1d7e3a58dfd0cc6) (w 0x157c3e2c0cb0f85 0x244c67747eb8a9a 0x16a44b18b511872 0xe9c56488b30736)) (q (w 0x242c04786a50052 0x2dec52e8ab51366 0x34fc0518ab88fe7 0x2dbc1a08b650fd6) (w 0x3dea3f5c5a912c6 0x319c3f586831152 0x13e42d4896316de 0x2dec1d886610e96)))))))) (q (q (q (q (q (q (q (w 0x1fcc55a890b1592 0x1ffc4d986a50052 0x1fce0bb837e8fd7 0x16a23fac18d0731) (w 0x1fd2431cd471876 0x1a142674865851e 0x86c0dd8e728d0b 0x35dc49f82a31a2e)) (q (w 0x22261aa887f17a6 0x2112342c68502e9 0x1a842b1804d075e 0x21163428bbe8ac7) (w 0x30e448e90511219 0x16a40c882f512d6 0x2dec4858cd7192e 0x1d0c2a68ff31ada))) (q (q (w 0x26cc0148b650f86 0x297435281750e96 0x1ffc3f58685108a 0x31f42b185989117) (w 0x24fc6bb8dfb0436 0xc741aa8d17180a 0x244451382971d02 0x1ee477e8a2b0dc6)) (q (w 0x22cc1d489691fe6 0x25845e9887f0736 0xe4214bc74b0b52 0x244c317801f0fe6) (w 0x3fbc17a8c39051e 0xe9c14b82df126a 0x1bd44458e4716f6 0x297409386a502ea)))) (q (q (q (w 0x1ffc3f58685108a 0x1b8c0358198824f 0x140c3668911142a 0x12cc1d384c709ae) (w 0x391c3a0873b0f06 0x1bd43e187bf074a 0x312a035c6a502ea 0x2eb42358c970126)) (q (w 0x2ef214bc7ff02ea 0xa3c48884af135e 0xa5c51581f90dc6 0x11cc2b784c704d2) (w 0x1a9439d87b9074e 0x1ffc093806b02ea 0x12bc0f4833880d7 0x2eb477e8c9483d3))) (q (q (w 0x7a448886e31456 0x5d4776806b0752 0x1ae09386a50ffe 0x244c29680410805) (w 0x24443718a2b175a 0x49c35287ff0052 0x185c64b404180d6 0x1ae3ff8bad1226)) (q (w 0x13540c181790729 0xa3c3358407177a 0x1a8c03581f900ca 0x10431f870f0d6e) (w 0xea41d383a51592 0x10609387ff0052 0x2a3a035cb6314b9 0x299a0fcca3b0a2e))))) (q (q (q (q (w 0x1ac0fc429785ce 0x287c0b28a3483f3 0x29741788ac885bf 0x24dc67743959872) (w 0xa41ca8a5d1592 0x10609380410682 0x49e2028641059d 0xbb44ed42cf8082)) (q (w 0x399c564439585d6 0x11ce0148c390753 0x12be3aa836d0fc5 0x14640a585490bb9) (w 0x40c20a5c5fb030a 0x61633183b312c6 0x4122259c6871951 0x177228bc74b0f0a))) (q (q (w 0x10fc3528fc7083a 0x115c3368a5e8a5b 0x115e1b6846b0a2e 0x9ec38b80e10295) (w 0x14b453984571fc2 0x6cc21f854d0d4a 0x52e72f8bad062a 0x39413d85c306d9)) (q (w 0x17740aa81130302 0x1a940a585430bb6 0x397c5d681b3087e 0x17ec82685c28297) (w 0xdb4235836b08ea 0x60628c81b31cbe 0x60413d80e117c9 0x6cc0a585710a32)))) (q (q (q (w 0x9ec07082dc8297 0x2e0222bc73d0e8a 0x19ec22b846b0702 0x1cf43a08545163a) (w 0x2eb421f814b0e8a 0x12a40c0414b9cbe 0x413c82a81550bba 0x11d42fd85430b86)) (q (w 0x1a941b6846b06d6 0x60672f8bad0366 0x5542ee80c314b9 0x3842fd81130a86) (w 0x6047f0827b0e2e 0x1a945d6814b09ae 0x28ac0d98e5f087e 0x11cc0ba82eb05e2))) (q (q (w 0x606011814b9872 0xe064fe889713e9 0x178422bc6e90fc9 0x397c1b68397070a) (w 0x7c41408fde88e7 0xe5c1c281b50346 0x145a254c28f1cbe 0x2b245bd80030caa)) (q (w 0xc542a6852d8052 0x1a94148828f08e6 0x11d472f85fb09ae 0x604254838308d6) (w 0x106a2a2c14b1fb6 0x1d2c3b889fd1f1e 0x231c2a2859b0a5a 0x11cc25483530522)))))) (q (q (q (q (q (w 0x1a941478fdb062a 0x52c0148ac90a9a 0x292c3bb41818302 0x106e3c289568523) (w 0x1c8410984750085 0x2a441738a728087 0x1f3c1078c7a88e7 0x304a107c523007e)) (q (w 0xd32254c46f1cbe 0xdbc203452d8186 0xcfc1cc454586e2 0xf0c5644549835a) (w 0x397c02145719456 0x10e0a584a9051e 0x107c14389b30d91 0x1776352843f0296))) (q (q (w 0x1b24317c91f134d 0x10c2ee8d0f17c2 0x1a9421f814b083e 0x11d411e8a368087) (w 0x1a941b3854506a2 0x172c0ba423d83b6 0x10e0c080430bbb 0x177232ac3b10fad)) (q (w 0x3d940b745dd8302 0x15c4687862e82df 0x1b240b7462f8052 0x83413481810c5e) (w 0x1a9421f867b0bba 0x10e02187130296 0xa0a5c33d09a5 0x19043f041818d4a)))) (q (q (q (w 0x396c27989e884d3 0x178422b8f6489a7 0x108c52e44579cbe 0xaa41b387a48bbb) (w 0x19b63aa87488c5f 0x1a162da87690fbd 0x1f940bf836d01d1 0x1da426584d50a1a)) (q (w 0x115a074c3a70b6a 0x3a20bfcf6506de 0x17b438e40e98e82 0x9ea22bc0430e36) (w 0x170c3d042e185c2 0x10c2fd871f0a86 0x17b6021872289ab 0x7a2343cf1f1f4d))) (q (q (w 0x1ade28189c11eda 0xf2a364c65b1891 0x1a1c25d43cb8552 0x1c4e198838e8d0f) (w 0xaac0f8882506e5 0x1d265ea817a8e2f 0xe5a3d2c2210615 0x2c223dcc36d0fba)) (q (w 0x1e7c1cb47d780be 0x197457042938526 0x1fae80c8c491652 0x122a3f9c5b50fc5) (w 0x16e43f8448b8086 0x158e22a8562904b 0x2116548831f14ed 0x222e26b8f0912bd))))) (q (q (q (q (w 0x222a447c2ed1c41 0xe9c15387450e7e 0xdb43aa87e0874f 0x222e2718eea8e8b) (w 0x25ac48e83c10cdd 0x17ea337c96117a6 0x242244bc1b31cbe 0x1e92451c7770a9a)) (q (w 0x1ef23d2cb3106ee 0x314c16d47e98fd2 0x15fc87a822685b7 0x176c6a742278052) (w 0x176e3fd89210fbe 0x152e553854b02b9 0x1cfc3a180f91a9d 0xd043fd8393057e))) (q (q (w 0x22a665b859081f3 0xa468c87bd07ea 0x22ae3fd8341018e 0xa342a248bb9abe) (w 0x234685d82c69197 0x3d9246ac1b51dc9 0x236e1c8839304fa 0x66c0d585cf16b1)) (q (w 0x1d5404948df901a 0x4ac20348e586da 0x6ac1c7430d861a 0x1a5e34b90de91cf) (w 0x1b4c6998dc5109d 0x14c7d3464f8c9e 0xaa43d240538b12 0x1f8c0e286408b13)))) (q (q (q (w 0x71659887e50616 0xc2e55380430e3d 0x1e7c3f285b904f5 0xe641b8844e8f4b) (w 0x1e7c19f818d0726 0x38c417804491db 0x14aa022c50d0b6e 0x13542fe452b8a3a)) (q (w 0x2d1428c834c89ab 0xcb4522434d8186 0x2942479c315067a 0x15ec44848f5889e) (w 0x6347d3811102b2 0x203473b88da8223 0x16ce2d984ae8af7 0x16c23e2c5850f89))) (q (q (w 0x1f8a2b9c5730366 0x1b343a245b18b7e 0x10b41c847078e0e 0x14647dc8686885b) (w 0xdc42e746878b02 0x634448c3990726 0x23ee6ef812d11b7 0x8841848147047d)) (q (w 0x163c7d34147880e 0x66c0a3423f80a2 0x15e409841478356 0x237a098cfa702b2) (w 0x15143f04159825a 0xd9c19883928af3 0x151a2c7c1ad0fba 0xcc442548ff9242))))))) (q (q (q (q (q (w 0x42b2425c1ad06ce 0x1f943a18759133a 0xa3c3f885b90fc6 0x1f740d6836d072e) (w 0x16e441749038eaa 0x1bcc0218db8905f 0x38466446f388de 0x241e5d6827b06a2)) (q (w 0x3aa484c0430be5 0x31dc04f84af0b6a 0x8c0d18f6503e2 0x383204fc36d0fba) (w 0x83c1b140eb900e 0x2cc41bb81b683e3 0x9ac1bc8406836f 0xdde6118ac8841f))) (q (q (w 0xedc3c4878b0655 0x319c79b87ad221a 0x2cc4336432b9716 0x203c43581dc86f3) (w 0x39bc005860315f6 0x198475b861b0c26 0x1eda0eec4f30762 0x20ba195cb8b0656)) (q (w 0x1fc370466d80de 0x20c44a0803500b6 0x1d3c34884b2806b 0x7dc73e405b89ba) (w 0xc4a03fc69f0762 0x2cc41bc837505b6 0x15ac02d41f78eaa 0xb6e4de8a5e80b7)))) (q (q (q (w 0x1b12189c70b0005 0x159c0ee4375882a 0x2dbc6338e951cba 0x184a2b3c3b10cc2) (w 0x361c3d64495892a 0x13dc25987250e52 0x196c348856b0166 0x26f484a89628dc3)) (q (w 0x13cc1d886610eee 0x2dbc6338fc4901f 0xb443c9482f92c6 0x1cbc03f42d1902a) (w 0x1fe2b5832910c2 0x2cc4342820f0fc5 0x16a107c5b50ed2 0x75c60e47938cb6))) (q (q (w 0x196c0318776902b 0xdf4073406389e6 0x15ac394829081cf 0xdf619484f714ea) (w 0x20c632d86910521 0x218623789091b95 0x134a0d8c1b11eb5 0x1182435c4d710c2)) (q (w 0xb04564490981da 0x3a9c3968ec0921b 0xdde1bb8c96921f 0x165a489ce1716f5) (w 0x42ec25a434b8696 0x23ec56444b58b02 0x23ee0ac89e08b2f 0x137e26f84e915a9))))) (q (q (w 0x28aa274cc231599 0xff41e4492991ca 0x12ec2fe82090862 0x16040d685191f72) (w 0xf260fe8b048413 0x74432f86910c51 0xff40fe87ec87fb 0x3e2c3968d1c83fb)) (q (w 0x1fc4f48ad70406 0x2b243ee90e68c53 0x186c1d587fc925f 0x1a7c0e78c670122) (w 0x7dc2d9813e8123 0xd444bb8b310556 0xe5c1c98755120e 0x7de3ee81b306da)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,20937592543552548705730212672303054852),(1,2064508),(4,1416267481396696081649035231945340574383677456),(6,21103948884453465863353383435060658182),(7,72843684152901474412044332),(8,257522057164194992526507319301),(9,4612194980717128228937),(14,37782658501623551048917021),(15,1153060604975906976),(16,1153058408099946622),(17,12282306713),(20,2040049),(21,571695147480755868290649956702293539815430),(23,520009945263184042463725801048050069864454),(25,9740061028098951421956),(26,35810893623244741595004480414500346161965190684676),(27,25390246441303525526994953),(29,905307647674294368),(32,139104395190374),(33,132507057758304),(34,42540184458198599350187423920485957728),(39,2576175538829464432596203228962822),(40,79724055724060),(41,64382863906313925277614108),(42,112159850864669),(43,1139456889307177005),(44,112159648751645),(45,3671425659844949167736260580253725),(47,16711852185),(49,20937795397362472076594307548192514054),(50,8892235975917911220369),(53,100067639099513),(54,1153054008308834457),(56,136902687924376),(57,968374537145360528),(59,616545222288380319268761935896),(61,2341888160740338342571292568035741725359508743705141051398),(62,812120101421584147895967686673),(63,309516445619293715474004942877),(64,933439434455683986144513785876),(65,815235651703734316),(66,995364245246484533),(69,131955422724237),(71,974901),(72,69290329881714857926973611181466820649),(73,9445840955713846173877),(74,9445732885817342435424),(79,824251651346907232),(80,124824727087445609443172371),(87,415985636633220209806076772397),(95,36876591344227135217229874),(96,9187167665427887865928),(98,900804042945904680),(99,16711589932),(100,120409073868828),(101,16980090908),(103,15237474508084322050083),(105,1134991227058831400),(106,13208895634119619584007),(107,22746325391795440772760733902655088439395726303238),(108,12544222869869724082244),(109,10256632915856673923093),(110,32039670540120756280557591),(111,13208400238713586335751),(115,968374537145278590),(116,9445863500102073565280),(117,16711753824),(118,117659959279767),(120,7140255034235639892578951104208921),(121,279805582444985181619504914457),(122,810717759499149337),(123,136351522816025),(124,1139547607674560608),(125,6973679969924859863092),(128,100066363891861),(129,314466089824205014043394777108),(130,13134545706773861965860),(131,11363460090922572947476),(132,139100771770537),(133,109961968525449),(134,52174774864004437486456014873999548422),(135,12214149145),(136,626454486254802234206365745180),(138,7969957310228610580616),(146,824242850220163112),(147,16174268518),(148,10404346509174138716187),(149,102815008776220),(150,12683935772),(151,139100838879358),(152,527419283112003342909922443292),(153,5940563244048148340765),(154,824242850220376104),(158,842273745900716076),(159,119857371897885),(161,25942836127355588952794822907731757805700156276740),(162,25942836127355588952794822908137608699918113996806),(163,57430913249736498736365596),(164,53198639584163750323068972),(165,1085468127657721900),(166,63477776672428870512534530815850897493),(167,12544200349672429297683),(168,103913849200668),(169,12147916844),(170,121508719665180),(171,29015916919841163460083718),(172,140749769637916),(173,8117414157133414563868),(174,8117414157133414498332),(175,309521886228262393015429308452),(176,11879653407),(177,12986944727638819987479),(178,2854823443037571387834395993290710315740495901),(179,14093884496544901898271),(180,136351657132184),(181,945881095376874730880709836831),(182,38387859353258007407870011),(183,1085467027676332076),(185,279807395870671144855120961602),(186,1974392),(189,11678261401),(191,1085489017036718176),(192,16174252128),(194,309521584181274926798575345705),(196,703177749821822150881258446868),(198,10805780508),(199,1925026924959332588467635950596960167104655222346650533892),(201,285879954698489965113258796356429416505147352338898950),(202,106389051208817216625778705),(203,13903864545800483934175238),(204,38387896323314496458965080),(205,10805829660),(206,77379443800615671177150492),(208,7932883670949271076960),(209,10805829728),(210,11053788212023593983007454858254727097043390726150),(211,8892019762996173054005),(212,88520954478620),(213,10805714972),(214,10805313564),(216,77380144785897669985968224),(217,10805780576),(218,10805715040),(219,9445840983751325507710),(221,14499438098204019703812),(222,99515802222620),(223,1324114368425951271),(224,15348263079811175923771),(225,130869835760325128897200163),(226,633897843854501734521719111806),(229,497711139873260022625796276278),(230,90673605782064157847527453),(233,107598235323386772274356229),(234,4248464844035498660633657783203833837737279494),(237,1085470875631951968),(238,32522202722010952352389586148969140778377786228742),(239,12544195846072802246685),(241,108203325476542386793103398),(244,65894390228326215200850017),(245,10846928735012546469922),(246,10847144907794660253730),(247,10847144912193109418018),(248,72846193252395463904272480),(249,96218610196582),(250,100616656707686),(251,5111620360582460073802418337718301),(252,136351657132200),(253,4990024949650259334720143267717217),(254,4868087826157723460392937796640792),(257,309521885785477477703784570905),(258,16980025398),(260,9445759903562587701276),(263,9445701342473176989792),(264,6715407572033548124263),(266,69288463701942478093005484225485578246),(270,14020088505352818696252),(272,102816082649132),(273,37783433377474536360345636),(274,70729097260989970331533356),(275,77380587629350982035177517),(277,111225640025578960064978985),(279,111225344864159680141041701),(280,3501389877225516240667385718849260093448437764),(286,4888647555791523318079126397255709),(287,5111692163522295094674888774221852),(288,1062952877965000748),(289,1062952877964754988),(293,13577312604388730732591),(294,14161469621),(298,59488916131983744046680402108340305954),(299,108203214755541699262930991),(300,16711753881),(301,14020097521897922011165),(303,17181909094),(304,9187433422339479076917),(305,1062954528037675052),(306,13423403111),(308,9445858996500768473190),(313,742796666782169733297973993489),(317,1085471974405382240),(318,11879702572),(320,1085478023397187742),(322,11879653420),(323,132503030800428),(324,11879456812),(325,16174686252),(328,309521584181306458593305493564),(329,1085471974539534462),(330,8855234388183416438829),(331,963869284424663095),(334,42041886065537313664132107117016129621),(336,124826092412243085223190547),(337,94905362591999278646140963),(338,1924905698787624871766354893517496589961598047575550771204),(342,619044377214654560521313239220),(345,274653061920145032355606018026607681454404658591318022),(346,111225344864159682825412653),(347,1878069772278399068),(348,38387305919409498479984711),(349,309521583996821001808768573493),(352,2039920),(354,103366643851412),(357,12986944728738600517649),(359,16980516966),(360,32644797613785568709779511),(361,334863106856832379271913908648750011195416),(363,288589523467961266840671336506900318183509),(364,34155954888288459867660308),(365,33234351037873138304546413810614239284),(367,23386713747458299300972211302005370798907209351197),(368,8892186428073659539552),(380,309517654397539374763851620377),(382,11584834534455803985946),(385,3501383071578177821898116451357111458084290566),(387,1153060605378502809),(388,855787295844155546),(389,633898146676396574720172228704),(390,75564800543957036741820444),(391,7933005282983690838118),(392,99515734900764),(393,8322416736),(405,567611759402317255618746261086193332879388),(407,12685107244),(408,12685107228),(410,12550840364),(411,4077217467168893876883328491757608),(412,999917329072070758),(413,968384433085653145),(414,12685058092),(415,12685058076),(417,9298113886228289658952),(418,37782658488106155097038873),(419,1153060605109936172),(420,99516070330396),(421,139100368060460),(422,68916630846253715252519008),(423,85837312243827926678839308),(424,9298010295745848385565),(430,1153060605109043224),(431,309521584181328967794074017837),(433,1085488469965480032),(434,12819325072),(435,12819325054),(436,842273745900666924),(438,12819292286),(439,12819226750),(440,12819095678),(441,1107988324952694953),(442,1080994218402152493),(443,8053850136),(444,1153052359041409150),(445,105015642808446),(446,309521583812353552272089915417),(447,7047494005754975993983),(448,41875306632986642379430920005454430232),(450,1085471975613513824),(451,487303126885849986572636982142785829486598),(454,132503903371360),(458,92369178271799),(461,67),(463,13208400242012188368963),(466,197),(467,815249949046284377),(468,16644243497),(470,7859218299542832357478),(473,126035128849273411609141289),(477,11953868503918762827780),(478,1085471976418779296),(479,5050847392154008475297466890510381),(480,7748752016770491319457928920629279),(481,10201538615),(482,17249017980),(483,38388006895679899315707929),(484,72543371285481724534235165),(485,959370087273766940),(488,179226167279687),(489,179227241021511),(490,179227241136199),(491,118210990497894),(492,119307280253024),(493,1076488965479981159),(494,14362927207),(496,7748477227933685203154270593794144),(498,92367030714408),(499,135252481073318),(500,2576175532482124349842426826096660),(502,623994323761678706994636922920),(505,136903627096160),(506,1153060609606656188),(508,5608188532665729908760),(509,51083019399838149267333164),(510,37783101282028115233939485),(511,126941897095542867908812885),(512,12079931417),(514,132507191197798),(515,11678236816),(516,973051398690409051113929097220),(517,534850852209055416765477863520),(519,689098027625267240),(520,1824016129241743426),(521,139104932782176),(522,205),(524,100067638714487),(525,314474553374993096960436306008),(526,219),(527,235),(528,16980090924),(529,12147687468),(532,13134550210374026240036),(533,7221280614359363798183568682098724),(534,9445737372922416578721),(535,126941195970631135958433804),(537,9445732883617581105248),(539,133711428365661822900557185030),(541,1067471873238515917),(542,846769649416912959),(545,2531777677338124308798000946274002752234191408480288808966),(546,3763460089245669244944),(547,309054892253195809515466024032834398810279675540062212),(548,113643713061767548745981977),(549,1080978823225868432),(550,68916630976875148285780064),(551,16174686366),(552,131403519107230),(555,1085498366912495712),(557,18445188629502782599727253331441336326),(560,7416352313939464470624),(563,12396644407632368042000),(564,12396716465226405969936),(565,12819292304),(566,842273746370895916),(567,132505178546272),(568,114912455172192),(569,1135007173736104057),(570,132505178087520),(571,1080978823225868385),(572,1135007172930797621),(573,8458230324885875828363312023380041),(574,1153024871250657433),(579,1022569605905550898165438816306),(581,9298226491620458233901),(583,77380587534778690275287240),(584,12544222869320035377220),(586,881445952805698035491887816787),(587,1022575349041095354149316739093),(592,2535603289261842370909833189892121),(593,7221379655909810011544118534676500),(596,1085498365570261088),(597,132503701987424),(598,110512261242924),(599,1153058958459986046),(600,99136381829425519143714824),(601,3671425659845133653193045788262485),(602,7969952822024024621084),(605,7969952814325564178460),(609,100067638763639),(610,9445859000894519894111),(611,135255903748198),(614,999917878962077846),(615,10201538613),(616,7896030721796641849446),(617,7822320290749328597077),(618,42540184460686570162833477593562595424),(623,954873078138724377),(626,1157562006854664264),(628,136895640559657),(632,12986944723789992402969),(637,484580037182980160625620989160150578380806),(640,119311441764448),(644,119311441666144),(645,136903762042976),(646,119311441272928),(650,119311307448416),(651,38388007003775639376035900),(652,119311307055200),(655,1153060604170469420),(656,959377234703327385),(657,119310501748832),(658,136903761535072),(660,12986944727089064575008),(661,959377233696465041),(662,8412688192242479177881),(664,16644243509),(665,9150562458240732561505),(666,14093884494345342296155),(667,12986944727089064599632),(668,5192920853161189809631308859965485),(669,7859204788742070648872),(670,37783396438949292283486253),(671,1814694741419613348008145838254556868258111653805836861444),(672,124826092304153396034289690),(674,12818972798),(675,136905708183648),(676,1153021022221107228),(677,5192841615023192629341384837169180),(679,139102919237728),(681,106390158035981287140491293),(683,107598862512685277593837573),(684,314470926117855854011290730555),(688,136351657132057),(689,128452095013248739093880861),(691,4649875535183859580816463345180396309707030534),(694,14020088508100255383581),(695,135253219131494),(696,16644489368),(697,9445872496855968063584),(698,8006571527915635900440),(699,37783101309060161714225200),(700,9445859000902036357246),(701,1153024870981566508),(702,121510330736736),(703,139103053717600),(704,121510329843740),(705,1139515171477332064),(706,139103052759068),(707,9335178518315622957100),(708,6936818044362657087532),(709,29689498501127),(710,135255903486054),(711,102812793700380),(712,8154442781860312129565),(713,5050738460986337734432407241269272),(714,9298154428527721324573),(715,689120020273659932),(716,277332120402588647808542720046),(718,7140254967139149950700523096711237),(724,13872496543862459473993),(725,7748415323679531408781677100449894),(726,116556353445961),(727,34155954888280762480902152),(728,5192915902911451969258561966424161),(730,122609975935072),(731,122609976205408),(732,122606217838688),(733,122610245099646),(734,122609976205438),(735,1004422578033639521),(736,117110135537692),(737,1004422578033639551),(738,9482761497348355907681),(739,309521584181274924597673041961),(740,102762421305909871135760404),(741,12215287929),(742,623986464710450696023807156321),(743,11879563308),(744,5192915897471211989523834149503072),(746,12987512183940916576288),(747,114855811991585431480967213),(748,16644489396),(749,76473782584189314007023712),(750,8053489708),(751,7859128195660420685849),(752,122610378874976),(753,122610110439520),(754,122609573568608),(755,1153060605109993516),(756,963853891261898837),(757,972895729294188692),(758,9445818454759481671776),(759,64987179219658349439336601),(760,1139548160517644384),(761,9445732885817342951520),(762,19042721724462630468452358),(763,9445732885817342558304),(764,106389051217826615239376921),(765,9445732883617782431840),(766,9445723876418527690848),(770,275400987334387468156615799359445125844501240108859428),(771,12214804505),(772,11275280437),(775,100065961246871),(779,11275280409),(780,16711868512),(782,111225787599524400567001129),(783,102763159216208514900205597),(784,2576029446791558767948389159059460),(786,824258248953741414),(787,99136086636484344456749124),(788,2386451987394180915455434882425433773001965597),(789,76473192148753621816909920),(790,107598862566730122054246445),(791,1067482316853911678),(792,99516070445084),(794,1139547605191082080),(795,20771236197695339321387292965803892742),(796,309519165776233357734404456468),(797,1080995317913337959),(798,16712130662),(799,16577650790),(800,16576921702),(801,886420382720331309042683936869),(802,1153054008375959712),(805,533626229108552894575460383807830131146758),(807,314474553374970576212446281773),(808,633900867054719691905198702695),(809,36574175471429483755839529),(810,20771236175412418614250448017619656710),(811,1085496715094859878),(812,136897586765883),(818,16980557944),(819,309521886043731894736724926489),(820,75264708911368677125578796),(821,118210990252185),(822,77380144691290741729640544),(823,282116494073912607924158114082611096969015573237743622),(824,131403384602726),(825,240186664894157129163659837469),(827,12282175528),(828,15495773987504701005869),(831,92369178271797),(832,102266795630643),(834,9445858996502446194784),(835,564565040593572278542518714396),(836,128453054316014660380745773),(839,815235653582692397),(843,905324142563500134),(844,7464550716374074988016394851188781),(845,111225344855152483302219793),(849,132507191599206),(850,16980516960),(851,140754200232038),(852,132507057872940),(853,12080586793),(854,100067638714409),(855,139104127639596),(856,314470926117851349312487424073),(857,1153060609001422892),(858,13208440776058035019814),(859,7933059328925179363425),(860,13134563722822712401956),(861,824256598612508774),(862,1153024870512271456),(863,139104127393836),(864,1135039063399366875),(865,4686035998007800537148),(866,8855504637150434525229),(867,6752292049682506653799),(868,131949516365925),(869,12282306662),(874,954863184681533493),(878,13503521126143666995246),(879,1107989974220185766),(880,448172077617791644801838587929),(881,572023679639806007),(882,1022612826073652896719289638997),(883,136905170927718),(884,132507191599230),(885,131407411134566),(886,16711876710),(887,136903627710566),(888,1080995317913337983),(889,77380144857955267244769376),(891,2535603294400404365641304639086652),(892,7969961814377993732198),(893,9445872506201683075168),(894,12987503211926369583192),(895,1607853793696514108),(896,4259615216634763967248433248561690547450937350),(899,61149680721989997629229634716837740592),(900,13577880060690826919984),(901,16979460192),(903,130856313757798),(904,7933045818130055766118),(905,855786745350062108),(907,57430913249740347967611032),(908,269901457261869364899290955782),(917,38388006967746290386395181),(920,1825605051164074658084740332044292),(924,12581228962302216781874),(930,1153058959533727870),(932,7416383844085195284582),(938,16577388670),(940,16846250110),(942,127243943961394303509946423),(943,285879952189647962670746686795841005367157044134879238),(944,945858732204607298538649927732),(945,7896026185206296133657),(947,8191322758109136601190),(948,16577650814),(949,16846119038),(950,968384433085554790),(951,954862078995406869),(952,109959283679257),(954,963886876610732057),(956,1153058410315030624),(957,900804046234386485),(959,309521584181288435398232989725),(963,136903493492838),(969,448172077617791644801973264413),(971,111225787599526601201098800),(973,8053981251),(975,17248952446),(976,131406606360702),(977,3969674219586419081429885069909895429832622084),(978,8892402604703191384160),(979,309521583996848018455240450077),(980,8892321552557503463520),(983,8855464059665555726360),(985,103915995889692),(988,824255499570495584),(992,6896556577464458072935522265112605),(994,1153060608666239004),(995,314474553079768621790251360329),(999,7416352313939464454240),(1000,815245002384965676),(1001,14020088508101597437981),(1002,129659803073003585993244677),(1003,1135044005563695188),(1004,138003676127358),(1005,135804652871806),(1006,17248010336),(1007,9445859000902036996222),(1008,9445859000902036734078),(1009,9445859000900962992254),(1010,1153052361390276734),(1011,62870636635070971071570060),(1012,9335178538108912631934),(1013,1117024664285675625),(1014,83570937692184),(1015,16643981424),(1016,11879653534),(1017,77380476935376840541847648),(1018,1153024870512271388),(1019,8053981191),(1020,109959216758856),(1024,17249050720),(1025,140750039023660),(1026,968384433085423712),(1027,17249017952),(1028,905323592740438041),(1029,14020088513050138386517),(1030,1153024870982090796),(1031,448172077617814162800445661257),(1032,35893476559417857741561012497716887612),(1033,1085497266058633312),(1034,279804977465557526443383431197),(1035,1112493574183149722),(1036,127241951433774327643832325),(1037,15089733908562725355524),(1038,14093884498194169970750),(1039,117110136315948),(1040,1783450743219552262),(1041,2535568626940742411780187117355028),(1042,1004400035025109088),(1043,1751925545827958790),(1044,3514709),(1045,127242468005662085500534803),(1046,3547417),(1047,7646768034710910566598621299712006),(1048,309521584181328974942174904380),(1049,3252489),(1050,3350793),(1051,4739062180264293245549874890880678384057319428),(1052,257522661737771761182796259363),(1053,1765436344710070278),(1054,124825317342716425280978979),(1055,99516071190556),(1056,129661279064764051601522700),(1057,13577312605488040747049),(1058,9297996782739957137453),(1059,128452869835063674763231274),(1060,3252503),(1061,8892172909575511212060),(1062,28683330122368432716984418209360302035477681192964),(1063,111225787599531549472981037),(1064,13577312600538829135913),(1065,14020088513050473963580),(1066,32039855012065095822385156),(1067,1139513522344108076),(1068,2760987),(1069,314474553374916524219818278957),(1070,3547421),(1071,279805582445007700717958987849),(1072,77380144785897673207447648),(1073,299617156545419856873569624084),(1074,9445818436614922379292),(1075,15385134061506068627506),(1076,15532708014095745040434),(1077,42540184475541244990580942234020683861),(1078,1338767792904755849467804898082820),(1079,3186983),(1081,3252519),(1082,10884011393588184809488),(1084,3547433),(1085,3219755),(1087,3383611),(1089,309521886043610277204814233612),(1090,3547437),(1091,32644797613785567904186404),(1092,309054892208586151676274701379609786834738286803599364),(1093,106390158144070977000759376),(1095,99517815791641),(1096,1153024869438308396),(1099,8892330561406495826016),(1100,3383607),(1101,1117008714118381652),(1102,38388006895679900456755229),(1103,2535603288355037357259617449910313),(1105,7626819903374428685820854165831773),(1106,756688303973376040),(1108,4868365157371948305787362772099101),(1109,626473226929633819405153214493),(1110,1080978822957408400),(1111,108203030288100962167349295),(1112,13208413752811003355206),(1113,7),(1114,3187015),(1116,66526963769397),(1117,76473745596111278077386781),(1118,20937592543552549369948128208811835396),(1120,1769972933713297474),(1122,3252551),(1123,100617126486118),(1125,105015240106110),(1127,3449161),(1128,117110606307356),(1129,3514697),(1130,1153024870042443872),(1131,1693419987324903511),(1132,1783483732595408962),(1133,9445579726590331682844),(1134,3481959),(1135,1153024870981140508),(1136,3481969),(1137,3514711),(1138,1153024870982262910),(1139,855787295105753116),(1142,1085467026267291676),(1143,14093884496544566927454),(1144,8191327264458147414199),(1145,14020552420650296254556),(1146,9445818436614184181905),(1147,7895778482829684121673),(1148,8412688191692790612104),(1149,9445417542572417712152),(1150,61146779990770796269376243384201756678),(1151,136903492878432),(1152,4612172439626294001684),(1153,824251648997851164),(1154,38388006967746293205008422),(1155,348491019398977718464467296273970177089565),(1156,529899092051954431911691231328),(1157,1867876),(1158,983152),(1159,2535581008154782303487648328024112),(1160,1753174),(1161,92919000989768),(1162,224496974553724874300888997703458408766718074733953028),(1163,10200997941),(1166,3514721),(1167,117110136316000),(1168,16712130686),(1170,905324141758062694),(1171,819738703185747992),(1172,1153024870847594550),(1175,8456700000),(1178,14765695124),(1179,1085478023397187686),(1180,15237582615918338859061),(1181,120960776315090),(1183,11585127268431583174698),(1186,65289890285401574774874257),(1192,37726371519691933227391262780672832271979590500356),(1193,120960574849172),(1196,963880281621602393),(1197,11342651446),(1202,9445579735388707283088),(1203,933445177628166997062571483224),(1207,855787294636113964),(1208,136350717378613),(1210,139100369076372),(1211,1080961228623568941),(1216,3166831053069703132748883200831401373210902534),(1221,107598382910851808959569965),(1222,9297969744649518538776),(1224,130854166012006),(1227,1080995318114664551),(1230,1080995317913362535),(1232,77380144776888824685133920),(1234,846786653761943454492775669791),(1236,65289927142860925175013524),(1237,139104731226293),(1239,117111478624409),(1240,102762421346443917250895892),(1242,3763523139640452431888),(1246,309521584181274926798374248508),(1257,959350843336982624),(1259,3791270979592454923379585587350416290236907524),(1262,9334876743595215650840),(1267,13909331477518141128740),(1269,9076793500193768792262),(1273,16980582502),(1281,13872496543863264780361),(1283,1085482421980717152),(1284,140754200232151),(1286,954847243641978908),(1291,990910129817288800),(1294,135252212498490),(1301,1490998),(1302,61151749790195932987001024692961976393),(1305,990910679572709445),(1307,936841641494454412),(1308,12282404908),(1315,16710533164),(1316,7261711762037355160627880752193637),(1318,140754468823084),(1319,2039934),(1321,14362935495),(1322,13490266257),(1326,1474612),(1328,38387564200851426981093421),(1329,93091900251237576618647572),(1332,20771662155537440301522509057554415676),(1333,36574359983910066019967024),(1334,7416487432919978786868),(1336,314474553374925539116661047341),(1338,309517654065484471736702574617),(1341,99136086609449551411879961),(1343,1153060605579829292),(1344,309519165960682791220285775897),(1347,1139548158973935712),(1349,1032479775680835256241600561188),(1354,15237848374478862467139),(1355,1153024870512328767),(1357,140750038966316),(1361,107599010140682713744089156),(1363,9445732885816805687392),(1365,812119194395164532798566768648),(1366,2292174757820739162940200003551238),(1367,299617156988159729041108475940),(1369,126035128849273409461657641),(1370,1736788),(1376,100065759666229),(1380,2031736),(1382,10200997929),(1384,2576128492272046993798200480104454),(1385,1153060607593193516),(1388,12544222867120810532893),(1390,32702415033070578003093229486564827089663913148420),(1395,38388006990259342935556143),(1397,38387564200851425773183014),(1399,990910129817165977),(1400,940942028866989159237881798692),(1402,15200585546629831491620),(1404,299617156545419860722665988132),(1407,37782916638933249178353690),(1414,118210050842777),(1420,1328587180855132166),(1423,1010273924621969207202721513538),(1424,9298136362446528184406),(1425,1139527266642329749),(1426,1153058407294640230),(1427,69288200038047991198418368947961536532),(1432,16845856894),(1436,113947936783036768215277636),(1438,1139540462862303328),(1440,99516003336216),(1441,126035128849273408454991901),(1443,106389051217824416216113181),(1445,117659958976631),(1446,963853891261964377),(1447,106389641527145573267013661),(1448,8458014897930269614547881758629894),(1450,500915750973237376465208421054021623857158),(1451,14811038588914364519153670),(1453,309521584181328966144806576173),(1454,1711436585125765165),(1455,3449141),(1456,13134590743870720876589),(1458,1153060609606910133),(1461,262470491963644302907209203716),(1463,3416405),(1464,3481957),(1468,7379521872338403115080),(1469,1638472),(1470,3383655),(1471,12396865092260781981768),(1473,92918463922200),(1474,117110136520857),(1475,117110270763161),(1477,3416445),(1478,3121461),(1479,2474709017822220544144454808125460),(1480,963863239258193974),(1483,11812544551),(1486,1841997538375368710),(1488,117110606307481),(1491,12618144956902162473030),(1493,609132695986992827071574098068),(1494,1153054008375959705),(1495,309521886412716319656584380466),(1496,9076798001594171441305),(1497,3547445),(1498,14093884496544566927422),(1499,954846692007223385),(1500,279804977834523939713377796104),(1501,7221379652282700511306904238661652),(1503,16980090932),(1504,1139539912636670048),(1506,999917878962077875),(1509,3449209),(1510,14093884496543493054526),(1511,12617965749),(1513,3383679),(1517,14161453204),(1518,16980025492),(1519,139102516584601),(1520,1085467026267045932),(1521,16980074677),(1524,14093884494345543704638),(1526,135253218680934),(1529,309521885637935054162676383776),(1530,7969961806681815064724),(1531,38387896323316145659297880),(1532,972894631594459205),(1536,8377170021391626054010497508630629),(1537,262470491963644309505084358662),(1538,1720444882952609847),(1540,140754200223957),(1541,1112506218566819993),(1546,977365239832690760),(1548,7933059319032997683348),(1549,132503030735001),(1551,107598567364772951415431209),(1553,16711360608),(1554,1523770),(1555,3449189),(1559,1153054007906009132),(1560,140754200109209),(1561,1532085),(1562,846776245948989464),(1563,54503702640835042062978554688285376516),(1564,1376296),(1566,1482810),(1567,2474709017822220544142805876269106),(1568,139100503318572),(1569,97318121373740),(1570,1711436585125765173),(1571,1085478022457532460),(1572,1966192),(1573,12080586777),(1574,102763159216205215224274964),(1575,65289373781070560779034777),(1576,114852565098906732856778781),(1578,279805582444985181619504750612),(1580,16577388646),(1581,4103509998749566693001990584835884055947100166),(1582,38388007003775090223915053),(1585,1135009364772757533),(1586,34155881083312061513310249),(1587,3416421),(1588,279807698323495990643430916169),(1589,12483289211),(1590,139104932667545),(1591,2576145827663652890332513010057222),(1592,1135037413527871533),(1596,13872496543862459375689),(1599,1153025970359574572),(1600,972870438513442961),(1602,124826203092707527279206455),(1603,2109620692288900978903601092263956),(1607,11812544521),(1608,37178933551661625973080100),(1609,13134626772667739963428),(1610,12080840825),(1611,1245208),(1613,29017319088586640263872516),(1615,100617461858348),(1616,129359674893746038485884964),(1617,1153024320755990572),(1618,14020097521898190503981),(1621,102816619503718),(1622,1121499123364397100),(1623,792729753027149926),(1624,111225787599528249327460393),(1626,15237582615369187237914),(1627,1080994217999425581),(1637,14093884491596093177915),(1639,38388006945223344514359351),(1642,14093884482798926413883),(1645,12544222866021097381913),(1648,34156213151735780800331821),(1649,1085478022457639065),(1653,860284297596444808),(1655,12214804533),(1657,3449173),(1660,9150611980239077974053),(1662,103367511432038939215175702),(1664,1711437685778645052),(1666,107599010140683813456879657),(1668,1139543209426624665),(1671,110512731136153),(1672,132504641413273),(1675,1720444884026351671),(1676,1153060609606779061),(1677,107598567364772951415496749),(1679,1697925787183579196),(1680,309521886523486867637536489532),(1682,1126003273486491802),(1683,3383639),(1684,4685981958111746170921),(1686,103367843486943064869093398),(1688,38388006927212796845662253),(1689,1693419987928932440),(1691,16980598910),(1692,12544740816812287483957),(1693,968378385771675801),(1695,102762421346446116274118676),(1696,12544240881519320178708),(1699,102762421346442267177754644),(1700,102762421346442267177951261),(1702,107598567396306945705582628),(1703,139104933036248),(1704,11437553315291882373142),(1705,16980582646),(1706,13134568225872584286281),(1709,12544457057050414456914),(1710,1153060606855192764),(1711,16980599033),(1712,299617156803705809000379121700),(1715,139104932823227),(1717,959370086871089305),(1720,108203546837467422882717769),(1723,945881095376874730880709836847),(1724,55313042265356193239851081),(1725,13208332683068834390054),(1726,309519165960714326864380264496),(1727,309521886228293921512698118192),(1728,15532644956004581916740),(1730,12433402761948549922820),(1732,2535603290470436162648534027829268),(1734,12544339963460102823956),(1736,7969898772232433639577),(1737,594275903767849269054329856054),(1739,9445723872020011360352),(1740,309517654655852345188011106340),(1742,1603340847951945795),(1743,124826276785104381853261853),(1744,1085478021920243808),(1745,972894630655205524),(1746,564565947767651419570452988041),(1747,1711436584052023349),(1748,1135007171857055797),(1749,37783433305408145155653652),(1750,277330608654923735874344075280),(1754,14020097521897922068509),(1757,262473817026188621641226010630),(1759,17181909175),(1764,207996898847158477818741964804),(1766,13872496541113680330839),(1767,120960776315028),(1769,14093884498194169839678),(1771,11363757331797655191572),(1773,1085478022457639057),(1775,17249017982),(1778,995414278663643334),(1779,1153058407226867766),(1780,10200981545),(1787,103370499912665271219429398),(1790,14093884494344469569567),(1791,111225861386506195044180016),(1792,12544222869320035377172),(1793,13134590746069945851940),(1796,32519671564290554878401720823532250727829821587462),(1800,14610330273066020192322),(1801,1126003273486491818),(1802,7971868421699069449160649796501540),(1804,14093884494345543311407),(1805,20771662138204163540961468759979401222),(1807,7727912532637671866965966688362585),(1808,12148170806),(1810,761192459732680849),(1812,16980041909),(1814,140754200232062),(1816,103366375415956),(1817,17249050750),(1819,15237830327094399754299),(1820,106389641527147773028442129),(1821,13134568226422339739683),(1822,14462819345579271913478),(1824,37782916774040687840886804),(1832,1531274456747122755),(1834,14020088513050473832525),(1839,17248952416),(1841,402943173672859391269022351191967659212808),(1842,1032473428561955796012945801221),(1843,10201538601),(1844,7822239172075402272789),(1845,30529029805961730265759748),(1846,20771662155537440301522509057554456636),(1847,13134568228071808999492),(1850,13134563722822712401961),(1852,309521886228302930912586891324),(1854,20771662145633012960815346511126167597),(1855,102763306790157805840179220),(1856,12148170810),(1857,12617949242),(1859,106390084321065884673318929),(1861,1108016362499154022),(1864,309521885785355860172880551948),(1865,309521886228275893918706802729),(1866,1032474637598514425730978979908),(1867,14093884496544365551703),(1869,107599010100150317097525289),(1871,309521886228262385869476298788),(1872,309521885896220999688657412137),(1873,7896017178007041646644),(1875,309521886228302930912586727472),(1876,314474553079809162984064254000),(1878,102763306790159455309299732),(1879,9261373532570816012486),(1881,968391031362732127),(1883,881516071130456509336536031252),(1884,519972560441794387891505622361117085007878),(1885,68916889258320926755881160),(1886,7951650389209365051915210374381574),(1887,309521886523486864888958820437),(1888,309519166034501308108228821040),(1890,68916889258322026468835528),(1892,1135009372893569078),(1893,59152755433118627688743013153593409540),(1894,7859258841836089974932),(1897,1711436585461309485),(1902,2190757759251544686370865824809028),(1905,519972560543223766163619605086582148825094),(1910,1153060607526346940),(1913,38387564223370526038818852),(1914,2535603290470768222057908778074148),(1917,12544200349672429264915),(1919,140754468831419),(1920,309516143387856812470385877033),(1921,990910679707459780),(1922,13872496543863264682057),(1923,107599010140684363212816420),(1926,106389641527148872540430368),(1929,972894630655205529),(1930,37783396461468940426248280),(1932,13208440776058035019846),(1933,119989097704049228950732823),(1935,125357748953229),(1936,963870387895713817),(1937,309521886228262383120697229360),(1938,16711868629),(1939,106390084249006641569308697),(1940,111225861386506744732852297),(1942,14093884498192760496190),(1943,136905708183753),(1948,2535581007550171788191001263603741),(1950,12214804521),(1951,118210989776998),(1953,140754200223897),(1956,819738698622246936),(1959,38388006967746293205270566),(1960,314473646385435442063948152894),(1961,136903761911904),(1962,9298276037813899034733),(1966,1693419987123494985),(1970,11678261344),(1971,309521886228262389717431394345),(1975,972864940955304072),(1978,968391031162069145),(1980,1338767792904755858476653420265476),(1981,7221379650771543236786418746949652),(1982,954846692007116855),(1985,1139543212849496233),(1988,954846687443263509),(1990,12618536781614682906631),(1994,9150611997834485768276),(1995,136351656091689),(1997,93394131737694472273100836),(1998,107599010140682712871411717),(2002,139104932954299),(2003,8117414157133011845148),(2006,13134590746619634556964),(2007,139100771754132),(2008,38388006967746293205008432),(2009,1393962652311525052474366037397012203276894229),(2010,1153025970829336672),(2011,13134644792563942072356),(2012,117108257234972),(2013,2150123604822501335320604474130436),(2014,1139514072100053088),(2015,954863188640956441),(2016,1153025969554194590),(2018,59157542131308132142980326755477463046),(2019,12147957788),(2020,7221379649562506696173298448048133),(2022,7859218291844841676948),(2023,14093884482798926389303),(2026,106389641527148872540069905),(2027,136899466346592),(2028,13872496543862660800585),(2029,1085470876571607136),(2032,1085471975613341792),(2033,309521886523486867637536563285),(2039,117110136283160),(2041,139103053717532),(2042,139100368306200),(2043,13134617770966043172905),(2044,107598567396306946577735716),(2046,11274723353),(2047,9187586551325960511590),(2049,139102516584472),(2056,1108016363505762406),(2062,103367843595034403728433174),(2063,9298113878530835587125),(2064,990910679573102613),(2067,905319193217540233),(2069,118211795673241),(2072,13872496543862459400233),(2079,8006850782430895980628),(2081,846776247694598228),(2084,309521886523486862689130184764),(2087,972895729294401689),(2091,13134644787066249257001),(2095,972895729764196505),(2100,13135108667724278554660),(2105,116556353511513),(2109,38387564200851425169113133),(2110,103366240968732),(2111,102765631458217310636646482),(2117,1603406818917769252),(2119,16980025402),(2125,13134568225872583958569),(2131,13872496543862660702281),(2132,38387896323316145659248702),(2133,12214247465),(2141,117110136283164),(2142,7261417110544425563686476643295270),(2152,9187442419645075996824),(2154,968378385771700377),(2155,57430839444748549134696472),(2159,855784546662424678),(2161,703179261901438377002587602964),(2162,13577744952702140252264),(2165,940942028867007175288410570788),(2167,107599010095646715792498733),(2168,309519165702428374188352053273),(2170,136903762026592),(2175,69956870540146216128191507422349918228),(2176,107901315382563765589041225),(2178,107599010176718108034105380),(2183,14020088508101261893661),(2187,309521886043736398336889167897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x365a2d9c06b125d 0x16d426a47fd88e2 0x29620d8c4750362 0x6c42a2493385e2) (w 0x6c60d987dd06e2 0xcf43ee81b31121 0x24f6175892e9123 0x6c61b8844f0361)) (q (w 0x1aa49ec93d1871 0x173c1cb494186da 0x250e0d987dd0b72 0x9f4145863b0d75) (w 0x1ee43a187590512 0x250c3f28a2b095e 0x22444a081b30fba 0x9f649e8c97125e))) (q (q (w 0x148c55a807f14f9 0x2bfa448c4d70a32 0x180c025804d1f76 0x57c74887350c02) (w 0x22440d88a8d04ea 0x267c53c89411f8e 0xdb44228a771d92 0x1a7c49e835306ce)) (q (w 0x9f40e7892f0cc6 0x3f1c52b41b19216 0x20147518d20908b 0x3a7c0af8a5f0e4e) (w 0xc5419f8a590f16 0x8242c78393156a 0x24bc3ee82f1108a 0x9f40e781b3127a)))) (q (q (q (w 0x299a2c7c1b11216 0x1142028a5f110e 0x1e9414181e10cda 0x29bc170827b0526) (w 0x21141c98397067e 0x24bc3ee858f05e2 0x73c0d9869f127a 0x1160d8890b04fa)) (q (w 0x435c055811f1055 0x3a7c00a80350376 0x1804301804b0f26 0x25e439a87330746) (w 0x88c55a80cd040e 0x784429815f1106 0x1b7c3c1891f05ba 0x7dc3a28379054e))) (q (q (w 0x1c143668a2b0eaa 0x9d45a18877129a 0x73c331869f0fba 0x1c5444b40358652) (w 0x3f8413d87a50b72 0x31220afca8d1122 0xa9c16e80e104f6 0xd40af875503ee)) (q (w 0x242c33181b1008a 0x30e413e893d125e 0x24bc17a8003192e 0x11d42f68aa6806b) (w 0xd601a8c38808b 0x2c52070c649024d 0x3f020afc9f11fae 0x27a20d8c9f10366))))) (q (q (q (q (w 0x23fc07589ef09b6 0x6d426b894513f6 0x273432a8ae083ef 0x14642928b07158e) (w 0x27a213dc909128a 0x23fc07589ef0caa 0x9ec4fd89e5131e 0x23540af812d03ee)) (q (w 0x30942da8545036a 0x16e43f887dd1946 0x27ea0afc42314ba 0x3f040d985e30f02) (w 0x242c2dc87dd02be 0xdb404f8fc082bf 0x3b471241f78fba 0x6d41ec894481db))) (q (q (w 0x9f6168825e84f7 0x23fc07589ef13d2 0x9ec4fd89f113c2 0x1a7c2da87dd0a8a) (w 0xd42dc81f702be 0x38b44fd415f9216 0x57c7e081b30bc6 0x57e2dc80350fba)) (q (w 0x23fc54186910ccd 0x158479082e50582 0xc5419e812d14ba 0xd43ee890b11aa) (w 0x1e2c2a2815f0b6a 0x12820fbc367184a 0x152455a8ad70c8e 0xb0447f80eb04be)))) (q (q (q (w 0x9ee3ee8b151e42 0x2974172834514f9 0x3ac55a8203067e 0x9ec564820391fe) (w 0x30943c581f711aa 0x242c3ee83670a8a 0x16e42da80350fe2 0x178c3c0415f82be)) (q (w 0x7de2dc87dd1f82 0x2b22168c6e90951 0x57e01a815f03ee 0x1fc40af809f0f71) (w 0x25120afc0350b72 0x27820fbc1b50a4a 0x27c44f789e904fa 0xb0434888ff0fba))) (q (q (w 0x7de1f981f701d6 0x3efc10186670259 0xb0434888ff1e42 0x80c13d427d87e6) (w 0x19640fb827d018e 0x30943f888d50f16 0x1f741b383710a8a 0x15ac16941f787e6)) (q (w 0x6c60d889ef13d2 0x2bf456b856b1cd9 0x80c3338ab48407 0xe5c03781ad0362) (w 0x191c31d84d70cb2 0x308c3be8c25133a 0x1e0c598875904be 0x1f740fb87e50fc6)))))) (q (q (q (q (q (w 0x3ac47f89210052 0x6c61f982c10d22 0x1f941cb87591339 0xdb404f84af04be) (w 0x2b243ee80290362 0x57e485803502be 0x12940ec80fd0fa9 0x20ec09b83b70376)) (q (w 0x86c10b89810606 0xbfc18081890432 0x25f443f80a110ba 0x1ed4679897312fe) (w 0x1e2c059856b0056 0x2c62015c69f053e 0xc0410b81bf023a 0x1cfc0e240a185fe))) (q (q (w 0x2cc4198884b0fc6 0x68c22840fd8fba 0x2e4209bc3930722 0x29da0c4c9f1052e) (w 0x2b043bd8a8316b6 0x2d6c55a41b185ce 0x14640d88a5914be 0x1dcc0b48909128a)) (q (w 0x1fc42a48b4b036a 0x3b20d8c8d5025a 0x1fc429787e702a2 0x14644938a5c81db) (w 0x11d425484d501da 0x57c3b981b11892 0x16d40da836d06ce 0xdc43f885490f42)))) (q (q (q (w 0x15143ee803511aa 0x1fc43b985490ac2 0xd40af836d06e2 0xfec36a40ed8fba) (w 0x2ad4273877e82a3 0x5445338a5914be 0x6fe5a587730fd6 0x11d438f823d192d)) (q (w 0xdc43f885450fba 0x1dcc4848168838b 0x80e26b894483ef 0x30943c58d211582) (w 0x14644a242199696 0x6fc10c89df047b 0x242c0e28c4903ee 0x6d41b8836d06ce))) (q (q (w 0x1f7446a833d062a 0x86452e41bf8a8a 0xcf42b081be838b 0x16d41b6815f0ee6) (w 0x1f7401a88d50f42 0x12ca0dfc0ed0a8a 0x1e4c2b589f10406 0x8f20fbc65b1696)) (q (w 0xd7c4f44203836a 0xf7c5c1421992b2 0x2ad410189e30432 0x1a7c5a581b503ee) (w 0x8661768ec883ef 0x86469082ed0ec5 0xd4418a8b4b03ee 0x110402c41f791aa))))) (q (q (q (q (w 0x1d1a10cc7f10fce 0xbb471082c3094e 0x135410c852f192e 0x312423a84a90e3e) (w 0x3b40df835103ee 0x1f6c3d087d911aa 0x1dcc48587dd0b6a 0x1fc41b6836702be)) (q (w 0x15140da803506e2 0x151409688d481db 0x6720dfc7dd006a 0x5a428681a102aa) (w 0x1dcc0d888d50a92 0x39f45bd41558fe2 0x3094409878b063e 0x15342458581156a))) (q (q (w 0x11d42fd8aa709ae 0x6fc0aa8c4901c2 0xd9c0af87dd1216 0xd41b8836f06da) (w 0x5560768545036a 0x235418a833d0389 0x67662481b51216 0x1c0c36680e90fbd)) (q (w 0x114c3db897b11c2 0x1da404a85fb0a9a 0x14040a88a5c812b 0x235418a833d012a) (w 0x312432d8691033a 0x57c01a87dd1216 0x15140da836d06ce 0x1fc43ee804501da)))) (q (q (q (w 0x15140da803506e2 0x7dc485404581da 0xdf403f89e881d3 0x14342848501156a) (w 0x196c074809509ae 0xd9c0af80350fba 0x3b42a281b506da 0x114194890b0d3e)) (q (w 0xe42b8409582aa 0x2df431981e10416 0x30943c587b512e6 0x17fc55386cd0a9a) (w 0x38423a830b0e9a 0xca404a8c49024e 0x3b40aa80450d3e 0xdc42a287f1036a))) (q (q (w 0xd43ee836706da 0x1160af87731216 0x296204ac1ad072d 0x2e2c5ae8af103ae) (w 0x253418a833f18ce 0x3f4366884f0726 0xa143f885b90fca 0x1f740d6809504da)) (q (w 0x328a04ac6910cb6 0x15ac42a40e9850a 0x3edc887856d03b2 0x319c5c58bcb1eba) (w 0x25344a7878914ce 0x3a9c487857719c2 0x1f8c3668641109e 0x1fc410785b90fca))))))) (q (q (q (q (q (q (w 0x1a4432d826d051a 0xca459887dd1866 0xe5c0d9816881db 0x30cc07480ed01fb) (w 0x3a604a87730fba 0x1dcc1428c7f01f9 0x2f2c45188f281fb 0x25344a787251716)) (q (w 0x1f94366884f1d4e 0x9b43f883510b72 0xd43ee83970726 0x1a440af865b008a) (w 0x15c20a8c3291216 0x5440d981558ee6 0x242c04a80e901fa 0x1140af80350fba))) (q (q (w 0x30cc7f08168812b 0x5a2074c28f0ee6 0x3f63ee877318fe 0x3aea0cec7410fc1) (w 0x2ad423f81b18876 0xa7c3c5807f187e 0x27c44f089e313d2 0x1cf40ce41bf9216)) (q (w 0x29f403f8ab50362 0x1c7c07e81bf05da 0x16d42f185e512b2 0xb440d6817f0fca) (w 0xe147f083970dd2 0xa3c09380e101d2 0x1f7448580951892 0x1fe022815f006a)))) (q (q (q (w 0xa3c62480ed02a1 0x240c04f87b9050a 0x242c0af804500fe 0x1fca01ac003006a) (w 0x18d456440458ed2 0x2561fa82ac80ff 0xab2070c6c91215 0xfd436240e9949a)) (q (w 0x19ec36240ed9dfe 0x1baa07ec7bd07ea 0x3f42ed415185b2 0x1a9469b87dd0f7e) (w 0x16142a5415f806a 0xa240af81f882ff 0xdb42a281b50732 0x17843df415f8fba))) (q (q (w 0x1f741c981370fca 0x107c36241379a6e 0xe641fa8289033b 0x15140af81b516ca) (w 0x1a9469b87dd026e 0x19c4134415f806a 0x57c1a085b28363 0x354c4b841bf806a)) (q (w 0x57c1a08a5d00fe 0x182401a81bf0eaa 0xd40af834114ba 0x23542a2813680ff) (w 0x205453e41378fba 0x24240c482e71506 0xab20afc1b30046 0x1a1421980a302a2))))) (q (q (q (q (w 0x1da42da850d0342 0x312469b815f0ae6 0x6cc28f80230d4a 0x4dc1a080cb184a) (w 0xddc3ee8c97060e 0x4da0a8c36f06e2 0xd403f8151177e 0x39a416c41519216)) (q (w 0x148c6c8415f85ce 0x18c76e8a5f0756 0x2ad453384dd0902 0x1eec2a6815f1336) (w 0x19042ff83dd132e 0x9fc2dc87e50fc6 0x54402283970fe2 0x6cc28f86951a6e))) (q (q (w 0xc1c0658c251892 0x106435280e10fba 0x4dc1a0890b06ee 0x1fc01a8c970046) (w 0x24244a2844a808b 0x10d42fb85b90b6a 0x14642f8857f0bfa 0x325c01181b3008a)) (q (w 0xd43528d370fba 0x1904332404580fe 0x312452e82d900c7 0xccc61284210d4a) (w 0x4dc1a080cb0ede 0x5443b9856082a3 0x1ee20a8c1370682 0x6263ee84af104a)))) (q (q (q (w 0x62402281511215 0x54601a8d3700fe 0xd040d0c8ff0ac1 0x34dc03f8189026e) (w 0x54601a8151008a 0x242c3b782d914b9 0x27c1c181b10342 0xccc61281511eca)) (q (w 0xd0406580450842 0x1a9403f8c49026e 0xd63ee80351a6e 0x11620390270131) (w 0x34ec073837b0bdd 0xa4546407fa09e 0x16746dd409f951e 0x4de470885081cf))) (q (q (w 0xfd43de88a90f7d 0x6266878a7c82a3 0x29a44bc872d1b01 0x131438141a18f6e) (w 0x3a520dfc45f1e1a 0x169467e41c5876e 0x3441e8416382c6 0x384412540d184aa)) (q (w 0xb41ea89b5118a 0x117c24884b107e2 0xb6277865b0762 0x36ea0fbcb4f1b91) (w 0x156c0ee420b8d9e 0xec42488c671d2a 0x1fa20eecb6f09de 0xc3c53e420f9a6e)))))) (q (q (q (q (q (w 0x324468f42198756 0x14746e7423d8eee 0x846675821084d3 0x2b8459d845f1e71) (w 0x358213dc6f50fd6 0x12ca13ec6490e9a 0x1594148429789de 0x9f2148c69f0652)) (q (w 0x1a540eb82ad9172 0xb461c38cda8587 0x22d443782ed01a1 0xdc05288b701fe) (w 0x1a6c16884fb0776 0x24744708613169e 0x2df44168b6f18ce 0x25ac4b481c903b2))) (q (q (w 0x9f44b0896d12c6 0x1a5427e81911a66 0xde3a685ff0cb6 0x29611c81390609) (w 0x1360268455085d 0x72411b807d0549 0x29409c811d04ae 0x134398830505fe)) (q (w 0x22144148d470172 0x1cbc241848510fe 0x248c496892b184e 0x157c2ff8d551dba) (w 0x1e5439c404d8762 0xe5a03ec48303be 0x296147879f0422 0x32c1c988cb0fe9)))) (q (q (q (w 0x872068c18d1c66 0x377c61840ff864a 0x3fc7e68b068273 0x309c31c89790146) (w 0x1a540eb8b61064a 0x8747e38a5c843b 0x29462481391676 0x344011803f031a)) (q (w 0x2d540b0838e843b 0xc5411688e106ce 0x20c43c4896914b2 0x3f8c699827d0a7a) (w 0x1d3434a84ef0aba 0x5861618a5b1336 0x299211bcfb91f99 0x3f1c1618a7302c2))) (q (q (w 0x3124068821d046e 0xfc011818d014a 0x4e609c8ac8814b 0x312409c82c314b9) (w 0x58648580351a22 0x16f40f187f1172d 0x17fc3f087e30d9a 0x8763b48c491216)) (q (w 0x346411cc43f0339 0xa967198d3716ca 0x58c2d083d115b9 0x6ec461883b168e) (w 0x22bc0a783b71c72 0x2df45b78e95123a 0x27445658a911a4e 0x258c4b581c903b2))))) (q (q (q (q (w 0x34cc13e829112c2 0x1a542ff855f09de 0x2ad40b1c74d0c8e 0x58415283df0046) (w 0x242c0528d111892 0x1482052c139006a 0x2960b080a5074a 0xe5c22782830d8d)) (q (w 0xb8c547813986da 0x1e7c09c806a82c3 0x4e6052890d031a 0xa0e71980cb0725) (w 0x353a09cc1391891 0x2a3c168c9210a4e 0x17c07f8a2e85a7 0x2a0a16eca3b147a))) (q (q (w 0x96456442e180be 0x1ac03f8a6685ff 0x287c32984d709c6 0x63409c82ff0586) (w 0x1fe05280351216 0x5ec14986c7080d 0x34dc1a8413986da 0x4e437481b70e8a)) (q (w 0x2cd43cf8293975a 0xb8c04f875504b2 0x28f2181ca5d07ca 0x11e2168ca3b05a2) (w 0x1b3467042d385a6 0x2cec7198d370e8a 0x9d417182d304b2 0x309c4bc87d305a2)))) (q (q (q (w 0xb4652e830316c2 0x30e2149c7550525 0x42ac52e42d3814a 0xc1637481388607) (w 0x4e45d681b706a1 0xb420dbc7550f3e 0x1e7c149430b85e2 0xb4c181830b14de)) (q (w 0x242c01a80a500fe 0x299c1b6905e8527 0x194c26b84e300d6 0xb4414982c3143e) (w 0x29401a890b00fe 0xdc447a854480ff 0xc742b28f008527 0xc0e12c87ee85a3))) (q (q (w 0xd04185c8e51e79 0xb4453b430f9c66 0x1dac2df43459522 0x1f84037c7e500de) (w 0xdb419d8139060a 0x1b417583450eaa 0x1bfc82b436f8f3e 0xdc634f83290aca)) (q (w 0xb4c187836f166e 0xd44858fc70606 0x442181c07f014a 0x16bc2a28089004a) (w 0x63441f83930732 0xd044728a8f03ca 0x302c2bc41119c66 0x18bc08881510a56)))))))) (q (q (q (q (q (q (q (w 0xd041fa80fd0d8a 0x242c7198d3716ca 0x28ec18186f5006a 0x446052807f04b2) (w 0x25e43e98b5d0c61 0x44459d8fb7184e 0x29401a8a3b039e 0xc0c34a807f04b2)) (q (w 0xd0449440a59216 0x38c451541119c66 0x2a420a8c33f107e 0x5443e98b170676) (w 0x138c17589790222 0xb4c84d8653184e 0x1fc1818695014a 0x311203fc0351216))) (q (q (w 0x43bc6128c2712f2 0x1fd459d83310d3e 0x24846a940a581a2 0x3440a8ca3b0223) (w 0x1fc418a87f483cb 0x45c05180e3190e 0x2c5c01285130232 0xec427680d707ee)) (q (w 0x2b8c59d8acb08be 0x234c34a81d701fe 0x37c61389791256 0x17fc5b0892316fa) (w 0xa640c68647011e 0x2b843cb8b3a81af 0x294136879681ff 0x309c4a78ae11676)))) (q (q (q (w 0xd9c1cb40a596c2 0x1e5c622826d184a 0x29402f8ad51612 0x253c4bc869501ae) (w 0x2960c68b61184e 0x2a4402f80131505 0x1c4a06bcac914fa 0x9b4612811786ce)) (q (w 0x2b8459d8797188a 0x8c06b80a51bbe 0xd40c681e505ba 0x253c4bc869500fe) (w 0x2964858b61184e 0x226c0f2cda50425 0x2c1c57084d709c2 0x1cf424685b085a7))) (q (q (w 0x15141cb819f03ca 0x38cc01a848f1902 0x20e46dd41e59a6e 0xb761e78627090e) (w 0xb4c0f28507162a 0x242c32385ff006a 0x796583807f15c2 0x117c0f2826d0e19)) (q (w 0x1a5403f803515c2 0x191c2ff8b7d01be 0xb7481f41e59216 0x353c56a84d70a26) (w 0xd40f2892100be 0x17fc5be80df00fe 0x2b220f2c90b0c8e 0x2ec05481e505c2))))) (q (q (q (q (w 0x1a0416c86790146 0x23c0118307184a 0x253c49588d31246 0x2944858b61184e) (w 0x5447198a5d121a 0x2cec6a487d682a3 0x2943e9815115c6 0x24ac613882912f2)) (q (w 0xd4485890d16c2 0x1d12052ca5d00fe 0x253c3834151860a 0xb8c22f8c27151e) (w 0x2b8434a8b6104ea 0x38cc69b81110fde 0x193452e807f006a 0x5820f2c90b014a))) (q (q (w 0x5860ff8b350f3e 0x13b434f83250341 0x2ad459b855d0762 0x3e5a16ec02900be) (w 0x2cd40b0818d036e 0x7fc52e87f905ba 0x293c07f41618c9a 0x2d8413a8c27129e)) (q (w 0x297405281e502c2 0x29603f80351216 0x29407fc2e712b5 0x5840a88a2082c3) (w 0x312469b8e3305ce 0x70c4964161814a 0x2dac398810503ce 0x69405580b90e32)))) (q (q (q (w 0x233402686a10d1a 0xec410a807d1262 0x1d3432485ff0abe 0x13614f831d09f2) (w 0x54203ec16114b9 0x29bc0358d371c66 0x29403e81ff05e2 0x151410e8a6680fb)) (q (w 0x84c0f080391af6 0x287c386826d041a 0x25a43298b7d11c2 0x16a427c845f12c2) (w 0x1bd434a82c314be 0xd47198d3700fa 0x1d34485864900fe 0x14f45484039814a))) (q (q (w 0x219419882e714ee 0x2a4203ec4f90046 0x13e403e82e70522 0x1e7c3a6864916f6) (w 0xcc452c407d8046 0x13e4148853d10ca 0x192403e8a5f14e6 0x8f203ec79f0e9a)) (q (w 0x13e40eb869f064a 0x1f45148a1f147a 0x1f63a686491892 0x1a7c13e40ab85e2) (w 0x297c53984f9020b 0x1f603e81cf0156 0x9b452c818d022d 0x13e4535835f0522)))))) (q (q (q (q (q (w 0x1a541618a5f14e6 0x19243a6803900fa 0x1fc01a890b014a 0xe4460d83928073) (w 0x38cc152807d8526 0xe62052c0390682 0x63419f83931196 0x2c5c2af885e8157)) (q (w 0x2cec02f8f43156a 0x2734426411788be 0x1b3c1d0887f0ac6 0x840e481d90452) (w 0x39e45d7897312f6 0x159455a82231afe 0x45c009878b0fa6 0x309414f80ab18c6))) (q (q (w 0x191c34a85ff1866 0x82a010c45f0eb6 0x1c0c29b848903ce 0x247458a8d7b0c26) (w 0x2df46428c2711c2 0x25ec4be8c250a0e 0xb4c408897312f2 0x175c18a832d0716)) (q (w 0x2c1c5d080c317b6 0x377c4e68b3b0026 0x1d6c5bd845f0042 0x1a542ff802301ae) (w 0x2940ba8c490c8e 0x242c01a807f0072 0x10e42ca40219872 0x2bbc5d885bb1e26)))) (q (q (q (w 0x2ae01a87690a0e 0x13e406bc2910005 0x2dec485874d0c92 0xe403f803511da) (w 0x369408a4117814a 0x135c0618bdb0156 0x3f1c0b1829115aa 0xe403f826515c6)) (q (w 0x8c3a68649014a 0x8408b8c491216 0x2ac58b4115806a 0x35ec7e382911612) (w 0x1c34136820d03c2 0x2df463388e11aaa 0x117c4b0896312d2 0x1a5408a84f91406))) (q (q (w 0x99401a81171892 0x1924052803900fe 0x30e4010874d1216 0x1b41688c248043) (w 0x187459a879f11da 0x2cec82b8c27129e 0x3dd453e40ab95c2 0x138c1758ad515ae)) (q (w 0x2b8c34f827d09de 0x1ba08ac1cf04ca 0x4e418287e121aa 0x1be3cf875506da) (w 0x1b403782eb0689 0x41459b879f11da 0x2ac08a84f90ca6 0x840ff81cf149e))))) (q (q (q (q (w 0xd403f8039014a 0xb6461240219216 0x1be5278ac88073 0x1fe4f482e514f9) (w 0x2960108c9500dd 0x157c059814f13ad 0x45617989fc8157 0x4ac18687f111cd)) (q (w 0x1d541b98d250556 0x45e19883671662 0xfd45b281750339 0x234108412b8682) (w 0xa3c00f83910a8a 0x4aa09cc34111ca 0x5460528e331a6e 0x4e20b0c1ab0a89))) (q (q (w 0x6747338c391c66 0xfd45b2802102a2 0x34dc05283411c66 0xe440b083988273) (w 0xe4a0b0c33f02a3 0x1fc40b1c5450336 0x58619f8161051a 0x30e20cecddf1591)) (q (w 0x3fbc40841a582c2 0x6de5db8b4d091a 0x1a7c148832909ae 0x1d3432485ff13fa) (w 0x35a0e1c79f034a 0x70c27e874d0c92 0xa5a06bc79f034a 0x23444f741a58aba)))) (q (q (q (w 0xbb40e1c33f034a 0x192401a874d03cb 0x45c54e420b9216 0xb1c0d28a2b2176) (w 0x14f41058c39067e 0x192400181c309fa 0x35c62486950e9a 0x242c01080a50272)) (q (w 0xbf208bc03500de 0x8a47dd8c0302e2 0x92c6318aa50d9e 0x14a434d87030e1a) (w 0x23842b18c331e1a 0x25a40e4887f123a 0x117c008896112d6 0x64401b8d3304fa))) (q (q (w 0x27444fe8acb09fa 0xde34a86490bfe 0xca426b84fd036d 0x1a5408b80370522) (w 0x17fc01a80d71892 0x192409c80a50042 0xde037874d1216 0x35e19f879f0615)) (q (w 0x27f459b84fd0ca5 0x27e476983f8822f 0x309c27e84ef12f2 0x35c08b9057020a) (w 0x27f206bc1cf055e 0xdc06b837105ea 0x84052813900de 0xa0a010c0351216))))))) (q (q (q (q (q (q (w 0x49a01bc5450336 0x377c12f40a58042 0xfb206bc0211592 0xd402f810584b2) (w 0x1fc43a441178052 0x180c00041399ede 0x6de1778f488003 0xf2204ec09d0a81)) (q (w 0xdb4141420b8052 0x35c068818d00d6 0x2a0a068c0d7099e 0x7da106ca2f0046) (w 0x9bc11d41bf837e 0x6fc0c5813b1076 0x185434d86030376 0x2dc05490690c5a))) (q (q (w 0x319c48e88e10176 0x25ac4b48081110a 0x1ddc2c5896d12c6 0x312434a88b905ce) (w 0x23c0108641006a 0xc8c070890b03ae 0x34dc71980ef05e2 0x34406b8021059e)) (q (w 0x3122068c0d7099e 0xc94690413b814a 0x312434a8c910006 0xd445c812701c2) (w 0x75c04780d70042 0x34652e80d11216 0x2d9468c82cf0471 0x3440108e331a6e)))) (q (q (q (w 0xa7c05082d48317 0x6fe7e380d08143 0xa0fbc36d21bd 0x6fc515875103ca) (w 0x1e7c62480e10d2a 0x35c0c5803502c2 0x8406881f71216 0x5ec13f874882c3)) (q (w 0x8645a541e59f9a 0x4c0d281a10ea2 0x19ac57e41a189de 0x4e408c42138186) (w 0x79457e8511007e 0x1d447ec41398426 0x5ea109ca8315aa 0x2fd408c87f1195e))) (q (q (w 0x2b5a10cc5071b4a 0x2f6c10c8b4b1406 0x68409c82130186 0x1f4c4bc8bcb11ae) (w 0x1a5400183290aca 0xd40528c4901c2 0x7dc48580d70316 0x6860b0802101a2)) (q (w 0x7dc4fe82ed1521 0x6943a889e08427 0x37942ca421d86fa 0xf5c24685bb1276) (w 0xa444f884d70672 0x235c3a882ed1efa 0x13f47598f268473 0x8e44f08a851506))))) (q (q (q (q (w 0x280c4f4423991ae 0x29f211ec75105da 0x8e411e89e11502 0x25f45e5891d043a) (w 0x84c19487d312f2 0x3440fb80350342 0x35c07081610042 0x62c0528c490d2a)) (q (w 0x1f44ed40a59216 0x6861b690d482c3 0xb5c3a88a311442 0x7de24984ef034a) (w 0x2cda052c0a51871 0x2ad2109cb3b0052 0x3c5444f421d9d7e 0x13e464883290aca))) (q (q (w 0x8e6331869f039e 0x8f66ef8e331675 0x325a0c5c18b0005 0x29406b82f5037e) (w 0x12c0d288bc837f 0x3fdc701861b04a2 0x221461382330476 0x1e9c4bf897908b2)) (q (w 0x15943e982391afa 0x197c34a81cf0652 0x35c0c581bf04ea 0x8406880a50276) (w 0x165c010c0351216 0x4bc3b98168814b 0x35e028824281a3 0x173a074c36701d1)))) (q (q (q (w 0x4b40a88289006e 0xc01080379c66 0x29fc0d785448277 0x30e40c5ce330a3e) (w 0x2a3a0dfc021035f 0x38cc01083470222 0x44652e81bf05c6 0x38cc1a3818b00d5)) (q (w 0x1942088c0210222 0x1efc04a81bf8a86 0x248410783670d5e 0x243437a81690722) (w 0x108469b8e33050a 0x6fc2c840959872 0x10840978094837f 0x12bc0d8842c812b))) (q (q (w 0x18a0d8c36d101a 0x6fc3df4063812a 0x248410786bf0d5e 0x38cc4b88d370052) (w 0xd40ff80210842 0x2540d881b6812b 0x842108d371c66 0x8409d8a5d00c6)) (q (w 0x108406840638222 0x18e03181110042 0x30c45718c8f1771 0x2562af80bb050a) (w 0x20a46a4825915c5 0x744068c107112a 0x2a6c6128095147a 0x2ec11e8b3b0426)))))) (q (q (q (q (q (w 0x4466878ae2812b 0x25451e802308e5 0x29cc04a82f114e6 0x2cec6df8da8812b) (w 0x2544fe82f3047a 0x4ec0318a731612 0x18e01080351216 0x17c1a3818b03f1)) (q (w 0x29fa04ac0211c66 0x34dc719812f01d2 0x29747fe89210842 0x34dc2108eed0b0e) (w 0x25464b85311c66 0x18c001802114ba 0x192409380e080c7 0x3a620e8590812b))) (q (q (w 0xd2a097c1af192d 0x84211812f05da 0x4ee0108422825f 0x346419e83f501d1) (w 0x400c01b8e331a6e 0x4ec17a8021006a 0xde0318003025e 0x2343e8867d0449)) (q (w 0xd9c2a28263010e 0xa1419e8c7f0732 0x21e5e78a9080c7 0x236c0a8828513b5) (w 0x840ce808d825a 0x25604a890a81d3 0x8c4b184190eed 0x296c4ef8a1f0656)))) (q (q (q (w 0x1e7c62482bb0d22 0x3a42778095011a 0xdc01080350aba 0x1443f340959216) (w 0xe3c02984770a8a 0xa140c68fb9046e 0x1e7c51d89fb160e 0x3a6096808d1bbe)) (q (w 0x4be1b3812d028d 0x14c23b8051146d 0x25bc7dc82370a8a 0x4b450f8a6500a7) (w 0xd9c4b7413b831a 0x14a0a3ca2f153a 0x51c61c818d025a 0x3482029c18d025a))) (q (q (w 0x1e2c18d818b9172 0x312409d808f00a6 0xd9c097838e80a7 0x26340c5412f825a) (w 0xa1409789e30f16 0x14c4ef89db011e 0x3a4046879f1892 0x8401a890b012a)) (q (w 0x2b82029c0370f56 0x1fdc31b808d9a1e 0xa414583e50f36 0x1e0457040958dea) (w 0x1e2c6d58c151a1e 0x3a605d8013064e 0xa140748ddf0119 0x23604a8c490026))))) (q (q (q (q (w 0x8404681171475 0xdc01a890b0f56 0xc2408d90e2811b 0x5ec4bf822110ba) (w 0x3d544b787b7030e 0x2a6c6ef879f1476 0x2346128367065e 0xd42b287ab0042)) (q (w 0x23605d8037064e 0x276c4fd85930fd9 0xdc01a890b011a 0x1d408e8b56811b) (w 0x2561a985450602 0xe5c3f281870ba9 0x92c38186cd012a 0x2b5432e845f1e46))) (q (q (w 0x2b2402f8c31136e 0x25ec470897310fe 0x1a443db897d123a 0xa1401a85651216) (w 0x25601b878b0042 0x380c30a80b70001 0x390405486911c82 0x67404a40018d22)) (q (w 0x25601b83270536 0xc2409f86c10481 0x25bc0bd819f0442 0x2546128367065e) (w 0xdc3d58021050a 0x17c51740958dea 0x23448680951476 0x23452789fa811b)))) (q (q (q (w 0x4122046c05314ba 0x25609386491172 0x1e7c54d8c250f16 0x3a6193808f0aca) (w 0x45e04788b91061 0xc9c08b80e91891 0xd44858a5d0aca 0x252074c0370042)) (q (w 0x256193808f0aca 0x30941b3832f0721 0x31243cf80950f16 0x276c1938285022e) (w 0x159404680e913be 0x8401a890b00a6 0x17c1054053806e 0x23652e80a51592))) (q (q (w 0x117c13880011cf1 0x36743d58ae104f6 0x309c30a872d1a0a 0x159419387b712f2) (w 0xdc34881d1006a 0x2564e6890b0cbe 0x673c824b0001 0x2541ef83bb08b2)) (q (w 0x206c09e88bf184a 0xff401089cd1f2e 0x2a405b8a8b129a 0x3c1c6828d9d1046) (w 0x309c30a872d1c76 0x159419387b712f2 0xdc34881d1006a 0x204ac90b0cbe))))))))) (q (q (q (q (q (q (q (q (w 0x26dc54e8ad508be 0x377c02f82591536 0x341430a872d012a 0x25e44a68c271b3a) (w 0x1a441fe87b71516 0x1594193808d0cbe 0xdc0108035014a 0x64858a5d03a2)) (q (w 0x27ec6ef81591e91 0x146c07389e8811b 0x27c47018f071c76 0x2a46048c270efa) (w 0x27bc471891d12f2 0xff465087b71046 0x1a440468565064e 0x1fb46ef89210cbe))) (q (q (w 0x744000898f13f6 0x8401a8a5d011e 0x6029890b006e 0x2365c58c6721d5) (w 0x602986ab0001 0x54414481630b9d 0xbcc010819d025a 0xbcc48640538002)) (q (w 0x3bc4048a7c812b 0xbcc6df8ac8814b 0xb945648ddf014a 0xbcc193809521e2) (w 0x242c01a803700a6 0x54a000ca5d0002 0x14e7e389ef2176 0x840008349192d)))) (q (q (q (w 0x1e7c0318160812b 0x38846b54063867a 0x16240bd40e7841a 0x3a046b58147153a) (w 0x41cc01a40e9867a 0x4211833d1742 0x3fbc0a941178042 0x108c01a8117176e)) (q (w 0x62208bc0010042 0x7dc3a882850046 0x46e3488013034a 0x39c19087511061) (w 0x159419e811b01d2 0x3846248117192e 0x4211890b00c6 0xdc01a80950042))) (q (q (w 0x1f63cf807c80c7 0x35ac57e81a11505 0x138c17580e79c42 0x41fa074c33d09de) (w 0x1ca43d6897919e6 0x39a08bc1a50e4a 0xc8441882eb0e9e 0x39c740904281cf)) (q (w 0x312434880e9022e 0x198c2b2833d00fa 0x2540318c970846 0x44858037006a) (w 0x223c15f40358042 0x84000833d00de 0x2e345314001806a 0x8634f80bb18a2))))) (q (q (q (q (w 0x2eb4483836106a1 0x191201ace5f18b2 0x8c51e80cb0ffe 0x24346248cef031a) (w 0x2434178890d099e 0x182c1588496806f 0x242c2ae8ef507d2 0x22e400087850e96)) (q (w 0x83411b8c3880c7 0x22e43bd877700c6 0xb9c4b9869f031a 0x25e45e585a903ae) (w 0x1d2c4858325194a 0x24dc4f440638002 0x18c4ed89e100df 0xbcc1738c5d1892))) (q (q (w 0x32944bc8bcb0b52 0x1d2c01b890b064a 0x1dea031c001121a 0x1f6042836318f2) (w 0x397c03e82090419 0xb9c4bc8bcb0e96 0x41788325194a 0xa3c463407d9216)) (q (w 0x18c03e81690cfe 0xdc62e82f11892 0x448687731216 0x156c35081c4806f) (w 0xde01b8a5c80c7 0x28f203ec5390e35 0x1043bd8a91124a 0x448586490cc2)))) (q (q (q (w 0xe5a042c2e705e2 0x111c1a984b90dfa 0x2a423f820d0462 0x24e40b280a3016e) (w 0x30943408791020e 0x1ac3ff8d09051e 0xb9c179858b08e6 0x2ecc4b0887f05e2)) (q (w 0x1ae44b5891d12da 0xeac13e86a10bfe 0x258c6338c93073a 0x1d2c45c80850eee) (w 0x25648581d70002 0x1dec1328d790a75 0x28c23f820d1d9a 0xa6c083893905be))) (q (q (w 0x1ffc5d68333184a 0xeac04a8023147a 0xbc40eb85ff1926 0x25b45d9896105ce) (w 0x2143bb896318ce 0x43a5890b1172 0x21402080d2810b 0x325c17382f10002)) (q (w 0xdc48682f31892 0x212406d8900810b 0x111441085f51a5a 0x22742d18ae70596) (w 0x25cc5e983c11a4e 0x96c4be891d0aca 0x4d451040958f0a 0x5a2054c77b1a22)))))) (q (q (q (q (q (w 0x254054867f00de 0xb9c45c858b003a 0xbcc17886f71892 0x1a7c3c28c5d0aca) (w 0x1dcc0eb8323010a 0x401b874b1216 0x8c200eca5d121a 0x53c5b5406f8cea)) (q (w 0x242c2af8d9f03a6 0x7418940858002 0x3f845038720812b 0x76c147835107c2) (w 0xb9c72f80351442 0xbc44b98c4917a6 0x2543d58c5d194a 0x242c00e890d0002))) (q (q (w 0xd4201ac0370646 0x5a433f8fdb1956 0x2543d58c5d1892 0x24343b98001006a) (w 0x297400e80371216 0xdfc0348132803b 0x7c1c88be302ee 0x325c7e3801c806b)) (q (w 0xdc7148606806f 0xde001801d121a 0x2dea04ac0410005 0xbb45158c39126e) (w 0xcfc163883f192e 0x3afc0c286490cc2 0x1d2c00e84ef0aba 0x1e14485869f121a)))) (q (q (q (w 0x740de8001006e 0xde00e833f058e 0x157c2d4821512c5 0x274456581110153) (w 0x43a5890b0682 0x99c67140b7851e 0x28ac0bd804d16f6 0xe4461288b30736)) (q (w 0x1ffc1678307003e 0x2c5a00fc023051e 0x2a43718ae30cd6 0x7c4e88acb1522) (w 0x1d2c4858023016e 0x1c4458b401f8002 0x33c2d1847f1522 0x2143378951127e))) (q (q (w 0x39d476587311cd6 0x319c031814f1f92 0x2b8c43f8d9f16de 0x1e44054896112c6) (w 0x2b2c0e786632062 0xd0461c8aa513a2 0x242c00e8315065a 0x243427780010e96)) (q (w 0x1cc449f404d8abe 0xbac5114085863a 0x37c031887f010a 0x53c2ff896116fa) (w 0x19243bb896316de 0x242c2af80010e96 0x33c3d140b789de 0xee405b8a2114ee))))) (q (q (q (q (w 0x2a540518c4d1c02 0x2df406f806318ce 0x2dbc0a785ff12c2 0x1d2c324877712c6) (w 0x13bc485855f0002 0xb3c5d6806d17ba 0x1e3c6d640b78ffe 0x168c445866f0596)) (q (w 0xbac548833b162e 0x319c031891d1cea 0x40c4571896312d6 0x2b2c51e80a90cc6) (w 0x7c02680b713a2 0x43a5890b003a 0xdc2af890d09de 0x19ac488401f992e))) (q (q (w 0x61461c804d96f6 0x1e1437b86c309de 0x43a583291216 0x7c01b855f121a) (w 0x16641dc88408153 0x85c33a888908b6 0x24fc68b829f021a 0x1d2c4858d9f06aa)) (q (w 0x21fc2af8001121a 0x5e43b340b797a6 0xd941de81330202 0x36241d5847f00ca) (w 0x1db42af80a31d5a 0x278c19682c507ae 0x27c43b689e1016e 0x2a44c789db13d2)))) (q (q (q (w 0x24741e0814f1ca2 0x25e44be8bd319e6 0x1bdc3618a7112e6 0x1e141948db5030a) (w 0x242c00e801f0d3e 0x243427780010e96 0x1ca00fc0370abe 0xbb454882a714aa)) (q (w 0x2cc0818341162e 0x28f2032c1910abe 0xd04571806505ea 0x7c0598863003a) (w 0x243401b80010e96 0x9ac1ed40659216 0x3e0c39183910cf6 0x190a054c28f0ffe))) (q (q (w 0x1d46ed8dad0db2 0x2c5a05bc0011216 0x2a4415380b700e6 0x2a622980010152) (w 0x14cc13288f115ad 0x11fc2cd80a914fa 0x336c70084f10ba6 0x2dbc031891d1ca2)) (q (w 0x25844b1896b16fa 0x1dcc00e86490eee 0x218c07784ef0926 0x157c05981030e96) (w 0xdc17680650322 0x243400f80011216 0x2b8c49b8a908153 0x218c17680a90082))))))) (q (q (q (q (q (q (w 0x43a5801f0166 0x2a6485890d006e 0xbb417a8bcf1441 0x194054890d003a) (w 0x21640944065803e 0x504024800908d2 0xedc2d3885d069e 0x2fcc17c82ed12fe)) (q (w 0xca46da911714ea 0x40c032869f0f0a 0x7c0c880b310c6 0x1d2c48584ef0abe) (w 0x2601b8001121a 0xd5449f806f1a2d 0x9945e2401f853e 0x16542a18b851a1e))) (q (q (w 0x2bbc28384b70872 0x2a445ed86e3162e 0x44fe80230186 0x86458b4049851e) (w 0x30c5488bdb0dc6 0x27f4024802300cb 0xdc4868ab52006 0x12600e80090002)) (q (w 0x1be51e8bdf145d 0x324a054c2eb13b6 0x19bc633854d1466 0x1b644b186a10a3a) (w 0x6643bb827d15c6 0x2c5c2d184e31af2 0x30c15387911832 0x2b2c5848345154a)))) (q (q (q (w 0x1d2c196834113a2 0x192400480370002 0x7448581cf121a 0x1ffc5d68a2a816f) (w 0x2a441538d6a819f 0x2405b80cf1612 0x2a461c8095003a 0x24340008049192e)) (q (w 0x7a024c01d0012 0x1ffc01a401f863a 0xd045e7828f0682 0xdc001800101de) (w 0x12430b8049003a 0x343c56a4035921a 0x368a024c28f13de 0x184c26b83ab1fde))) (q (q (w 0x1a7c2ff864914e2 0x46da8979184e 0x2eaa04ac90b0652 0x140c31f81e907ae) (w 0x2b5a054c13913e2 0x405489e90432 0x209c45040a997b6 0xbdc57382cb0782)) (q (w 0x1b8c2d184e30b16 0x12404a8fef0152 0x1d2c3c286f7055e 0x24744b98bd30aca) (w 0xca40008db512fa 0x2a0a024c1ff1216 0x2a1204acad5126e 0x2545bd89370672))))) (q (q (q (q (w 0xbb45388f270b36 0x1bdc02484fd078e 0x24742b2874b0f0a 0xca40008db512fa) (w 0xcec54140499216 0x2b5446b82eb15fa 0x1dcc4f78f95145e 0x2de1b88c38812b)) (q (w 0xbac51486b71461 0x2a12067c0010dc6 0x30c76683ad091a 0x34c2d589f081a7) (w 0x235c26b83ab16f6 0x73c33185c70c36 0x25405b80cf1872 0x1d2c3c286f70d3e))) (q (q (w 0x309c4b98bd30aca 0x46da89791796 0x256024890b0652 0x28bc5148eb31461) (w 0xf1c17a8a711e4e 0x2474024809509fa 0x15946da86f712fa 0x2401a87850652)) (q (w 0x1d2c485801d006e 0x266248001121a 0x60c1bf40358302 0xe5c02186a3154e) (w 0x36842548813126e 0x12ac1478e5f08de 0x68c50b85c2806f 0x31c44d085f3074a)))) (q (q (q (w 0x11bc40980430a2a 0x2472f86a50002 0xd601a8c488093 0x2561d889e7214d) (w 0x192429e849510d1 0x48c15986dd0bfe 0x5ac6bb821b023e 0xa8c14f893f0602)) (q (w 0x26f44d68a9914fa 0x1e1434f80090ad6 0x25e46138cf310fe 0x2f4c6e9881d152a) (w 0xd41948ca512e6 0x2de000874b1216 0x12a405b834d1569 0x3f841a9881d0d9a))) (q (q (w 0x12ac3a581b30046 0xca4652897317a6 0x7472f828f0a92 0xd400081750012) (w 0x166c43540b79216 0xdc366853d0f92 0x124c7e289e90952 0x2f4c3a587850d3e)) (q (w 0x25e46138cf312e6 0xa3c2a48329194a 0xd400081751cbe 0x278c4f2898f1216) (w 0x2400e84ab016e 0xbdc43788a0819f 0xebc1f1801f04aa 0xe042ab86130392)))))) (q (q (q (q (q (w 0x1eac00e82af0bfe 0x2f4c5be887f0d3e 0x27944c78c2712e6 0x25e45e586610eee) (w 0x242c01a8329194a 0x24ea06dc0010e96 0x123406d83e108ae 0x27a442d857513e2)) (q (w 0x278c0678ab50092 0x32944b98bd3016e 0xa3c25585490652 0x397c00e890b03fe) (w 0xd400081750012 0x1b3405786f2816f 0x17ec2a6859b0f92 0x1e14291846f06c6))) (q (q (w 0x25cc5e981b30e96 0x397c7e38329194a 0x5d4004801d016e 0x2be48580350002) (w 0x5ac6bb81570289 0x186c6cc83b70936 0x40c41398e751c76 0x2a6451481cf0cc6)) (q (w 0x15ac4de89ad1552 0x21fc3a5869f0012 0x221442e897317a6 0x25e45e58c2712fe) (w 0xd40008329194a 0x146429640cf9216 0x2bc0678ab501b7 0x397c00e806d1f8e)))) (q (q (q (w 0x325c05b81750012 0x160485d8dce815f 0x397c1478548816f 0x6b42c089a0819f) (w 0x33c30b40e79cbe 0x5d400480af003a 0x29c401b861681d3 0x2bc004801d09ee)) (q (w 0x40ba80e90652 0x185a00ec90b006a 0x5d400e8ab50092 0x195c03e401d815e) (w 0x19841478a7d07c2 0x2f2c3bb861705da 0x29c44b9897917a6 0x1dc407483291a02))) (q (q (w 0x397c00e81750e96 0x1eac0048001015e 0x312448580350d3e 0x1e342d388ee8013) (w 0x230c46488c1173a 0x269426c8ab4803b 0x168c74b8ee30e5e 0x14d475c801d07a2)) (q (w 0x2f4c78c80df073e 0x248c1378d2716fa 0x3eb483d846508b2 0x1a5453086d30bfe) (w 0x75c04780010012 0x325a00ec90b14ba 0x3d4004403585fe 0x97a01ac001006a))))) (q (q (q (q (w 0x357c0954037878a 0xd456480030ff6 0x1260c68236806b 0x2b2203ec44102fd) (w 0xd601a80af81d6 0x1c1438185350885 0x191c7db88ef115e 0x242c34a86d30bfe)) (q (w 0x2f4c5be80090f0a 0x23844bc8c2712e6 0x3a6000875712f6 0x40600480f50001) (w 0x4467db822f1a01 0x30e203dc59f00f5 0x1c6564825900e2 0x1b34361870f13e1))) (q (q (w 0xc9475482ef04c2 0x9d40008d290d2a 0x45e004890b0cbe 0x12041888cf31ab5) (w 0x27c4027855d07fe 0x244c789e513de 0x43a08dc90b0002 0x30f2087c33f179e)) (q (w 0x43c08d411d809e 0x297437786ed09ae 0x1c46948259022e 0x2400080351216) (w 0x88c3c3410f9592 0x28aa08bc1d7064a 0x38c418887870e56 0x45c52e833f2176)))) (q (q (q (w 0x1e144858ac9021e 0x43e0048001006a 0x248c4a589730221 0x191c00086d30d2a) (w 0x2ba088c90b0012 0x23741c340af821e 0x26144c481e710ce 0x1a546658aeb1ea2)) (q (w 0xa7c00087910eae 0x242c00486470bfe 0xee41db8230821f 0x1ad41668eb8822f) (w 0x9bc4918b7d17a6 0x41ec5b0846508b2 0x4004890b14c2 0x47e5af90fe8237))) (q (q (w 0x49e7e78b271309 0xe644bb825d06fd 0x20041a081b30b06 0x9ac3cc86f08253) (w 0x2437a800101fa 0x8614c80208257 0x7240ec82770c41 0x88c7d88bb50542)) (q (w 0x214c4b98bd30bfe 0x1d5c3c280091216 0x9c40c412f8002 0xac08681d90772) (w 0x21fc4bc8355031e 0x214c4bf885d12e6 0x1e14004890b0652 0x9e059856b0002)))))))) (q (q (q (w 0xae3c28f3f0f95 0x184c0ec82771935 0x88c7d88e79021b 0x1a5436985ff0c8e) (w 0x242c4298979184e 0x4ce00087850012 0xd545758019021d 0x30f448580090002)) (q (w 0x40e0818b16821f 0x27f456881910bf1 0x1b5c4f989d11596 0x1c1434d8dff039a) (w 0x47c48d894f1102 0x73c34a83230176 0x34a412c865f04ea 0x400480711216))) (q (q (w 0x47e057855f1592 0x1bbc0c880b30205 0x47c52e88bb192e 0x34a412c80af0abe) (w 0x400480711216 0x2b240758ab51592 0x211c56880ea8207 0x184c13b8229084a)) (q (w 0x37c73c839f056a 0x1d4c1118fb111de 0x1a5436985ff0c8e 0x25cc5e98b7d1592) (w 0x25ec4708979184e 0x242c057832910a6 0x47e00087850012 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867902),(1,2064508),(4,15301738541),(6,21103948884453465863353383435060658182),(7,72843684152901474412044332),(8,257522057164194992526507319301),(9,4612194980717128228937),(14,564564737623869278228304166957),(15,520003631430082736619234383390742983786500),(16,309521885785468454012392415261),(17,12282306713),(19,37885533391540314968063306156824797190),(20,2040049),(21,945851177192997959852383584318),(22,275401353066619613925303735506657207614802553553010713),(23,520009945263184042463725801048050069864454),(25,9740061028098951421956),(26,1026931224281546797),(27,16711123046),(28,56219220040167205496004628),(29,905307647674294368),(32,139104395190374),(33,132507057758304),(34,515043811359191457726523973772),(36,959377232891158556),(38,92919000907848),(39,2576175538829464432596203228962822),(40,79724055724060),(41,815197714995445784),(42,112159850864669),(43,1139456889307177005),(44,112159648751645),(45,3671425659844949167736260580253725),(47,16711852185),(49,1032473428561996330061812834349),(50,2810204267927877646218805802538782183815692385),(53,100067639099513),(54,1153054008308834457),(55,6678478043541217640488),(56,13489864744),(57,968374537145360528),(59,616545222288380319268761935896),(61,19184747812784851702353562106728632401708248730161733932548102),(62,42540427901593482133441144818997395484),(63,900819991233364021),(64,933439434455683986144513785876),(65,815235651703734316),(66,3501389874567060249096647131080455616362233860),(67,1135010472338096182),(69,131955422724237),(70,126035128867289459990429732),(71,974901),(72,69290329881714857926973611181466820649),(73,9445840955713846173877),(74,299617156803705807899793629220),(78,1022575348155624620312901099539),(79,100063612108854),(80,1925046380012699434469617650826780479103911879147442536454),(82,819754093060210713),(84,310372912998818258791963409536885665103896),(85,3791270979592454923379585587350421238508994564),(87,1026931224012496924),(91,972894629647876124),(95,36876591344227135217229874),(96,9187167665427887865928),(98,900804042945904680),(99,16711589932),(100,120409073868828),(101,16980090908),(103,1085467027340787740),(104,2810232841676312458813686422865279413135843348),(105,527423212489946544769239531574),(106,13208895634119619584007),(107,8707709976287608406044),(108,12544222869869724082244),(109,8412674674295496188000),(110,32039670540120756280557591),(111,13208400238713586335751),(112,131956697145449),(115,1085484621674315804),(116,7728162597431932894051054047830022),(117,16711753824),(118,5192923331761425247986969038250029),(120,7140255034235639892578951104208921),(121,279805582444985181619504914457),(122,810717759499149337),(123,136351522816025),(124,1139547607674560608),(125,6973679969924859863092),(126,633901773896658358215938375725),(127,92919001194549),(128,1026919677596901401),(129,8412670171241799155757),(130,5111783786803746913242459373576232),(131,11363460090922572947476),(132,139100771770537),(133,109961968525449),(134,32519671569735571432796139652383017661268628971557),(135,68915449903306041108914221),(136,1855608399191662637),(138,1134990677303566389),(139,28683385874235583266417167416910665706751698116614),(141,564531791332954100170435698694),(142,3671430612814032115341946196926470),(143,8412620589864187650093),(146,824242850220163112),(147,95042548761632855466558388413646075153052735929393172),(148,42041703605571548298916617053016948781),(149,77380587584323232300761133),(150,12683935772),(151,4624698905775378300568494393368582),(152,527419283112003342909922443292),(153,564538440646458033448426111021),(154,824242850220376104),(155,15680241424941718020137),(158,842273745900716076),(161,25942836127355588952794822907731757805700156276740),(164,53198639584163750323068972),(165,1085468127657721900),(166,63477776672428870512534530815850897493),(167,12544200349672429297683),(169,12147916844),(170,12215058553),(172,140749769637916),(173,8117414157133414563868),(174,8117414157133414498332),(175,35228233586463780697918360482618908701),(179,14093884496544901898271),(180,136351657132184),(181,945881095376874730880709836831),(182,38387859353258007407870011),(183,1085467027676332076),(185,279807395870671144855120961602),(194,309521584181274926798575345705),(196,6715407569283694788662),(198,10805780508),(201,285879954698489965113258796356429416505147352338898950),(202,106389051208817216625778705),(203,13903864545800483934175238),(204,38387896323314496458965080),(205,10805829660),(209,10805829728),(211,8892019762996173054005),(212,88520954478620),(213,10805714972),(214,10805313564),(217,10805780576),(218,10805715040),(221,14499438098204019703812),(224,15348263079811175923771),(225,30076866640415060859659533314678816792),(229,497711139873260022625796276278),(234,4248464844035498660633657783203833837737279494),(237,1085470875631951968),(238,4649870088505912223014865114130428055098032134),(239,12544195846072802246685),(241,108203325476542386793103398),(242,7859218291844371873894),(245,10846928735012546469922),(246,10847144907794660253730),(247,10847144912193109418018),(248,72846193252395463904272480),(249,96218610196582),(250,100616656707686),(253,4990024949650259334720143267717217),(254,4868087826157723460392937796640792),(257,64685390482106112298590304),(258,16980025398),(262,954847239279657000),(264,7047475988057595904103),(270,524924360090414748137415311457),(273,37783433377474536360345636),(274,70729097260989970331533356),(275,77380587629350982035177517),(277,111225640025578960064978985),(287,5111692163522295094674888774221852),(293,13577312604388730732591),(294,14161469621),(299,108203214755541699262930991),(300,16711753881),(301,14020097521897922011165),(303,17181909094),(306,13423403111),(308,990909029500002452),(313,742796666782169733297973993489),(318,4464598511229095051300),(320,1085478023397187742),(322,11879653420),(323,132503030800428),(324,11879456812),(325,16174686252),(328,2535600817613114921335718823698461),(330,8855234388183416438829),(334,42041886065537313664132107117016129621),(336,124826092412243085223190547),(337,94905362591999278646140963),(342,36573991003988747264368676),(346,111225344864159682825412653),(347,1878069772278399068),(348,38387305919409498479984711),(352,2039920),(354,103366643851412),(357,12986944728738600517649),(359,16980516966),(364,34155954888288459867660308),(365,33234351037873138304546413810614239284),(383,13490135160),(387,1153060605378502809),(390,75564800543957036741820444),(393,8322416736),(410,12550840364),(411,4077217467168893876883328491757608),(412,999917329072070758),(413,968384433085653145),(414,12685058092),(415,12685058076),(417,9298113886228289658952),(419,1153060605109936172),(420,99516070330396),(430,1153060605109043224),(431,309521584181328967794074017837),(434,12819325072),(436,842273745900666924),(442,1080994218402152493),(446,309521583812353552272089915417),(454,132503903371360),(458,92369178271799),(461,67),(466,197),(467,815249949046284377),(468,16644243497),(473,126035128849273411609141289),(479,5050847392154008475297466890510381),(480,7748752016770491319457928920629279),(481,10201538615),(483,38388006895679899315707929),(485,959370087273766940),(488,179226167279687),(489,179227241021511),(490,179227241136199),(491,118210990497894),(493,1076488965479981159),(494,14362927207),(498,92367030714408),(499,135252481073318),(502,623994323761678706994636922920),(508,5608188532665729908760),(509,51083019399838149267333164),(512,12079931417),(515,11678236816),(516,973051398690409051113929097220),(517,534850852209055416765477863520),(519,689098027625267240),(520,1824016129241743426),(521,139104932782176),(522,205),(525,314474553374993096960436306008),(527,235),(528,16980090924),(529,12147687468),(532,13134550210374026240036),(533,7221280614359363798183568682098724),(539,133711428365661822900557185030),(542,846769649416912959),(546,3763460089245669244944),(548,113643713061767548745981977),(550,68916630976875148285780064),(560,7416352313939464470624),(563,12396644407632368042000),(565,12819292304),(566,842273746370895916),(568,114912455172192),(569,1135007173736104057),(573,8458230324885875828363312023380041),(574,1153024871250657433),(583,77380587534778690275287240),(584,12544222869320035377220),(593,7221379655909810011544118534676500),(596,1085498365570261088),(597,132503701987424),(598,110512261242924),(601,3671425659845133653193045788262485),(602,7969952822024024621084),(605,7969952814325564178460),(609,100067638763639),(611,135255903748198),(614,999917878962077846),(615,10201538613),(616,7896030721796641849446),(617,7822320290749328597077),(623,954873078138724377),(626,1157562006854664264),(628,136895640559657),(645,136903762042976),(650,119311307448416),(651,38388007003775639376035900),(652,119311307055200),(655,1153060604170469420),(657,119310501748832),(662,8412688192242479177881),(669,7859204788742070648872),(671,1814694741419613348008145838254556868258111653805836861444),(675,136905708183648),(676,1153021022221107228),(679,139102919237728),(681,106390158035981287140491293),(684,314470926117855854011290730555),(691,4649875535183859580816463345180396309707030534),(695,135253219131494),(701,1153024870981566508),(702,121510330736736),(703,139103053717600),(706,139103052759068),(709,29689498501127),(710,135255903486054),(724,13872496543862459473993),(725,7748415323679531408781677100449894),(726,116556353445961),(731,122609976205408),(736,117110135537692),(737,1004422578033639551),(738,9482761497348355907681),(739,309521584181274924597673041961),(740,102762421305909871135760404),(741,12215287929),(742,623986464710450696023807156321),(744,5192915897471211989523834149503072),(747,114855811991585431480967213),(748,16644489396),(750,8053489708),(751,7859128195660420685849),(755,1153060605109993516),(756,963853891261898837),(757,972895729294188692),(762,19042721724462630468452358),(763,9445732885817342558304),(766,9445723876418527690848),(770,275400987334387468156615799359445125844501240108859428),(771,12214804505),(775,100065961246871),(779,11275280409),(780,16711868512),(782,111225787599524400567001129),(783,102763159216208514900205597),(786,824258248953741414),(788,2386451987394180915455434882425433773001965597),(789,76473192148753621816909920),(790,107598862566730122054246445),(798,16712130662),(799,16577650790),(805,533626229108552894575460383807830131146758),(807,314474553374970576212446281773),(812,136897586765883),(819,309521886043731894736724926489),(820,75264708911368677125578796),(821,118210990252185),(823,282116494073912607924158114082611096969015573237743622),(825,240186664894157129163659837469),(827,12282175528),(828,15495773987504701005869),(831,92369178271797),(832,102266795630643),(835,564565040593572278542518714396),(836,128453054316014660380745773),(839,815235653582692397),(843,905324142563500134),(844,7464550716374074988016394851188781),(845,111225344855152483302219793),(851,140754200232038),(852,132507057872940),(853,12080586793),(854,100067638714409),(856,314470926117851349312487424073),(857,1153060609001422892),(858,13208440776058035019814),(859,7933059328925179363425),(861,824256598612508774),(862,1153024870512271456),(865,4686035998007800537148),(866,8855504637150434525229),(869,12282306662),(879,1107989974220185766),(880,448172077617791644801838587929),(881,572023679639806007),(882,1022612826073652896719289638997),(883,136905170927718),(886,16711876710),(891,2535603294400404365641304639086652),(892,7969961814377993732198),(893,9445872506201683075168),(896,4259615216634763967248433248561690547450937350),(900,13577880060690826919984),(901,16979460192),(903,130856313757798),(907,57430913249740347967611032),(917,38388006967746290386395181),(932,7416383844085195284582),(942,127243943961394303509946423),(943,285879952189647962670746686795841005367157044134879238),(944,945858732204607298538649927732),(950,968384433085554790),(952,109959283679257),(954,963886876610732057),(956,1153058410315030624),(957,900804046234386485),(963,136903493492838),(980,8892321552557503463520),(983,8855464059665555726360),(985,103915995889692),(992,6896556577464458072935522265112605),(994,1153060608666239004),(995,314474553079768621790251360329),(999,7416352313939464454240),(1001,14020088508101597437981),(1014,83570937692184),(1016,11879653534),(1022,9445723868168499372128),(1024,17249050720),(1025,140750039023660),(1026,968384433085423712),(1027,17249017952),(1028,905323592740438041),(1029,14020088513050138386517),(1030,1153024870982090796),(1031,448172077617814162800445661257),(1032,35893476559417857741561012497716887612),(1033,1085497266058633312),(1035,1112493574183149722),(1039,117110136315948),(1040,1783450743219552262),(1044,3514709),(1047,7646768034710910566598621299712006),(1049,3252489),(1050,3350793),(1051,4739062180264293245549874890880678384057319428),(1053,1765436344710070278),(1054,124825317342716425280978979),(1055,99516071190556),(1057,13577312605488040747049),(1063,111225787599531549472981037),(1064,13577312600538829135913),(1065,14020088513050473963580),(1066,32039855012065095822385156),(1067,1139513522344108076),(1069,314474553374916524219818278957),(1070,3547421),(1072,77380144785897673207447648),(1073,299617156545419856873569624084),(1078,1338767792904755849467804898082820),(1081,3252519),(1082,10884011393588184809488),(1084,3547433),(1085,3219755),(1087,3383611),(1090,3547437),(1095,99517815791641),(1100,3383607),(1106,756688303973376040),(1109,626473226929633819405153214493),(1110,1080978822957408400),(1112,13208413752811003355206),(1113,7),(1120,1769972933713297474),(1127,3449161),(1128,117110606307356),(1129,3514697),(1130,1153024870042443872),(1132,1783483732595408962),(1135,1153024870981140508),(1136,3481969),(1143,14093884496544566927454),(1147,7895778482829684121673),(1148,8412688191692790612104),(1149,9445417542572417712152),(1150,61146779990770796269376243384201756678),(1154,38388006967746293205008422),(1157,1867876),(1158,983152),(1160,1753174),(1161,92919000989768),(1162,224496974553724874300888997703458408766718074733953028),(1163,10200997941),(1166,3514721),(1177,837768494858059817),(1178,14765695124),(1179,1085478023397187686),(1181,120960776315090),(1193,120960574849172),(1196,963880281621602393),(1197,11342651446),(1202,9445579735388707283088),(1203,933445177628166997062571483224),(1207,855787294636113964),(1208,136350717378613),(1210,139100369076372),(1211,1080961228623568941),(1221,107598382910851808959569965),(1224,130854166012006),(1234,846786653761943454492775669791),(1236,65289927142860925175013524),(1237,139104731226293),(1239,117111478624409),(1240,102762421346443917250895892),(1242,3763523139640452431888),(1246,309521584181274926798374248508),(1257,959350843336982624),(1262,9334876743595215650840),(1269,9076793500193768792262),(1284,140754200232151),(1286,954847243641978908),(1294,135252212498490),(1301,1490998),(1302,61151749790195932987001024692961976393),(1308,12282404908),(1315,16710533164),(1316,7261711762037355160627880752193637),(1321,14362935495),(1326,1474612),(1328,38387564200851426981093421),(1329,93091900251237576618647572),(1333,36574359983910066019967024),(1334,7416487432919978786868),(1341,99136086609449551411879961),(1343,1153060605579829292),(1347,1139548158973935712),(1354,15237848374478862467139),(1355,1153024870512328767),(1357,140750038966316),(1361,107599010140682713744089156),(1363,9445732885816805687392),(1365,812119194395164532798566768648),(1366,2292174757820739162940200003551238),(1367,299617156988159729041108475940),(1369,126035128849273409461657641),(1370,1736788),(1376,100065759666229),(1380,2031736),(1382,10200997929),(1384,2576128492272046993798200480104454),(1385,1153060607593193516),(1388,12544222867120810532893),(1402,15200585546629831491620),(1404,299617156545419860722665988132),(1407,37782916638933249178353690),(1414,118210050842777),(1423,1010273924621969207202721513538),(1424,9298136362446528184406),(1425,1139527266642329749),(1426,1153058407294640230),(1436,113947936783036768215277636),(1438,1139540462862303328),(1440,99516003336216),(1441,126035128849273408454991901),(1443,106389051217824416216113181),(1446,963853891261964377),(1447,106389641527145573267013661),(1448,8458014897930269614547881758629894),(1451,14811038588914364519153670),(1461,262470491963644302907209203716),(1463,3416405),(1464,3481957),(1468,7379521872338403115080),(1469,1638472),(1470,3383655),(1471,12396865092260781981768),(1475,117110270763161),(1477,3416445),(1479,2474709017822220544144454808125460),(1480,963863239258193974),(1486,1841997538375368710),(1491,12618144956902162473030),(1494,1153054008375959705),(1497,3547445),(1498,14093884496544566927422),(1501,7221379652282700511306904238661652),(1504,1139539912636670048),(1510,14093884496543493054526),(1511,12617965749),(1513,3383679),(1517,14161453204),(1520,1085467026267045932),(1521,16980074677),(1524,14093884494345543704638),(1526,135253218680934),(1531,38387896323316145659297880),(1532,972894631594459205),(1536,8377170021391626054010497508630629),(1537,262470491963644309505084358662),(1538,1720444882952609847),(1540,140754200223957),(1546,977365239832690760),(1551,107598567364772951415431209),(1553,16711360608),(1554,1523770),(1555,3449189),(1559,1153054007906009132),(1561,1532085),(1562,846776245948989464),(1563,54503702640835042062978554688285376516),(1564,1376296),(1566,1482810),(1568,139100503318572),(1569,97318121373740),(1570,1711436585125765173),(1571,1085478022457532460),(1572,1966192),(1573,12080586777),(1574,102763159216205215224274964),(1575,65289373781070560779034777),(1576,114852565098906732856778781),(1578,279805582444985181619504750612),(1581,4103509998749566693001990584835884055947100166),(1582,38388007003775090223915053),(1586,34155881083312061513310249),(1587,3416421),(1588,279807698323495990643430916169),(1589,12483289211),(1590,139104932667545),(1591,2576145827663652890332513010057222),(1599,1153025970359574572),(1608,37178933551661625973080100),(1610,12080840825),(1611,1245208),(1615,100617461858348),(1616,129359674893746038485884964),(1621,102816619503718),(1622,1121499123364397100),(1624,111225787599528249327460393),(1626,15237582615369187237914),(1627,1080994217999425581),(1639,38388006945223344514359351),(1642,14093884482798926413883),(1645,12544222866021097381913),(1655,12214804533),(1657,3449173),(1660,9150611980239077974053),(1664,1711437685778645052),(1666,107599010140683813456879657),(1675,1720444884026351671),(1677,107598567364772951415496749),(1680,309521886523486867637536489532),(1683,3383639),(1684,4685981958111746170921),(1686,103367843486943064869093398),(1688,38388006927212796845662253),(1692,12544740816812287483957),(1695,102762421346446116274118676),(1696,12544240881519320178708),(1700,102762421346442267177951261),(1702,107598567396306945705582628),(1703,139104933036248),(1704,11437553315291882373142),(1705,16980582646),(1706,13134568225872584286281),(1710,1153060606855192764),(1715,139104932823227),(1720,108203546837467422882717769),(1723,945881095376874730880709836847),(1727,309521886228293921512698118192),(1730,12433402761948549922820),(1734,12544339963460102823956),(1737,594275903767849269054329856054),(1742,1603340847951945795),(1743,124826276785104381853261853),(1746,564565947767651419570452988041),(1747,1711436584052023349),(1748,1135007171857055797),(1766,13872496541113680330839),(1771,11363757331797655191572),(1779,1153058407226867766),(1780,10200981545),(1787,103370499912665271219429398),(1790,14093884494344469569567),(1791,111225861386506195044180016),(1793,13134590746069945851940),(1796,32519671564290554878401720823532250727829821587462),(1801,1126003273486491818),(1802,7971868421699069449160649796501540),(1804,14093884494345543311407),(1805,20771662138204163540961468759979401222),(1807,7727912532637671866965966688362585),(1808,12148170806),(1812,16980041909),(1819,15237830327094399754299),(1820,106389641527147773028442129),(1821,13134568226422339739683),(1822,14462819345579271913478),(1832,1531274456747122755),(1834,14020088513050473832525),(1839,17248952416),(1841,402943173672859391269022351191967659212808),(1842,1032473428561955796012945801221),(1843,10201538601),(1847,13134568228071808999492),(1850,13134563722822712401961),(1852,309521886228302930912586891324),(1855,102763306790157805840179220),(1857,12617949242),(1859,106390084321065884673318929),(1861,1108016362499154022),(1864,309521885785355860172880551948),(1865,309521886228275893918706802729),(1866,1032474637598514425730978979908),(1867,14093884496544365551703),(1869,107599010100150317097525289),(1871,309521886228262385869476298788),(1872,309521885896220999688657412137),(1876,314474553079809162984064254000),(1879,9261373532570816012486),(1883,881516071130456509336536031252),(1886,7951650389209365051915210374381574),(1887,309521886523486864888958820437),(1888,309519166034501308108228821040),(1890,68916889258322026468835528),(1893,59152755433118627688743013153593409540),(1913,38387564223370526038818852),(1917,12544200349672429264915),(1921,990910679707459780),(1922,13872496543863264682057),(1923,107599010140684363212816420),(1926,106389641527148872540430368),(1932,13208440776058035019846),(1933,119989097704049228950732823),(1935,125357748953229),(1936,963870387895713817),(1937,309521886228262383120697229360),(1938,16711868629),(1940,111225861386506744732852297),(1942,14093884498192760496190),(1943,136905708183753),(1950,12214804521),(1953,140754200223897),(1956,819738698622246936),(1959,38388006967746293205270566),(1961,136903761911904),(1966,1693419987123494985),(1971,309521886228262389717431394345),(1980,1338767792904755858476653420265476),(1981,7221379650771543236786418746949652),(1988,954846687443263509),(1990,12618536781614682906631),(1997,93394131737694472273100836),(1998,107599010140682712871411717),(2002,139104932954299),(2003,8117414157133011845148),(2006,13134590746619634556964),(2007,139100771754132),(2008,38388006967746293205008432),(2009,1393962652311525052474366037397012203276894229),(2010,1153025970829336672),(2011,13134644792563942072356),(2012,117108257234972),(2014,1139514072100053088),(2018,59157542131308132142980326755477463046),(2019,12147957788),(2020,7221379649562506696173298448048133),(2026,106389641527148872540069905),(2033,309521886523486867637536563285),(2039,117110136283160),(2041,139103053717532),(2042,139100368306200),(2043,13134617770966043172905),(2044,107598567396306946577735716),(2047,9187586551325960511590),(2049,139102516584472),(2056,1108016363505762406),(2062,103367843595034403728433174),(2063,9298113878530835587125),(2064,990910679573102613),(2069,118211795673241),(2072,13872496543862459400233),(2084,309521886523486862689130184764),(2109,38387564200851425169113133),(2110,103366240968732),(2117,1603406818917769252),(2119,16980025402),(2131,13872496543862660702281),(2132,38387896323316145659248702),(2141,117110136283164),(2142,7261417110544425563686476643295270),(2152,9187442419645075996824),(2162,13577744952702140252264),(2170,136903762026592),(2176,107901315382563765589041225),(2178,107599010176718108034105380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec2b28ad10c95 0x103410f84d71ea6 0x81c00a8025009e 0xeac37384c703c2) (w 0x186c22986cd0dae 0x210c119908b0856 0x9cc7fb8e3b1cea 0x73c13a865f1d26)) (q (w 0x247408f863d00e2 0x221443c8c2711c2 0x25e44bd897d17a6 0xca4429897312fe) (w 0x1a5400081030f0a 0x2b24057890b0012 0xd408f8786804b 0x4a2012cac9004a))) (q (q (w 0xc9474f403597c6 0x357403e407183ae 0x2be1ba87c280fb 0x23040dd85510139) (w 0x186c1d783b515a2 0x9dc5e98c271d7a 0x25cc4bc8a6304de 0x3c8c39986010c06)) (q (w 0x34c414c8d011f36 0x242c34a81d7064a 0x2422f80010f0a 0x18f46a98ae2813b) (w 0x40e48586470cba 0x2aa4272811b04bd 0x97a08dcac9004a 0x2b2408184e5003a)))) (q (q (q (w 0xda00ec009004a 0x242c00e845f14c2 0x240008ac914ba 0x944d6811a803b) (w 0x46e61189168207 0x1efc3cc807d0d89 0x161406587c51ace 0x201c00486f5035a)) (q (w 0x282458b407d9592 0x242c0048d711642 0x47e0008ac9100e 0x2974564801d0235) (w 0x117c530825e8237 0x2ec08480388253 0x28a456a8a7d04be 0x384c54240398ff6))) (q (q (w 0xccc0768d710cfa 0x30945be879d1f4a 0x1bd47d682d91246 0x75c00080090d2a) (w 0x3e2412f8ac91216 0x1f42098c230072 0x201c01280091216 0x2df408f40399592)) (q (w 0x2b8c68d825f1246 0x7440380391612 0x2b2452e890b0236 0x40a01cc009004a) (w 0x297448587fb0252 0x36a456480010012 0xe402f8a5d0592 0x3d44f440ed9592))))) (q (q (q (q (w 0x17c01280090207 0x1fec09480011592 0x2401c8a5d1216 0x3ffa084c0011592) (w 0x2a4422f876514c2 0x3b40848a3d15c6 0x9400080091216 0x3b6564803914ba)) (q (w 0x30247d69101162d 0x2434a8ae30d4e 0x242c0eb80250002 0xb6412f41099592) (w 0x1f419980b1184a 0x201c64b8109044e 0xe402f80ed21ea 0x297456480091216))) (q (q (w 0x9dc23287088073 0x9140f98ebd0b1a 0x2b5c30189a90376 0x2f47d98c15031a) (w 0x27a43618021015a 0x944d68ad50686 0x2f4c31e87ab011e 0x422c4bd88e112e6)) (q (w 0x75c1118979184e 0x298c0518ac90f0a 0x34044bf8bb30532 0x2434a8001064a) (w 0x26dc04e40219216 0x404010865d00e2 0x25e4613908b0f0a 0x75c00083251a02)))) (q (q (q (w 0x242c004869514ba 0x8c07a80768043 0x27ba03bcad514fa 0x1dc038820d01ea) (w 0x1bd448583ed0042 0x1e143d58ac9004a 0x297401c80090002 0x263c32e809c8043)) (q (w 0x94164810100fe 0x34044bc8c272116 0x29740eb8001064a 0x1de48580090d2a) (w 0x1b344f08e8b13b5 0x197422f8e7901ea 0x8402f80770206 0x88c31e80250d2a))) (q (q (w 0x29740eb83250012 0x242c00080390f0a 0x88c12f40219592 0x8440381d7064a) (w 0x2452e80390f0a 0x8656480011216 0x139456a810f04bd 0x8456480251552)) (q (w 0x1a5435880008073 0x117c01b890b0012 0x379a03bc0091592 0x2ad403b84e50072) (w 0x2dea01ccac9004a 0x3c9401b807791ee 0x401280090072 0x19e408b40399592)))))) (q (q (q (q (q (w 0xa7c3ae8b8f114e 0x2f8c53e8c250f22 0x3e40598fbd06a6 0x1f41a084df0902) (w 0x2b8c4d68aa915ae 0x325c30c80250012 0x201c12f85ff1846 0x242c61c80010072)) (q (w 0x1fe5648021156a 0x309424285690109 0x2f8c2e484a5150a 0x77c05980111f7a) (w 0x21fc414807d0682 0x24ac58b89bb156e 0x355427a80f31246 0x1a5455a807f0762))) (q (q (w 0x17fc6118c970c32 0xe4403825f0c8e 0x2b240108c390002 0x1742008c90b0012) (w 0x43d43bc873d0e76 0x9401c88070022 0xbc60a40119592 0x1ea017c4d701de)) (q (w 0x333c14f802706aa 0x25cc5e9887f063e 0x25f448e8e870eae 0x1a5400087851016) (w 0x3bec61e80091216 0x135c1e0802f13d2 0x2b243ab80e90dda 0x9455489ad0042)))) (q (q (q (w 0x25e4679897317a6 0x1e14405897d123a 0x2434a80010022 0x13242b740279216) (w 0x2ed4376862503ea 0x2924078835315ae 0x1d9401182a713d2 0x33cc48e802714fa)) (q (w 0x25f46938b7d17a6 0xd0c405897312f2 0x94485869515aa 0x1eac0108c391592) (w 0x2400080110f0a 0x9c0098ab4804f 0x9e48580090022 0x2b5c1df83c70b81))) (q (q (w 0x2fb2017c05f13d2 0x117c79487030c7a 0x3c94529802f0cba 0x25ec47080250d2a) (w 0x8456480270bae 0x242c00880090002 0x2b5c28286ec805f 0x29241a98f2d176a)) (q (w 0x242c53e8765054e 0x28aa01cc0010f0a 0x3ca4376850509a2 0x2f4c470802f0072) (w 0x175c4b9897b16fa 0x9434a802700be 0x242c0108c391592 0x9e00480010022))))) (q (q (q (q (w 0x1cac0e48277086d 0xc5461282231f62 0x95c0b88fb51866 0x1ad45da88ef06a6) (w 0x4445be8bd301be 0x97c2ff86470ea6 0x443c28027100e 0x2448580211872)) (q (w 0xb8c008cac90002 0x309405181268043 0x157c3a1879d12ea 0x1a547e38c151156) (w 0x242c632865f1592 0x135c00080090022 0x18f45718d4f159a 0x1a5455a8ef318ca))) (q (q (w 0x9d448581cf004a 0x8452e80090022 0x2dea010c0011592 0x17c5664027804a) (w 0x860088ac90042 0x4017c0f5192d 0x2b2400e805f0012 0x2b8c7148a7c803b)) (q (w 0x9455a8c650073 0x8400480111216 0x9401c407b803a 0x364a03fc01d0042) (w 0x3a5c5424085979e 0x3f409587830126 0x81c0f090110d9a 0x21431e8c970062)))) (q (q (q (w 0x1fec1a08c0914a6 0x9d40e780250dea 0x2f4c564805f0cbe 0x21444aa88791296) (w 0x44004800108be 0x38644da40859216 0x335403a85591bfa 0xf9c1a9846b184a)) (q (w 0x1d9410381e10dbe 0x27f4548803114f6 0x319c4678ff7010a 0x25344a78bd310f2) (w 0x117c428894b12aa 0x7403d805f00fe 0x2b2400086950042 0x4432f8275039e))) (q (q (w 0x325a00ec0091216 0x4456482ef1846 0x13a40084021803a 0xe403acac9003a) (w 0xe6012802114ba 0xafc6a082a71509 0x1d403e83410166 0x20a46118c970c32)) (q (w 0x242c01c8c1f1256 0x1e0487a8ab50012 0x297400e88070022 0x2a4203dcac90042) (w 0x81c0f0807b21a2 0xc460f892d10f2 0x325c87a8ab50072 0x297430c8c230f02))))))) (q (q (q (q (q (q (w 0x7440380750042 0x197c13a81cf1592 0x76004890b0022 0x27a465a81211f8d) (w 0x3af473f8e150376 0x3e7471d86d70e66 0x1a6c34c80a31d36 0x261419682c5184e)) (q (w 0x25cc4bc8829129a 0x202c65083b3184a 0x2aa456a8343009e 0x73c0128695135a) (w 0x29743c287ab04ea 0x2432f801d05c6 0x86000890b0022 0xba4749868f13dd))) (q (q (w 0x1e14010845f0026 0x7400082e314ba 0x242c00880090cbe 0x187417489e88043) (w 0x17c2eb897b11c2 0x941718a5d0042 0x2400e80111592 0x21ec24d864a8043)) (q (w 0x17c10f8ad50686 0x2b44119898b009e 0x221461389ad13d2 0x117c48c89850dae) (w 0x25fc4bc842700f2 0x2acc7548f9b057a 0x180c6808e911d26 0x3d439a83a30c02)))) (q (q (q (w 0x29740478d31064a 0x73c56480250d2a 0x1eac008865f04ea 0x400e87851216) (w 0x2aa408e40318012 0x242c00e8025135a 0xc400080110012 0xc545e780308073)) (q (w 0x197c01c845f1d26 0x1e14004890b0022 0x84515801d0002 0x119c0568d848043) (w 0x2872018c9ad106e 0x2a0c103804f03c2 0xc468d83ef136e 0x21dc0038c271316))) (q (q (w 0x25e44bd842700f2 0x2acc7cd8779057a 0x180c6808e911d26 0xc9417187350746) (w 0x73c01286951a62 0x18f43c2865f04ea 0x24485801d1a52 0x2b2401088070022)) (q (w 0x3242e140078002 0x1534612815d154e 0x9c74f87c7063e 0x97414a8089012e) (w 0xcfc2a4839312ee 0x135c55a8629035a 0x186461187810ef2 0x84403800714ba))))) (q (q (q (q (w 0x743c28d290c7a 0x440ff81cf0cbe 0x1bd400080251592 0x1e48580090d2a) (w 0x18475e401185ce 0x32447018e150e02 0x1a6c031896117a6 0x3674006896911c2)) (q (w 0x13bc3bb896318ce 0x1bd407080010e96 0x1c48580090d2a 0x860088a5c803b) (w 0x494012c1cb1441 0xf4c0408ba7062e 0x38545b588c3015a 0xab4077858b001a))) (q (q (w 0x367403189611a4e 0x18b41dc83ab1c06 0x258c63386150c06 0x43a584ef0eee) (w 0x1c07081d70d2a 0x133c48580090dea 0x26942224027800e 0xc634d87330982)) (q (w 0x238436b8bcd0c2a 0x6646938bd318ce 0x32444b0896312d2 0x1d2c2d184e31b9a) (w 0x75c15686f501c2 0x1c00486950002 0x103c26740399216 0x9e00380270072)))) (q (q (q (w 0x448586010d11 0x9c52e40398012 0x8c26740278042 0x297c027ca2914fa) (w 0x860038021004e 0x2452013c2f1000d 0x31bc568821f168e 0x21441dc887d0dae)) (q (w 0x186c208822b0d36 0x23843af8e3b1cea 0x22146338063123a 0x258c4b5896917a6) (w 0x34818896112da 0x3843a5869509de 0x73c00080070dea 0x18600482751216))) (q (q (w 0x1b5c5e680311ff1 0x349c5e98c6711c2 0x25844b189690332 0x168c2718dcd1922) (w 0x1bd4070874b0d2a 0x240008d29039e 0x299a018c90b000e 0x18453280310d6e)) (q (w 0x9c4cd8a5b14be 0x448580211a52 0x57c53b40218012 0x2b0435e83070196) (w 0x4003907b04da 0x9e400890b0012 0x11843e78b2312c9 0x124c29181b30816)))))) (q (q (q (q (q (w 0x2a440138ac11002 0x19dc24980071442 0x31400382f3192e 0x4400382f3192e) (w 0x26bc56040278042 0xe5a03aca211506 0x32dc23585c312ee 0x15fc37d87fd0bee)) (q (w 0x6cc4028a3d1002 0x410685190046 0x1d426780090dea 0x44013804f000e) (w 0x1c1788021000e 0x434381402194ba 0x1b4c2ff827d0e0a 0x23844b18c670d2a))) (q (q (w 0x1bd4070877712d2 0x1c3a5890b0012 0xbac00340278002 0x65c2a98c02809f) (w 0x162c5688f0d02ce 0xebc00882f308be 0x18b4701869b0496 0x319c48e88e11b3a)) (q (w 0x258c4b5896917a6 0x16a422f8c9112c2 0x1bd4070869509f2 0x4003874b03ae) (w 0x3b1203ac90b0012 0x20203dcf030862 0x80c7ae88ad2042 0x15fc2fe807b1722)))) (q (q (q (w 0x2884548880100ae 0xf7c37a80e10d2a 0x2abc10685190366 0x4003874b03ae) (w 0x1d4008890b0012 0x17f403d85c280af 0x20042bf848f0bee 0x15c0118a3d189e)) (q (w 0xf7c10681b30a32 0x1c3a581d7155e 0x1d448580090002 0xbc400384cf0022) (w 0x29c0194057800e 0x23645b583f71066 0xec475b81c903b2 0x13e404a800d00c6))) (q (q (w 0x234c4b18c6716de 0x1b44428869b12d6 0x16a44b488e10e06 0x117c48586950e96) (w 0x437a800701c2 0x1fc454b40338012 0x2a9c2cd817d0f9a 0x1cb47d3815b0116)) (q (w 0x184c05180cb035a 0x319c2a68f7b1f8a 0x258c74a8bd316de 0x13cc85383b112c2) (w 0x3843a5890b0d2a 0x2400080070dea 0x297203ac80107be 0x132010c02100ae))))) (q (q (q (q (w 0x13600080070dc6 0x21fc5e98063003d 0x7644b08963211e 0x1bc277801d0eee) (w 0x13451289951f8e 0x1bd4070874b1216 0x8400080070012 0xad200ec0070786)) (q (w 0x74001401f8dae 0x1367148a20803b 0xc00e82050041 0x18435b8ab4803b) (w 0x38a40278a2a80af 0x2b8c02b8b1680c3 0xc403089d11596 0x4485801d1a52))) (q (q (w 0x2dea00ec0210012 0x23540d9896508c2 0x1c1e183411002 0xe52018c01d0042) (w 0x1c0008031006a 0x8416480090dea 0x28aa018c003003a 0xc400e83411f7a)) (q (w 0x9dc43a40578042 0x1c0c15a81eb076e 0x72435a86130e0a 0x9f45be8c6711c2) (w 0x13dc4b0896312d2 0x1bd407086950892 0x400486d3000e 0x162030c90b0bfe)))) (q (q (q (w 0xf449d80990afa 0x1cc0da828d08e2 0x145427584b5162e 0x1845848027049a) (w 0xa9c0118697192e 0x1c02b8ae31522 0xf6018801d0042 0xc401e804d1479)) (q (w 0x2f3c01a40318042 0x2437a80010682 0x740108003006b 0xc4733803103fe) (w 0x20bc853401d800e 0x242c34a8a2c8063 0x400386f501c2 0x319c4b08b7d0012))) (q (q (w 0xf64b488e112c6 0x1bd4070801f1215 0x7e0048001000e 0xd0423d80ef1fe9) (w 0x742d489630042 0x1a5400380010e96 0x2ad202bc90b0012 0x28f4019802300ca)) (q (w 0x319c6ce805713a2 0x1a542d48963007a 0x1bd4070874b1216 0x740048001000e) (w 0x1d455a40338042 0x107c1cd88b30c56 0x842a7801d082a 0x15e0198021006a)))))))) (q (q (q (q (q (q (q (w 0x2c2202cc0311f8d 0x2744565805901b6 0x242c34a803300ae 0x1c37a80e10e96) (w 0xf7c01080090002 0xbb40034033803a 0x16623d8ab480af 0x16a44b180210682)) (q (w 0x1a5400e80010e96 0x186003890b0012 0x400c02b89911455 0x1c0c366803d00c2) (w 0x38422f896911c2 0x1d2c2d480210dea 0x2434a801d0002 0x13202bc0071216))) (q (q (w 0x840038057072a 0x15fc057404d8066 0x1bd423d8ab51782 0x1c48580090d2a) (w 0x20040108341003a 0x325c27f877712c6 0x1bd4070874b009a 0x740048001000e)) (q (w 0x25a2019c0030066 0x1362d4845f026e 0xbac5848b871521 0x2abc0268c97006a) (w 0xcc0ff81cf05ea 0x1d2c4858021003a 0x760048001000e 0x44858c5d14b9)))) (q (q (q (w 0x832010c01d000e 0xd6532803385ce 0xc5421e40579d7e 0x2f4c09780e30ec2) (w 0x266c52d8a5714ce 0x1bd44858c5d0222 0x743c28009000e 0x2a12030c0230002)) (q (w 0x23e43358a6d0022 0x1184030803f09ae 0x1e1402b81b309ba 0x1a543a586f501c2) (w 0x745bd890b0012 0x4600380230002 0x33447c8df714cd 0x148c01f84610cd6))) (q (q (w 0x25841928d2714be 0x6cc00887771a42 0x38400e878500ae 0x1c000874b0dea) (w 0xd448580090d2a 0x26bc5bd4011800e 0x1863bd8a5e806b 0xc9403583371a41)) (q (w 0x15c0088a1f145e 0x1843c2874b0d2a 0x1bd40708001003a 0x4648580070012) (w 0x4600880351871 0xd63c2874b0439 0x1c070801d1226 0x2437a890b0d2a))))) (q (q (q (q (w 0x204202bcc390002 0x79402485ff0652 0x1cac05440498a3a 0x3bc6198a990dc6) (w 0x2f6c0248a7d0926 0x384000801d0186 0x2434a86f5000e 0x12422680231216)) (q (w 0x384485869517b6 0x7400480070dea 0x4402b8c390186 0x1dcc36581688023) (w 0x287a010c021000e 0x4400380210cfe 0x4bc60089e08043 0x17a426b885312e6))) (q (q (w 0x348427b898f13ca 0x1e143a5890b0012 0x1260038001003a 0xac4f083551681) (w 0x17a45e980490d2e 0x214c690897309ee 0x24003874b1216 0x126000801d0f0a)) (q (w 0x3b044a68499056d 0xe3c136864f109e 0x4445e98bb506a6 0x242c34a86d30bfe) (w 0x2400386f501c2 0x15e000801d0f0a 0x9fc2db8eaf0619 0x30d2030c28d0fe2)))) (q (q (q (w 0x740248315063e 0x15c34b8a2b05da 0x12418a8329035a 0x29f2024c01d000e) (w 0x15c54c8cab05da 0x348419f81ad063e 0x1244f484d306fa 0x7401a87850e96)) (q (w 0x242c34a800701c2 0x12600080090dea 0xe3c307881700c1 0x166c1a982a9099a) (w 0x6b454e8c01079a 0x1dd478c88ef176a 0xc54194831f09ae 0x4cc0138b7d17a6))) (q (q (w 0x7401a87850222 0x242c34a800701c2 0x27bc00080090dea 0xbb454140578092) (w 0x27bc02b869700c3 0x30e4003804915aa 0x70a024c0110042 0x193c75484fd0652)) (q (w 0x169c4648b9d04ee 0x23bc5da83d104a6 0x3c6435a80df1d2e 0x17fc0888b7d17a6) (w 0x1d2c48586950da6 0x2400386f501c2 0x44000801d0f0a 0x3fbc05440578042)))))) (q (q (q (q (q (w 0x18e24984fd09c6 0x18c148833f11a1 0x3843a5890b00ae 0x7400486f5000e) (w 0x15e01080490002 0xca418f85df07f1 0x740038133004e 0x2302013c493055e)) (q (w 0x9dc4388d7f08ba 0x12fc6a880a103da 0xa8c57f89f10246 0xd5414f80390056) (w 0x21fc44c874b199e 0x309c6ce897317a6 0x1a5437a80e112f2 0x214c4bd88e1003e))) (q (q (w 0x743c28009000e 0x2d044c7890b0002 0x9c4f4869713c2 0x15c26b80b70022) (w 0x2a12015c0210092 0x13ac17686970b56 0x25cc5e9802b0ee2 0x1c3a5890b10a6)) (q (w 0x400e87850012 0x840248057004e 0x2dc19484d70022 0x84024801d09ae) (w 0xf2c612401180ae 0x348418a8329063e 0x1d2c004890b0022 0x400e8785000e)))) (q (q (q (w 0x4661c80210092 0x13cc532803313dd 0x7b416a402189fe 0x26c23188711c7a) (w 0x2dac38687351182 0x8b45518e6f14ae 0x155465581c903b2 0x3adc72a801f0762)) (q (w 0x296c5328a591a9a 0x319c5c588e11336 0xf4192889916de 0x34844b0896312d2) (w 0x841af841b0eee 0x3843a5890b0d2a 0x1e1400480070dea 0x860088001003a))) (q (q (w 0x9e01185cb000d 0x28c6138bf90c59 0x1cd44298a6312f2 0x34c4192848d1f36) (w 0x9c52e895903ae 0x384485869509ae 0x1e1400480070dea 0x441ef8001003a)) (q (w 0x9b423e40278042 0x63434385c514d6 0x242c00486950dea 0x4003874b0ee6) (w 0x441ef801d0f56 0xca452c8cab02d2 0x348401e8315064a 0x84013835f0eee))))) (q (q (q (q (w 0x3843a5890b0ee6 0x1e1400480070dea 0x860088001003a 0x13e405180e513a5) (w 0x34845178a631462 0x1ac33f873510b6 0x34c419280711f36 0x1a540108a1f03ae)) (q (w 0x1bd4070874b1216 0x743c28009000e 0x1a010c0110002 0x162013c0110b5a) (w 0x1ddc6908963062a 0x1d2c4858695004e 0x2400386f501c2 0x44000801d0f0a))) (q (q (w 0x14b464b40278042 0xf7c00384d709fe 0x4601080270022 0x153419490bb1269) (w 0x9c008841b1a42 0x3843a5890b0d2a 0x1e1400486f5000e 0x460108001003a)) (q (w 0x14fa010c0070d56 0x119c475883310e6 0x1e402586030dae 0x3a847548877084e) (w 0x2d0c1758e911d26 0x1bd407086950652 0x9d40e7801d0f0a 0x2400080111a52)))) (q (q (q (w 0x82013c90b000e 0x309c783402b9f8e 0x3a4c019c97907d6 0xac194802710a6) (w 0x440e7878501de 0x1c070801d006a 0x2437a890b0d2a 0x1c17a8c970002)) (q (w 0x123456b40398022 0x44141d580d3096e 0x3f1c3e98979184e 0x7469481cf0186) (w 0x13c010803909ae 0x43a58011009a 0x1c271890b0012 0x2d3435b89e8807b))) (q (q (w 0x1d2c02684fd007a 0x2400080111a52 0xf601c890b000e 0xca4013803310a5) (w 0x2444a68cb10056 0x73c3c286f501c2 0xf417a80390042 0x1c000801d0022)) (q (w 0xbd464b890b0012 0x1aea010c0070022 0x295c47482ab16fe 0x155402789df1c2a) (w 0x29947f1809505ea 0x34a4178878514b2 0x1a546ce85c7063e 0x73c4b18c670852))))))) (q (q (q (q (q (q (w 0x25a44708cb1030a 0x1d2c48580212062 0x1bd400380e10002 0x9e008801d0012) (w 0x21f420885551569 0x3e9c0238235043e 0x153413a883f0352 0x171c18f8329062a)) (q (w 0x38ec6ce896d110a 0x258c63384291cea 0x238400f8185039e 0x44010903112d2) (w 0x7401380350e96 0x242c34a800701c2 0x9e00080090dea 0x21c447481ef0c09))) (q (q (w 0x27bc2aa804f1c2a 0x25b443c8d2904ea 0x319c2148e3b1b3a 0x32c40c281cf12c6) (w 0x40c44b488e1003e 0xd43a580110042 0x1a5400380e1003a 0x400486f51216)) (q (w 0xbd4008402b804e 0x2540154033800e 0x1a54013803313de 0x1c37a80e10e96) (w 0x440e780090002 0x21c473140279216 0x259c42a88c1000a 0x34a413a804f009a)))) (q (q (q (w 0x38ec6ce896d10f2 0x10a48828e750d2a 0x1bd4070896318ce 0x7c00e8185039e) (w 0x84818896911c2 0x1d2c48580110012 0x9c2498001000e 0xfe428c84ba800b)) (q (w 0x9c24980050066 0xc7c63391050756 0x40c42e389630652 0x440e782f10042) (w 0x24003874b003a 0x2b82002c0011216 0xfc108400789ca 0x4600284ac8013))) (q (q (w 0x1c14e8a9b18d5 0x242c0088ae115c6 0x760028001121a 0x2c1c5848c6d15a9) (w 0x2b84003825e803f 0x1e00f801d05fe 0x1c51d82591451 0xa743c187bc800f)) (q (w 0x448584210ff6 0x31a43418003000a 0x2b24160845f0da6 0x2ad4003890b0002) (w 0x1c01b8ac8800f 0x640ea8188800f 0x1574009880b1e9e 0x1414280010f0a))))) (q (q (q (q (w 0x191c2ff86910046 0x283411f401d9216 0x63480f896f06ca 0x75412d8d01025a) (w 0x191c00e89b7041a 0x1eac2118a5d0bfe 0x1a4400080050f0a 0x1c4858ac90582)) (q (w 0x4b40a680c0803b 0x7e00282850002 0x247400f87c10dd9 0x25e44be8bd319e6) (w 0x1574009880b12e6 0x242c34880010f0a 0x2ad4002842314ba 0x1c56482c1003a))) (q (q (w 0x28ec37a8104803b 0x1c3d5801d07ca 0x4063802e800f 0x2b241608007000a) (w 0x29fa00ec2e7000f 0x29f43ff80410012 0x1400080231522 0x310c0038c49099e)) (q (w 0x452004c01d000a 0x4b451588df0ffe 0x258c5b78d4912b6 0x1400e80090b52) (w 0x3124000874b1216 0x1aca004cc39000e 0xc00ec0050ffe 0x132a004c0091892)))) (q (q (q (w 0x864f5801f83f6 0x1d22004c0091569 0x1bdc28b877b0c92 0x1d2c48583fb034e) (w 0x157427780010f0a 0x311a013c0050516 0x42f41ea402b800a 0x192c0dc8c3705aa)) (q (w 0x230443688351186 0x2c39b80dd163e 0x34fc24e84910542 0x296c52b83c101b2) (w 0x2e2c469891d1336 0x22645be8bd316de 0x2ce4306868b0d3a 0x3afc4b0896312d6))) (q (q (w 0x19841d885a915f2 0x8c013802b16f6 0x1d2c485800501de 0x13bc00087851892) (w 0x2e004855d000e 0x278c1c48717080d 0xc6c46f819b0356 0x1db2013c315064e)) (q (w 0x145c4f889e90c92 0x278401386c30dee 0x242c1fd82f305ce 0x13bc00087850e96) (w 0x2782013c0050aba 0x652015c9df1472 0x1b6c38e8ad108a6 0x19bc15c88b10d9a)))))) (q (q (q (q (q (w 0x2dbc48e80df1ca2 0x25844b1896b16fa 0x1ddc341868b0d3a 0x242c2ff86491d7e) (w 0x13bc00087850e96 0x24dc515402f8aba 0x14145802b005e 0x297c51c8a7c8057)) (q (w 0x312400283c30056 0x1c004800b004e 0x28c0a98a5c8057 0x16a44b18b6f1a7e) (w 0x242c00580270056 0x157400380010e96 0x16a2005c0050012 0x9e27783b11672))) (q (q (w 0x892005c00b1871 0x1054085841f00aa 0x12ac0678c2f11aa 0x297472f833d02a6) (w 0xae62484cf000a 0x2e2c52e83271a01 0x1f24135898518fe 0x1b342cd87a907b6)) (q (w 0x218434180430d52 0x39c28a88130952 0xc4c3c2874b0056 0x397c00282870002) (w 0xae1608ac91892 0x145f080230bb1 0xce0d981f0805f 0x3124160802f0055)))) (q (q (q (w 0xc84612402b9872 0xbe0a990bb066a 0xbc15f83a71a41 0x1d2c3c2890b067a) (w 0xac64a80050002 0x2b243b28546805f 0x23840b588fc806b 0x64123887f17a6)) (q (w 0x24147d8897312f6 0x196462286470da6 0x201c612868104be 0x29742618169195a) (w 0xbc14280350846 0x14000890b0d22 0x15fc569402b8056 0x133c52e80031002))) (q (q (w 0x2b22017c02b000a 0x2004543873b0ef2 0x108c52e8da90842 0x14015802f006a) (w 0xbe400851e8057 0x14b452e80ff0055 0x308c564802b0a32 0x4401540358056)) (q (w 0x399c015cc39006a 0x325c177802a806b 0xd40028ac9148e 0xde0028422806b) (w 0xaa01cc2e50bb9 0x3cf4015403d85e2 0x29740618c9e8057 0x1401e802b007f))))) (q (q (q (q (w 0x207c52e402b806a 0x17c564403d800a 0x17c0158ac88083 0x9e471e402b806a) (w 0x2dac0dd8be91bfe 0x399201ac0011216 0xbc54840438172 0x29ca024c1b31442)) (q (w 0x12e0d98a1f005e 0x8c51e88010bcd 0xb9c024404d8366 0x15ac0258049809a) (w 0x14024404f800a 0x2972024c0050096 0x6cc00280e1001e 0x3ec437c8a308097))) (q (q (w 0x312403584d709ba 0xfec28b826d0512 0x242c1938149001e 0x299a007c0050002) (w 0x106c52f84dd0cd6 0x1d2c48586910062 0x287c4cd8a5b0002 0xcc18a82da80ab)) (q (w 0x287c02a8c4903b6 0x13c024804b001e 0x6cc000874b1216 0x3b2c0e38034801f) (w 0xc40a781df0d26 0x43a584f30762 0xc648586631f92 0xd1a019c70b14e5)))) (q (q (q (w 0x1ac1788a731002 0xd600781ff000a 0x137452f880514cd 0x30941909049137a) (w 0x15ac03582f106d2 0x7fc33180350f0a 0x1d2c002890b001e 0xbc61c400f8002)) (q (w 0xd600280030366 0x13cc5bd80111871 0xd42b586910966 0x3124070874b1216) (w 0x4007800517c2 0x20044068f3c8023 0x44001833d0366 0x28aa01ac005001e))) (q (q (w 0x8047db4049900a 0x12e000890b1e9e 0x2eec0238be90285 0xe3c051804506a6) (w 0xa2401d84710642 0x1aec54f806900ce 0x1244dd8a8506d2 0x367471d8b7b0096)) (q (w 0x21746798c271f92 0x25fc4bc8e2117a6 0x1eb417584f312e6 0x15ac02d86910966) (w 0x38400880350f0a 0x3c5f0833d1892 0x1d2c48580050366 0xbcc52f400f8002))))))))) (q (q (q (q (q (q (q (w 0x3c01acc970023 0x29cc07d8b3c8077 0xec75b82f30d06 0x11244b18b6f18ce) (w 0x325c059890b0002 0xbcc019403b801e 0x325c2a6803b0067 0xec4008403b801e)) (q (w 0x11244b18b6f094a 0x2cc27b80011216 0xcc01d800f192e 0x3ef2008c00f192e) (w 0x202407b8a730842 0x4464b877305e6 0x276a008c005001e 0x134c2f48c010eda))) (q (q (w 0x5a44b984d709ee 0x196c34887ad0836 0x1e143a5890b0ee6 0xa02019c56b0002) (w 0x276c4ef83fb0346 0xc544de80351896 0x312472f81690af6 0x1dcc01580050066)) (q (w 0x4007874b1216 0x277a008c0110ad6 0x3c00882f505e2 0x5bc13584a88023) (w 0xcf40434033871a 0x15ec5154035800a 0x325c17680351002 0x14008833d001e)))) (q (q (q (w 0x52c4078a7c806b 0x242c17686e11892 0x4008874b000a 0x27a201dc0350ad6) (w 0x1d2c485803b101e 0x15ac0008011001e 0xcc30b403b806a 0xcf448586e11892)) (q (w 0xec01a80050022 0xac55a800f192e 0x1ecc5e78154801f 0x1ecc83e8005001e) (w 0x11ca008c00f000a 0x29ca017c06b005e 0x15ec64b880105e6 0x4b4008802f009a))) (q (q (w 0xbe00781ad000a 0x13cc782856712c5 0x1a44000874b000a 0xfec52e40339216) (w 0x14008806b006b 0xee017800f035a 0x348201ac0050069 0x288c518831b09ba)) (q (w 0x25c43bd8369100a 0x28944ca8a1f0066 0x15ec72f8c49006a 0x6b401787850076) (w 0x1dcc002890b025a 0x4400780010e96 0xd22017ce670023 0xbc452e8005001e))))) (q (q (q (q (w 0xac55a802f0022 0x15ea008cac9001f 0xa141cc402f900e 0x29744528a208067) (w 0xee6118010806b 0xb8c17781fd11f5 0x3c40380291216 0x1400880c714ba)) (q (w 0xcc01a40458076 0x31c09681ad02b2 0x142c6004033900e 0x294333825f15ae) (w 0x128c07589e905ca 0x25cc4bc8cf3184e 0x2ec2b5832718a2 0x11416086910066))) (q (q (w 0x4403890b0f0a 0x1400880c714ba 0x315479040338076 0x36a4052841304be) (w 0xb0405a82e5100e 0x2c8201aca5d192e 0x1084571878118aa 0x3ac01a802f04be)) (q (w 0xcc64b80b50582 0x31c4038a5d0076 0x3c002890b0022 0x44a007c02b156a) (w 0x375c05180bb031a 0x2a3c58680e5184a 0x30544bf8bb305c6 0x1b0c70d87b1162a)))) (q (q (q (w 0x157400087851216 0x33e44e68ac7001e 0x46002842314ba 0x6342e288031849) (w 0x4419381a70636 0x1eac002842314ba 0x11aa008c00f0002 0x140c6838f01ae)) (q (w 0x299c58689328057 0x2a7c19d8a98805f 0xcc58689108067 0xac190802f004e) (w 0xa2c0d38f3d029a 0x1a0c3d580050b8a 0x198c82483150836 0x25845e987850aba))) (q (q (w 0x13bc818896b123a 0x443a5890b001e 0x56479e40278002 0xbac53b402b800a) (w 0x31245d686ad00da 0xc54013802b0642 0x13bc7f186632092 0x1e1448580110e96)) (q (w 0x46007855d0002 0x1c005874b1fc5 0x1e14249800f1216 0x46008800b8002) (w 0x4600883a90015 0x27c009825914f9 0x242c0088773001e 0x9645bc8112804f)))))) (q (q (q (q (q (w 0xc6c3618013182a 0x25fc5d98dd70146 0x3094007855d1b4e 0x7443b9800108da) (w 0x1400880c714ba 0x17aa015c90b0016 0x28c0158b130a26 0x1b0c4bf8bb31bae)) (q (w 0x11b4612831b1b4e 0x744014800f0aba 0x2c00280c714ba 0x9c00080111216) (w 0x2974005818d05c6 0x9e0028011018e 0xf5c36690e50805 0x1b944f8850f0e1e))) (q (q (w 0x25346138d050c7a 0x2341d5897312f2 0x1a447b389e91016 0x9c3f687af0026) (w 0x1574000878503fa 0x7440148773001e 0x1400880c714ba 0x2974177890b0016)) (q (w 0x140058011018e 0x1c1718a908017 0x297400784930016 0x460028ac9018e) (w 0x1fec6128a9b192d 0xd4c5a881c08027 0x3d0c1c98a7d150a 0x267c14e818d164a)))) (q (q (q (w 0x2974003890b13c2 0x1fec096800f018e 0x2b2400880130f22 0xb8c00080050926) (w 0x3c0638a5d000e 0x9e00284931592 0xe741d18a9515e9 0x4400982fb004e)) (q (w 0x29740e8808f0002 0x197c0028ac9018e 0x3c24980071216 0x2b2406384008027) (w 0x3c2498007000a 0x2c00140138026 0x4c0ac87fb0007 0x3d22009c0051592))) (q (q (w 0x297400780071536 0x443fd8005018e 0x267a013c4931592 0x26c471c8c0305c6) (w 0x367c3c8855f017e 0x5ac44a891d1052 0x3864340831910fe 0x4047888d17a6)) (q (w 0x41c4498b711c06 0x4c05d8027184a 0x31c52e81d10cbe 0x124c00380051592) (w 0x1a9a015c90b001e 0x135c46183d11e32 0xac71b8d491c2a 0x2df46cf882916e2))))) (q (q (q (q (w 0x19cc44688951126 0x1a043c88319020e 0x443fd8027184a 0x197c0e8808f0002) (w 0x3c24980071216 0x31c52e80130176 0x4f2008c0051592 0x3092013c7650cd2)) (q (w 0x7444fe802701a2 0x3c249800b000e 0x297400980bb1216 0x440028ac9018e) (w 0x4c3fd835c8027 0xbbc56480050022 0x1456480c714ba 0x31240078493000e))) (q (q (w 0xbc4003cac90052 0x4e173858a8023 0x9e51582e7000d 0x309452e883f1f5d) (w 0xa60138003192e 0xae51582eb000d 0x287c533866b14bd 0x4003800f0dc6)) (q (w 0x7740b983f0805f 0x234c4b180050762 0x13bc32d877712d6 0x1c3a5890b001e) (w 0xbc55680338002 0x1b8c00283491336 0x325c0008007001e 0xd5485486d10b3e)))) (q (q (q (w 0x37f471b8d17180a 0x2f4c01487911c32 0x13bc32d877712c2 0x9c515874b1216) (w 0xac0008007001e 0x9c0088676804f 0x2f3c52e4029992e 0x140148027025a)) (q (w 0x27840128a7c804f 0x38243e5825706b6 0x319c5be801318de 0x187c71c8e51029e) (w 0x1ccc4d88ad91a92 0xf0425283ab093e 0x258c5b780bb1b1a 0x2f4c2af896b123a))) (q (q (w 0x1d2c277877712c2 0x9c008800f0002 0x4e003890b0cb6 0x30940928cab13b5) (w 0x38243e58e1904ae 0x4c164858b18de 0x363439983c10022 0x2ec56c89b1093e)) (q (w 0x25845e98b7d0c3e 0x2dbc728814f18ce 0x9c2af8e3912c6 0x196c3bb896b123a) (w 0x1d2c485800f09de 0x1a009c001000e 0xc404140258d5a 0x2f4c00280251456))))))) (q (q (q (q (q (q (w 0x25a44708c6712c2 0x2dbc013855f1ca2 0x13bc32d877712c6 0x1c3a5890b001e) (w 0x26ac4d140258002 0x266c06a8d510c7e 0x644e88f8d133e 0x22640058025002e)) (q (w 0x1ddc4b08b7d1a4e 0x242c00784ef0cb6 0x4c00080070e96 0x3de40f14025992e) (w 0x2be405c85ff0da6 0x1422f88630066 0x4c0a7896116fa 0x9c2af8e51001a))) (q (q (w 0x196c3bb896316de 0x13bc000874b1216 0xba014c00f000e 0x28ac37180291d06) (w 0x10840008007001e 0x1400980250006 0x316c34988c08053 0x37f45ab883b1bfe)) (q (w 0x1400680291c32 0x25a4470896117a6 0x38e44b18b6f1ca2 0x25ac48e80270abe) (w 0x3c277865b0eee 0x4003874b1216 0x35448474029804a 0x5c00c858b1336)))) (q (q (q (w 0x258444c80030052 0x3c277865b0eee 0x4003874b1216 0x9664b80250026) (w 0x3441d84091c29 0x2dbc728814f18ce 0x25ac48e855f1c72 0x37f470c89630086)) (q (w 0x196c3bb896117a6 0x1d2c485800f09de 0x26b2014c001000e 0x3e344cd8aab0676) (w 0x3094014801b002a 0x349c002800310ae 0x1ddc4b588d312c2 0x242c00784ef0cb6))) (q (q (w 0x9c00080070e96 0x5664b80250026 0xc0118c41143d 0x540128013000a) (w 0x544ee89fc802b 0x2c0028013004a 0x5600382f50027 0x297400982f3000d)) (q (w 0x4c3038006804b 0x42e288de804f 0x1bd40038773001e 0xa6002812d004e) (w 0x145ab8dff1805 0x3400a896911c2 0x25845e98dfd1c32 0x3c277865b0eee))))) (q (q (q (q (w 0x4003874b1216 0xa471480248057 0x184441e4025804e 0x93c6ff87050156) (w 0x1f2c2fa82530492 0xee41e0802b18de 0x38e46c68b4f0e6e 0x6440598cdb189a)) (q (w 0x2f4c00680250abe 0x24744b18b6f12c2 0x1ddc4b488e112d6 0x242c00784ef0cb6) (w 0x4c00080070e96 0x26b2006c0270592 0x407478c876d005a 0x6c02e89951f1a))) (q (q (w 0x2df4693800d002e 0x234c4b18b6f12c2 0x1ddc4b488e112d6 0x242c00784ef0cb6) (w 0x4c00080070e96 0x296a006c027002a 0x345658d391882 0x2dbc00980ef004e)) (q (w 0x1432d877712c6 0x1d2c00584931216 0x3c00384ef0002 0x312400e8002800f) (w 0x2c00380090022 0x2ad2001c00f0926 0x2ad2003c0030082 0x3fcc13440098006)))) (q (q (q (w 0x3c7c4a9400b9f72 0x6347dc8fa70016 0x2e7f98005025a 0x11ac1b580510261) (w 0x362e2828b071e 0x2e64b800b0011 0x462008cf3d000d 0x299c283848d1b4a)) (q (w 0xb9c7dc818d143e 0x440298a2b0dc6 0x14001800f000e 0x1e64b80090002) (w 0x2402f8fb90019 0x40ac818d08da 0x1c002812d001e 0xe2003c00b192e))) (q (q (w 0x265158007000a 0x2451582ed000d 0x1451c8a5c8013 0x28c2004c0090017) (w 0x42cd85a30672 0xbcc004400d801e 0x3d41604009800e 0x2b2400080050846)) (q (w 0x1e0038009001e 0x3fba004c7651ffd 0x4615f82c7111e 0xcf4008806113dd) (w 0x1dcc001800502d2 0xf4005c4cf0016 0x3c6c260401199de 0x168c22288211a5a)))))) (q (q (q (q (w 0x3f54009c001001e 0x5e002803e802b 0x4d427182cb0025 0x24740068d771bfa) (w 0x28a443f8d2717a6 0x96c37b897312fa 0x3bc3a580030aca 0x3c17880230592)) (q (w 0xa6c18c80010f22 0x1c002813d184a 0x64c00a400d9216 0x349c5e9891d11c2) (w 0xd644b0896b12d2 0x168c0b68dcd06ae 0x3846248a3109c6 0x3451e82cf2056))) (q (q (w 0x4f41788c250b16 0x1d2c4858007000a 0xb24077800f0002 0x2c00880170046) (w 0x12f41788134801b 0xbc429d40138006 0x96c1788a3c802b 0x138c3bb89631716)) (q (w 0x43a58007002a 0x242c3248023001e 0x5600b801307ba 0x312427185a317ed) (w 0x30943ff8a310f22 0x5442b834705e2 0x8c00b800d0026 0x2c0078001000a)))) (q (q (q (w 0xe6c0018ab50022 0x2b22006c0370017 0x17c48b40118016 0x28ac0068a5d0022) (w 0x30e2006c003156a 0x260058ac90012 0x8400f84171d89 0x9942e68505091a)) (q (w 0xb0400780011e5e 0x302428d80768027 0x400787fb1a9e 0x24741e088fc802b) (w 0x91c70f8bd311c2 0x25cc4bd897d0032 0x96c7d889050d22 0x4c3c28565064e))) (q (q (w 0x243698647002a 0x242c56482c10eca 0x29740478007001e 0x2c00280010846) (w 0x4402f8de88003 0x2c002842314ba 0xc55a800d0002 0x3a50c46)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h58 h64 h66 h73 h81 h82 h96 h113 h116 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3306 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u28 Z972 28),Z3960,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1862,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z343 7),Z3530,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1215,Z4040,Z1215,Z1215⟩,(R u57 Z2067 57),(R u101 Z2742 101)⟩,⟨⟨Z573,Z3716,Z573,Z573⟩,⟨Z1470,Z4134,Z1470,Z1470⟩,Z2250,Z2875⟩,⟨⟨(R u71 Z749 71),Z3880,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1634 96),Z2368,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3332,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z3982,Z1051,Z1051⟩,(R u101 Z1901 101),(R (R (R Z2590 u82 82) u113 113) u116 116)⟩,⟨⟨Z410,Z3581,Z410,Z410⟩,⟨(R u57 Z1251 57),Z4059,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2141 u58 58),Z2772⟩,⟨⟨Z606,Z3764,Z606,Z606⟩,⟨Z1510,Z4151,Z1510,Z1510⟩,Z2266,(R Z2910 u116 116)⟩,⟨⟨Z791,Z3906,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),Z2386,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3388,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1124 u82 82),Z3999,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u101 Z1941 101),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨Z479,Z3642,Z479,Z479⟩,⟨(R (R Z1337 u92 92) u122 122),Z4094,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,Z2191,Z2800⟩,⟨⟨Z675,Z3820,Z675,Z675⟩,(R u96 Z1539 96),Z2299,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z830 1),Z3926,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1750,Z2432,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3470,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z4023,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2029,Z2661⟩,⟨⟨Z525,Z3674,Z525,Z525⟩,⟨(R Z1392 u92 92),Z4111,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2228,Z2832⟩,⟨⟨Z705,Z3858,Z705,Z705⟩,(R u96 Z1580 96),Z2343,(R u121 Z3027 121)⟩,⟨⟨Z917,Z3943,Z917,Z917⟩,Z1819,Z2465,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u96 Z3310 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,Z3967,Z1002,Z1002⟩,(R Z1868 u116 116),Z2541⟩,⟨⟨(R u71 Z363 71),Z3546,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),Z4044,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u57 Z2080 57),Z2757⟩,⟨⟨Z581,Z3722,Z581,Z581⟩,⟨Z1494,Z4138,Z1494,Z1494⟩,Z2254,(R Z2883 u64 64)⟩,⟨⟨Z759,Z3884,Z759,Z759⟩,(R u96 Z1642 96),Z2373,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z156,Z3337,Z156,Z156⟩,⟨Z1077,Z3987,Z1077,Z1077⟩,(R u37 Z1910 37),Z2594⟩,⟨⟨Z446,Z3596,Z446,Z446⟩,⟨(R u121 Z1268 121),Z4079,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2150,Z2783⟩,⟨⟨(R Z625 u5 5),Z3780,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1520,Z4155,Z1520,Z1520⟩,Z2270,(R u57 Z2921 57)⟩,⟨⟨Z797,Z3913,Z797,Z797⟩,(R u101 (R u65 Z1703 65) 101),Z2394,Z3155⟩⟩,⟨⟨⟨Z261,Z3425,Z261,Z261⟩,⟨(R u7 Z1137 7),Z4005,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 (R u7 Z1974 7) 37),Z2649⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3651,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1341,Z4098,Z1341,Z1341⟩,Z2205,Z2804⟩,⟨⟨Z685,Z3825,Z685,Z685⟩,Z1543,(R u101 Z2311 101),Z2999⟩,⟨⟨Z871,Z3931,Z871,Z871⟩,(R Z1761 u66 66),Z2439,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3486,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z4027,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2034,Z2665⟩,⟨⟨(R Z540 u73 73),Z3690,(R Z540 u73 73),(R Z540 u73 73)⟩,⟨(R u28 Z1402 28),Z4115,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2232,Z2841⟩,⟨⟨(R u7 Z716 7),Z3862,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 Z1584 96),Z2347,(R u121 Z3037 121)⟩,⟨⟨Z935,Z3948,Z935,Z935⟩,Z1824,Z2473,Z3291⟩⟩⟩,⟨⟨⟨⟨Z61,Z3319,Z61,Z61⟩,⟨(R (R Z1021 u92 92) u116 116),Z3973,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u37 (R Z1888 u5 5) 37),Z2560⟩,⟨⟨(R u71 Z367 71),Z3566,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1227,Z4048,Z1227,Z1227⟩,(R u121 Z2102 121),Z2764⟩,⟨⟨(R Z593 u92 92),Z3755,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1498,Z4142,Z1498,Z1498⟩,Z2258,Z2888⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,(R u96 (R Z1654 u92 92) 96),Z2377,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨Z1095,Z3991,Z1095,Z1095⟩,(R u101 Z1932 101),Z2615⟩,⟨⟨Z452,Z3612,Z452,Z452⟩,⟨(R u28 Z1291 28),Z4084,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2161,Z2790⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3786,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u96 Z1529 96),Z4160,(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2274,(R u57 Z2925 57)⟩,⟨⟨Z802,Z3918,Z802,Z802⟩,Z1726,Z2409,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z287,Z3437,Z287,Z287⟩,⟨(R u7 Z1145 7),Z4013,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 (R u71 Z2000 71) 101),Z2653⟩,⟨⟨Z497,Z3656,Z497,Z497⟩,⟨(R u28 Z1349 28),Z4102,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2220,Z2808⟩,⟨⟨Z695,Z3829,Z695,Z695⟩,Z1551,Z2332,(R u57 Z3003 57)⟩,⟨⟨Z879,Z3935,Z879,Z879⟩,Z1787,(R Z2456 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3500,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1189,Z4031,Z1189,Z1189⟩,Z2055,(R u37 Z2710 37)⟩,⟨⟨Z547,Z3696,Z547,Z547⟩,⟨(R u28 Z1409 28),Z4120,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2236,Z2856⟩,⟨⟨(R u7 Z725 7),Z3868,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u96 Z1589 96),Z2356,(R u121 Z3041 121)⟩,⟨⟨Z948,Z3952,Z948,Z948⟩,Z1839,Z2479,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3325,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1028,Z3978,Z1028,Z1028⟩,(R u101 Z1892 101),(R Z2566 u58 58)⟩,⟨⟨Z386,Z3572,Z386,Z386⟩,⟨(R u57 Z1239 57),Z4053,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2128,Z2768⟩,⟨⟨(R Z598 u92 92),Z3759,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1506,Z4146,Z1506,Z1506⟩,Z2262,(R Z2906 u116 116)⟩,⟨⟨(R Z783 u32 32),Z3902,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u96 (R Z1658 u92 92) 96),Z2381,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z184,Z3382,Z184,Z184⟩,⟨Z1101,Z3995,Z1101,Z1101⟩,(R u101 Z1936 101),Z2620⟩,⟨⟨Z458,Z3633,Z458,Z458⟩,⟨(R u28 Z1302 28),Z4088,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2168 u122 122),Z2794⟩,⟨⟨Z657,Z3792,Z657,Z657⟩,⟨Z1533,Z4164,Z1533,Z1533⟩,(R u37 Z2285 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z814 1),Z3922,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1732,Z2418,Z3192⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3446,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u71 Z1158 71),Z4018,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2025,Z2657⟩,⟨⟨Z512,Z3665,Z512,Z512⟩,⟨(R Z1388 u92 92),Z4107,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2224,Z2817⟩,⟨⟨Z699,Z3835,Z699,Z699⟩,Z1569,Z2339,(R u57 Z3013 57)⟩,⟨⟨Z883,Z3939,Z883,Z883⟩,Z1813,(R Z2461 u64 64),Z3253⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3515,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1201,Z4036,Z1201,Z1201⟩,Z2059,Z2722⟩,⟨⟨(R u28 Z558 28),Z3710,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u28 Z1416 28) u32 32),Z4129,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,Z2240,Z2863⟩,⟨⟨(R u71 Z740 71),Z3876,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2362,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z964 u81 81),Z3956,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1846,Z2485,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3307,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z973,Z3962,Z973,Z973⟩,(R Z1865 u116 116),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z344 7),Z3531,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1217 96),Z4041,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u57 Z2070 57),Z2753⟩,⟨⟨Z574,Z3718,Z574,Z574⟩,⟨Z1471,Z4135,Z1471,Z1471⟩,Z2251,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z751 71),Z3881,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 Z1635 96),Z2370,Z3105⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3983,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨Z440,Z3585,Z440,Z440⟩,⟨(R u57 Z1253 57),Z4061,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2142 u58 58),Z2773⟩,⟨⟨Z609,Z3775,Z609,Z609⟩,⟨Z1517,Z4152,Z1517,Z1517⟩,Z2267,(R Z2911 u116 116)⟩,⟨⟨(R u96 Z794 96),Z3907,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u37 (R u1 Z1678 1) 37),Z2388,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3390,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1128 u82 82),Z4000,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u37 (R u7 Z1962 7) 37),(R Z2645 u116 116)⟩,⟨⟨Z482,Z3644,Z482,Z482⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z4095,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,Z2193,Z2801⟩,⟨⟨Z677,Z3821,Z677,Z677⟩,(R u96 Z1540 96),(R u101 Z2304 101),(R u121 Z2941 121)⟩,⟨⟨Z833,Z3927,Z833,Z833⟩,Z1752,Z2434,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3472,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1169 71),Z4024,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2030,Z2662⟩,⟨⟨Z526,Z3675,Z526,Z526⟩,⟨(R u28 Z1396 28),Z4112,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2229,Z2833⟩,⟨⟨(R u7 Z710 7),Z3859,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1581 96),Z2344,(R u121 Z3028 121)⟩,⟨⟨Z921,Z3944,Z921,Z921⟩,Z1820,Z2468,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3311,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u92 92),Z3968,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R Z1869 u116 116),Z2544⟩,⟨⟨(R u71 Z364 71),Z3551,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1223 96),Z4045,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2086,Z2758⟩,⟨⟨Z583,Z3733,Z583,Z583⟩,⟨Z1495,Z4139,Z1495,Z1495⟩,Z2255,(R Z2884 u64 64)⟩,⟨⟨Z762,Z3885,Z762,Z762⟩,(R u96 Z1647 96),Z2374,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z157,Z3338,Z157,Z157⟩,⟨Z1083,Z3988,Z1083,Z1083⟩,(R u37 Z1912 37),Z2597⟩,⟨⟨Z447,Z3604,Z447,Z447⟩,⟨(R u121 Z1274 121),Z4080,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2154,Z2784⟩,⟨⟨Z628,Z3782,Z628,Z628⟩,⟨(R Z1521 u32 32),Z4156,(R Z1521 u32 32),(R Z1521 u32 32)⟩,Z2271,(R u57 Z2922 57)⟩,⟨⟨(R u96 Z798 96),Z3914,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1712,Z2401,Z3158⟩⟩,⟨⟨⟨Z264,Z3427,Z264,Z264⟩,⟨(R u7 Z1139 7),Z4008,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 (R u71 Z1988 71) 101),Z2650⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3652,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u28 Z1344 28),Z4099,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2217,Z2805⟩,⟨⟨Z688,Z3826,Z688,Z688⟩,Z1544,(R u101 Z2317 101),(R u57 Z3000 57)⟩,⟨⟨Z873,Z3932,Z873,Z873⟩,(R Z1763 u66 66),Z2440,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3488,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z4028,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2049,Z2666⟩,⟨⟨(R Z541 u73 73),Z3691,(R Z541 u73 73),(R Z541 u73 73)⟩,⟨(R u28 Z1403 28),Z4117,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2233,Z2843⟩,⟨⟨(R u7 Z720 7),Z3863,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u96 Z1585 96),Z2348,(R u121 Z3038 121)⟩,⟨⟨Z938,Z3949,Z938,Z938⟩,Z1829,Z2474,(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3321,Z88,Z88⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z3974,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u101 Z1889 101),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3568,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1228 96),Z4049,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2117,Z2765⟩,⟨⟨(R Z595 u92 92),Z3756,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1499,Z4143,Z1499,Z1499⟩,Z2259,Z2889⟩,⟨⟨Z773,Z3898,Z773,Z773⟩,(R u96 (R Z1655 u92 92) 96),Z2378,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z162,Z3353,Z162,Z162⟩,⟨Z1098,Z3992,Z1098,Z1098⟩,(R u101 Z1933 101),Z2616⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨Z1296,Z4085,Z1296,Z1296⟩,(R Z2164 u122 122),Z2791⟩,⟨⟨Z652,Z3787,Z652,Z652⟩,⟨(R u96 Z1530 96),Z4161,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2275,(R u57 Z2926 57)⟩,⟨⟨(R u96 Z803 96),Z3919,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1727,Z2411,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z293,Z3439,Z293,Z293⟩,⟨(R u7 Z1146 7),Z4015,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2011,Z2654⟩,⟨⟨Z500,Z3658,Z500,Z500⟩,⟨Z1355,Z4104,Z1355,Z1355⟩,Z2221,Z2811⟩,⟨⟨Z696,Z3830,Z696,Z696⟩,Z1553,Z2333,(R u57 Z3010 57)⟩,⟨⟨Z880,Z3936,Z880,Z880⟩,Z1788,(R Z2458 u64 64),Z3237⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3501,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1194,Z4032,Z1194,Z1194⟩,Z2056,(R u37 Z2712 37)⟩,⟨⟨Z548,Z3703,Z548,Z548⟩,⟨(R u28 Z1410 28),Z4121,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2237,Z2858⟩,⟨⟨(R u71 Z733 71),Z3873,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1590,Z2358,Z3052⟩,⟨⟨Z950,Z3953,Z950,Z950⟩,Z1842,Z2482,(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3327,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,(R u101 Z1895 101),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3575,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z4055,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2132,Z2769⟩,⟨⟨Z599,Z3760,Z599,Z599⟩,⟨Z1507,Z4147,Z1507,Z1507⟩,Z2263,(R Z2907 u116 116)⟩,⟨⟨(R u96 Z787 96),Z3903,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1659,Z2382,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z185,Z3384,Z185,Z185⟩,⟨Z1102,Z3996,Z1102,Z1102⟩,(R u101 Z1937 101),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,⟨Z1305,Z4090,Z1305,Z1305⟩,(R Z2169 u122 122),Z2795⟩,⟨⟨Z663,Z3801,Z663,Z663⟩,⟨Z1535,Z4165,Z1535,Z1535⟩,(R u37 Z2287 37),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z817 1),Z3923,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1734,Z2420,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3449,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z4020,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2026,Z2658⟩,⟨⟨Z514,Z3666,Z514,Z514⟩,⟨(R Z1389 u92 92),Z4108,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2225,Z2824⟩,⟨⟨Z701,Z3837,Z701,Z701⟩,Z1571,Z2340,(R u57 Z3014 57)⟩,⟨⟨Z884,Z3940,Z884,Z884⟩,Z1814,Z2462,Z3256⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3519,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u32 32),Z4037,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2060,(R u101 Z2729 101)⟩,⟨⟨(R u28 Z560 28),Z3712,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1447,Z4131,Z1447,Z1447⟩,Z2241,Z2865⟩,⟨⟨(R u71 Z742 71),Z3877,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,Z2365,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z966 u81 81),Z3957,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1853,Z2486,(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),(R u96 Z3308 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),Z3963,(R u28 Z987 28),(R u28 Z987 28)⟩,Z1866,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z361 71),Z3534,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1219 96),Z4042,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u57 Z2074 57),Z2754⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,⟨Z1472,Z4136,Z1472,Z1472⟩,Z2252,(R Z2881 u64 64)⟩,⟨⟨Z754,Z3882,Z754,Z754⟩,(R u96 Z1636 96),Z2371,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨(R (R Z1075 u69 69) u81 81),Z3985,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u37 Z1906 37),(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨Z441,Z3589,Z441,Z441⟩,⟨(R u57 Z1254 57),Z4063,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2143 u58 58),Z2780⟩,⟨⟨(R Z620 u5 5),Z3776,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1518,Z4153,Z1518,Z1518⟩,Z2268,(R u57 Z2919 57)⟩,⟨⟨Z795,Z3908,Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2389,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3401,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1129,Z4001,Z1129,Z1129⟩,(R u37 (R u7 Z1971 7) 37),(R Z2646 u113 113)⟩,⟨⟨Z485,Z3645,Z485,Z485⟩,⟨(R (R Z1339 u82 82) u122 122),Z4096,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,Z2194,Z2802⟩,⟨⟨Z678,Z3823,Z678,Z678⟩,(R u96 Z1541 96),(R u101 Z2307 101),(R u121 Z2944 121)⟩,⟨⟨Z865,Z3928,Z865,Z865⟩,Z1755,Z2435,Z3211⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3477,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z4025,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2031,Z2663⟩,⟨⟨Z529,Z3677,Z529,Z529⟩,⟨(R u28 Z1397 28),Z4113,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2230,Z2837⟩,⟨⟨(R u7 Z713 7),Z3860,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1582 96),Z2345,(R u121 Z3029 121)⟩,⟨⟨Z926,Z3946,Z926,Z926⟩,Z1821,Z2470,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3317,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z3971,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R Z1870 u116 116),Z2548⟩,⟨⟨(R u71 Z365 71),Z3563,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1225 96),Z4046,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R u121 Z2093 121),Z2760⟩,⟨⟨Z585,Z3746,Z585,Z585⟩,⟨Z1496,Z4140,Z1496,Z1496⟩,Z2256,(R Z2885 u64 64)⟩,⟨⟨Z765,Z3886,Z765,Z765⟩,(R u96 Z1652 96),Z2375,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z159,Z3339,Z159,Z159⟩,⟨Z1087,Z3989,Z1087,Z1087⟩,(R u37 Z1913 37),Z2600⟩,⟨⟨Z450,Z3608,Z450,Z450⟩,⟨(R (R Z1282 u73 73) u81 81),Z4082,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2156,Z2786⟩,⟨⟨Z635,Z3783,Z635,Z635⟩,⟨(R u96 Z1527 96),Z4157,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2272,(R u57 Z2923 57)⟩,⟨⟨(R u96 Z800 96),Z3915,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1723,Z2404,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z267,Z3430,Z267,Z267⟩,⟨(R u7 Z1141 7),Z4009,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 (R u71 Z1997 71) 101),Z2651⟩,⟨⟨Z493,Z3653,Z493,Z493⟩,⟨(R u28 Z1346 28),Z4100,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2218,Z2806⟩,⟨⟨Z691,Z3827,Z691,Z691⟩,Z1545,Z2329,(R u57 Z3001 57)⟩,⟨⟨Z875,Z3933,Z875,Z875⟩,Z1765,Z2444,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3495,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z4029,Z1182,Z1182⟩,Z2051,Z2667⟩,⟨⟨(R Z545 u73 73),Z3692,(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R u28 Z1404 28),Z4118,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2234,Z2850⟩,⟨⟨(R u7 Z722 7),Z3864,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u96 Z1586 96),Z2349,(R u121 Z3039 121)⟩,⟨⟨Z940,Z3950,Z940,Z940⟩,Z1830,Z2475,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3322,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z3975,Z1023,Z1023⟩,(R u101 Z1890 101),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3569,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1231,Z4051,Z1231,Z1231⟩,Z2119,Z2766⟩,⟨⟨(R Z596 u92 92),Z3757,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1500,Z4144,Z1500,Z1500⟩,Z2260,Z2895⟩,⟨⟨Z776,Z3899,Z776,Z776⟩,(R u96 Z1656 96),Z2379,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z163,Z3359,Z163,Z163⟩,⟨Z1099,Z3993,Z1099,Z1099⟩,(R u101 Z1934 101),Z2618⟩,⟨⟨Z456,Z3620,Z456,Z456⟩,⟨(R u28 Z1299 28),Z4086,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2166 u122 122),Z2792⟩,⟨⟨Z653,Z3789,Z653,Z653⟩,⟨Z1531,Z4162,Z1531,Z1531⟩,(R u37 Z2278 37),(R u57 Z2927 57)⟩,⟨⟨(R u96 Z804 96),Z3920,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1728,Z2414,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3443,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1148 7),Z4016,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2022,Z2655⟩,⟨⟨Z503,Z3661,Z503,Z503⟩,⟨Z1367,Z4105,Z1367,Z1367⟩,Z2222,Z2813⟩,⟨⟨Z697,Z3832,Z697,Z697⟩,Z1566,Z2335,(R u57 Z3011 57)⟩,⟨⟨Z881,Z3937,Z881,Z881⟩,Z1791,(R Z2459 u64 64),Z3246⟩⟩,⟨⟨⟨Z334,Z3505,Z334,Z334⟩,⟨Z1195,Z4033,Z1195,Z1195⟩,Z2057,(R u37 Z2716 37)⟩,⟨⟨(R u28 Z549 28),Z3707,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1414 28),Z4123,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2238,Z2859⟩,⟨⟨(R u71 Z736 71),Z3874,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1592,Z2359,(R u28 Z3061 28)⟩,⟨⟨Z952,Z3954,Z952,Z952⟩,Z1843,Z2483,(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u5 5),Z3980,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1898 101),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z392 1),Z3577,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z4056,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2138 u58 58),Z2770⟩,⟨⟨Z602,Z3762,Z602,Z602⟩,⟨Z1508,Z4148,Z1508,Z1508⟩,Z2264,(R Z2908 u116 116)⟩,⟨⟨Z788,Z3904,Z788,Z788⟩,(R u37 (R u1 Z1666 1) 37),Z2383,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z186,Z3385,Z186,Z186⟩,⟨Z1122,Z3997,Z1122,Z1122⟩,(R u101 Z1938 101),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨Z460,Z3639,Z460,Z460⟩,⟨(R Z1313 u58 58),Z4091,(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2170,Z2797⟩,⟨⟨Z664,Z3805,Z664,Z664⟩,⟨(R u96 Z1537 96),Z4166,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u37 Z2290 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z821 1),Z3924,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1735,Z2427,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3458,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1163 71),Z4021,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2027,Z2659⟩,⟨⟨Z515,Z3668,Z515,Z515⟩,⟨(R Z1390 u92 92),Z4109,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2226,Z2829⟩,⟨⟨Z702,Z3840,Z702,Z702⟩,Z1572,Z2341,(R u57 Z3015 57)⟩,⟨⟨Z885,Z3941,Z885,Z885⟩,Z1817,Z2463,Z3257⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3524,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1210 96),Z4038,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2061,(R u101 Z2736 101)⟩,⟨⟨Z564,Z3713,Z564,Z564⟩,⟨Z1468,Z4132,Z1468,Z1468⟩,Z2242,Z2869⟩,⟨⟨(R u71 Z746 71),Z3878,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1598,Z2366,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z969 u81 81),Z3958,(R Z969 u81 81),(R Z969 u81 81)⟩,Z1857,Z2487,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),(R u96 Z3309 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z3964,Z993,Z993⟩,(R Z1867 u116 116),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z362 71),Z3545,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1221,Z4043,Z1221,Z1221⟩,(R u57 Z2076 57),Z2755⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨Z1473,Z4137,Z1473,Z1473⟩,Z2253,Z2882⟩,⟨⟨Z758,Z3883,Z758,Z758⟩,(R u96 Z1641 96),Z2372,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z152,Z3336,Z152,Z152⟩,⟨Z1076,Z3986,Z1076,Z1076⟩,(R u37 Z1909 37),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨⟨Z444,Z3593,Z444,Z444⟩,⟨(R u121 Z1265 121),Z4064,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2147,Z2781⟩,⟨⟨(R Z621 u5 5),Z3778,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1519,Z4154,Z1519,Z1519⟩,Z2269,(R u57 Z2920 57)⟩,⟨⟨(R u96 Z796 96),Z3912,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u101 (R u65 Z1698 65) 101),Z2392,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z247,Z3405,Z247,Z247⟩,⟨(R u7 Z1135 7),Z4004,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 (R u7 Z1973 7) 37),Z2648⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3647,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z4097,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,Z2195,Z2803⟩,⟨⟨Z680,Z3824,Z680,Z680⟩,(R u96 Z1542 96),(R u101 Z2310 101),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z868,Z3930,Z868,Z868⟩,(R Z1760 u66 66),Z2437,Z3231⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3479,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z4026,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2033,Z2664⟩,⟨⟨Z538,Z3689,Z538,Z538⟩,⟨(R u28 Z1398 28),Z4114,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2231,Z2839⟩,⟨⟨(R u7 Z714 7),Z3861,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1583 96),Z2346,(R u121 Z3036 121)⟩,⟨⟨Z932,Z3947,Z932,Z932⟩,Z1822,Z2472,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z3972,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u37 Z1875 37),Z2557⟩,⟨⟨(R u71 Z366 71),Z3564,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1226 96),Z4047,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u121 Z2096 121),Z2762⟩,⟨⟨Z590,Z3752,Z590,Z590⟩,⟨Z1497,Z4141,Z1497,Z1497⟩,Z2257,Z2887⟩,⟨⟨Z769,Z3895,Z769,Z769⟩,(R u96 (R Z1653 u92 92) 96),Z2376,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z160,Z3351,Z160,Z160⟩,⟨Z1094,Z3990,Z1094,Z1094⟩,Z1931,Z2606⟩,⟨⟨Z451,Z3610,Z451,Z451⟩,⟨Z1288,Z4083,Z1288,Z1288⟩,Z2158,Z2788⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3784,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u96 Z1528 96),Z4158,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2273,(R u57 Z2924 57)⟩,⟨⟨(R u96 Z801 96),Z3916,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1724,Z2406,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3436,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1143 7),Z4010,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u101 (R u71 Z1999 71) 101),Z2652⟩,⟨⟨Z496,Z3654,Z496,Z496⟩,⟨(R u28 Z1347 28),Z4101,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2219,Z2807⟩,⟨⟨Z694,Z3828,Z694,Z694⟩,Z1546,Z2330,(R u57 Z3002 57)⟩,⟨⟨Z877,Z3934,Z877,Z877⟩,Z1773,Z2450,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3498,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1186,Z4030,Z1186,Z1186⟩,Z2054,(R u37 Z2703 37)⟩,⟨⟨Z546,Z3694,Z546,Z546⟩,⟨(R u28 Z1408 28),Z4119,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2235,Z2855⟩,⟨⟨(R u7 Z723 7),Z3866,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u96 Z1588 96),Z2351,(R u121 Z3040 121)⟩,⟨⟨Z943,Z3951,Z943,Z943⟩,Z1831,Z2476,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3324,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z3976,Z1025,Z1025⟩,(R u101 Z1891 101),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3570,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z4052,Z1235,Z1235⟩,Z2126,Z2767⟩,⟨⟨(R Z597 u92 92),Z3758,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1505,Z4145,Z1505,Z1505⟩,Z2261,Z2901⟩,⟨⟨(R Z779 u32 32),Z3900,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u96 (R Z1657 u92 92) 96),Z2380,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z164,Z3372,Z164,Z164⟩,⟨Z1100,Z3994,Z1100,Z1100⟩,(R u101 Z1935 101),Z2619⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨(R u28 Z1300 28),Z4087,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R Z2167 u122 122),Z2793⟩,⟨⟨Z654,Z3791,Z654,Z654⟩,⟨Z1532,Z4163,Z1532,Z1532⟩,(R u37 Z2281 37),(R u57 Z2928 57)⟩,⟨⟨Z806,Z3921,Z806,Z806⟩,Z1729,Z2415,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3445,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1149 7),Z4017,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2023,Z2656⟩,⟨⟨Z509,Z3663,Z509,Z509⟩,⟨Z1384,Z4106,Z1384,Z1384⟩,Z2223,Z2815⟩,⟨⟨Z698,Z3833,Z698,Z698⟩,Z1568,Z2336,(R u57 Z3012 57)⟩,⟨⟨Z882,Z3938,Z882,Z882⟩,Z1799,(R Z2460 u64 64),Z3247⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3509,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,Z4034,Z1198,Z1198⟩,Z2058,(R u37 Z2719 37)⟩,⟨⟨(R u28 Z552 28),Z3708,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 Z1415 28) u32 32),Z4125,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2239,Z2862⟩,⟨⟨(R u71 Z739 71),Z3875,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,Z2361,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z961,Z3955,Z961,Z961⟩,Z1844,Z2484,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3331,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u5 5),Z3981,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1899 101),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z398 1),Z3578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z4057,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2140 u58 58),Z2771⟩,⟨⟨Z605,Z3763,Z605,Z605⟩,⟨Z1509,Z4149,Z1509,Z1509⟩,Z2265,Z2909⟩,⟨⟨(R u96 Z790 96),Z3905,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u37 (R u1 Z1672 1) 37),Z2385,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨(R Z1123 u82 82),Z3998,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u101 Z1939 101),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z4092,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,Z2177,Z2799⟩,⟨⟨Z668,Z3806,Z668,Z668⟩,⟨(R u96 Z1538 96),Z4167,(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u37 Z2294 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z823 1),Z3925,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1749,Z2430,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3469,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z4022,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2028,Z2660⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,⟨(R Z1391 u92 92),Z4110,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2227,Z2830⟩,⟨⟨Z704,Z3854,Z704,Z704⟩,(R Z1574 u32 32),Z2342,(R u121 Z3026 121)⟩,⟨⟨Z887,Z3942,Z887,Z887⟩,Z1818,Z2464,Z3258⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3525,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1213 96),Z4039,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2064,(R u101 Z2740 101)⟩,⟨⟨Z568,Z3715,Z568,Z568⟩,⟨Z1469,Z4133,Z1469,Z1469⟩,Z2243,Z2871⟩,⟨⟨(R u71 Z748 71),Z3879,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1605,Z2367,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z970,Z3959,Z970,Z970⟩,Z1859,(R u57 Z2490 57),(R u96 Z3305 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
