import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7181033515) (lf 136904298930389) (lf 2007269)) (node (node (lf 1302663) (lf 16643981391) (lf 1302663) (lf 1302663)) (lf 93696104730989123407757334) (lf 123710025212113) (lf 8389533793)) (node (lf 48930482233353) (lf 15637995717) (lf 62129454243941) (lf 3211591)) (node (lf 11476967587) (lf 5839151123) (lf 69826572574823) (lf 3473785))) (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 14832853203) (lf 17114783975)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 11585104749883086422042) (lf 6778806307) (lf 3211529)) (node (lf 3959676955) (lf 745551) (lf 16175145191) (lf 3539285)) (node (lf 15369281699) (lf 119311307530437) (lf 9372026984762365821102) (lf 3244417))) (node (node (node (lf 1122439) (lf 1015866) (lf 1122439) (lf 1122439)) (lf 62125695639569) (lf 6241820749) (lf 2056315)) (node (node (lf 10268876947) (lf 131956831289446) (lf 10268876947) (lf 10268876947)) (lf 12819243169) (lf 13134568226422339960868) (lf 3391773)) (node (lf 4228112407) (lf 14832771277) (lf 7449960547) (lf 3375461)) (node (lf 100617059377319) (lf 103367511405016791359471638) (lf 1085498367650955440) (lf 15301927012))) (node (node (node (lf 11342585993) (lf 1015875) (lf 11342585993) (lf 11342585993)) (lf 1466531) (lf 105785658228184424664121374) (lf 140204310388927)) (node (lf 87421443301523) (lf 11953940561512599404548) (lf 108203214782563847118798886) (lf 3408183)) (node (lf 2214797329) (lf 1958095) (lf 8389501035) (lf 3285391)) (node (lf 57728186064937) (lf 53332287348761) (lf 2007219) (lf 13892780056)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 11678343330) (lf 136903762026649) (lf 8121147495)) (node (node (lf 1187857) (lf 17046683727) (lf 1187857) (lf 1187857)) (lf 1107989974220161190) (lf 123709890961617) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 14027366537) (lf 62129454243881) (lf 3342663)) (node (lf 15235080355) (lf 14295916691) (lf 110621361574202983892762670) (lf 3219847))) (node (node (node (lf 11074084997) (lf 12214829110) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 16846151899) (lf 16577781943)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 69823216705591) (lf 15504023779) (lf 3260687)) (node (lf 10604470418) (lf 1679555) (lf 15638257833) (lf 3473751)) (node (lf 15369281669) (lf 121510330671253) (lf 111225344864161882050265136) (lf 12214919222))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 11879653521) (lf 123709890928845) (lf 8523833403)) (node (node (lf 117108257235077) (lf 136355548954736) (lf 117108257235077) (lf 117108257235077)) (lf 581699) (lf 128108474179749) (lf 3359011)) (node (lf 10805829783) (lf 13758931085) (lf 16040960235) (lf 3539301)) (node (lf 127005338427555) (lf 122609976533143) (lf 974899) (lf 16107233392))) (node (node (node (lf 106501) (lf 14227767375) (lf 106501) (lf 106501)) (lf 1466533) (lf 123710025195679) (lf 1148555360443678910)) (node (lf 118208171548823) (lf 14295801989) (lf 131407277777063) (lf 3522871)) (node (lf 10805829785) (lf 132506252353741) (lf 8389533805) (lf 3482023)) (node (lf 89464347826477860678582280) (lf 66526426865689) (lf 2023603) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 1351139265060618276) (lf 16711884953) (lf 8523800631)) (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (lf 9076653868811560468630) (lf 8302034753247350751392) (lf 3293443)) (node (lf 88520954929289) (lf 15638077577) (lf 66527500738601) (lf 3342667)) (node (lf 55528088969251) (lf 8043744303020015894674) (lf 140203907735783) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1695802) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 53332555817045) (lf 13872496543862660726840)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 17114325175) (lf 15504007331) (lf 3391763)) (node (lf 6241345549) (lf 1925327) (lf 16712016101) (lf 3211615)) (node (lf 56627600613411) (lf 9002984002601856041108) (lf 132507192074417) (lf 1105999))) (node (node (node (lf 9740061023700435124228) (lf 15301640259) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1080961229026295952) (lf 121510666338508) (lf 17114816731)) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 8707908163813707907236) (lf 3408169)) (node (lf 14966579355) (lf 8707854109071898083468) (lf 16040943843) (lf 3506535)) (node (lf 8486285992611741450374) (lf 9076770979996205891734) (lf 811091) (lf 1106044))) (node (node (node (lf 385041) (lf 15033172047) (lf 385041) (lf 385041)) (lf 2007189) (lf 140202699612375) (lf 8523849849)) (node (lf 118209782145171) (lf 8412670172895966150788) (lf 135805189808295) (lf 3440955)) (node (lf 123705863905425) (lf 16174948497) (lf 132507057873125) (lf 3473779)) (node (lf 128104447402149) (lf 136903762043093) (lf 1859795) (lf 10201563160)))) (node (node (node (node (lf 1409359877) (lf 13893025846) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 6241869907) (lf 17114800375)) (node (node (lf 11879587985) (lf 14228095060) (lf 11879587985) (lf 11879587985)) (lf 66524279021593) (lf 1013430876934635680) (lf 3490053)) (node (lf 972861642219094152) (lf 1044953874094915720) (lf 136904835916005) (lf 3391829)) (node (lf 55528088969221) (lf 12544182333624451366932) (lf 131407411994799) (lf 3359103))) (node (node (node (lf 73735) (lf 15301640250) (lf 73735) (lf 73735)) (lf 3288719401) (lf 53332555767885) (lf 136905708437720)) (node (node (lf 1677893637) (lf 131956697071716) (lf 1677893637) (lf 1677893637)) (lf 140200551833759) (lf 13134568226422340206660) (lf 3408153)) (node (lf 1279072873855746060) (lf 1053962173398220994) (lf 136905372803241) (lf 3440993)) (node (lf 56628540203047) (lf 48934106587207) (lf 132507057660081) (lf 14362402902))) (node (node (node (lf 10268778629) (lf 16107044931) (lf 10268778629) (lf 10268778629)) (lf 3691405331) (lf 69825498701911) (lf 8523604031)) (node (lf 47832447000599) (lf 55531042086981) (lf 1892455) (lf 3375405)) (node (lf 8191210140627843104918) (lf 909391) (lf 1941613) (lf 3359083)) (node (lf 57727112241189) (lf 53332287348821) (lf 2023669) (lf 100065759117336))) (node (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93694038668630720082395158) (lf 9371950412022486253726) (lf 8523817057)) (node (lf 7896026205551489900678) (lf 15503909063) (lf 9076843046387410583718) (lf 3178821)) (node (lf 1335331) (lf 5839167571) (lf 130307833233612) (lf 3375481)) (node (lf 1044928033423917192) (lf 123709622509721) (lf 16712114405) (lf 11274838056))))) (node (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 3959775267) (lf 123709622493337) (lf 2007253)) (node (node (lf 1433735) (lf 16644694136) (lf 1433735) (lf 1433735)) (lf 93696104730988573316399126) (lf 123710025212065) (lf 8121098337)) (node (lf 84628054144109948558278664) (lf 13356277897) (lf 66527500755045) (lf 3227975)) (node (lf 12013838499) (lf 102157552558725185994768402) (lf 62129856897071) (lf 3506553))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 91277957943850287122169894) (lf 16846135515) (lf 17114783959)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 7181492323) (lf 3162383)) (node (lf 3959644179) (lf 876623) (lf 132506789404841) (lf 3359063)) (node (lf 11342749829) (lf 121510330785989) (lf 9372022478413690945710) (lf 10201653272))) (node (node (node (lf 1237127) (lf 17046683706) (lf 1237127) (lf 1237127)) (lf 11879702697) (lf 8389369941) (lf 8523849851)) (node (node (lf 117108257235091) (lf 136354877866086) (lf 117108257235091) (lf 117108257235091)) (lf 1450145) (lf 130307766132963) (lf 3522845)) (node (lf 6375858207) (lf 15906513101) (lf 8255299691) (lf 3391845)) (node (lf 127005338443943) (lf 103367511432038939215052822) (lf 1085497268139327664) (lf 15435874311))) (node (node (node (lf 11342651529) (lf 1597564) (lf 11342651529) (lf 11342651529)) (lf 1466515) (lf 105785658223678075989245982) (lf 140204310257855)) (node (lf 100615582834835) (lf 14295867589) (lf 108203214755541699262988326) (lf 3424567)) (node (lf 6509830169) (lf 1712209) (lf 68727060930661) (lf 3309935)) (node (lf 89464347826477860678582308) (lf 66526426882073) (lf 2056439) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 15704899755) (lf 16711950553) (lf 8121147479)) (node (node (lf 3288473609) (lf 17047347326) (lf 3288473609) (lf 3288473609)) (lf 1107989974220161174) (lf 123709890961569) (lf 3195139)) (node (lf 84628054252200188107194376) (lf 14564237449) (lf 66527500754985) (lf 3162443)) (node (lf 8338730055520019054755) (lf 14698602707) (lf 132507192090855) (lf 3375485))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 14967070875) (lf 16577650871)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 11732696719070832476190) (lf 15772459235) (lf 3293455)) (node (lf 14631026843) (lf 1794253) (lf 136905372803301) (lf 3490135)) (node (lf 1026913085091496068) (lf 9003002018649834406084) (lf 132507192107241) (lf 1105978))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 16174686377) (lf 1008927827197329612) (lf 8255266875)) (node (node (lf 14295441557) (lf 16107143280) (lf 14295441557) (lf 14295441557)) (lf 680003) (lf 130307497435301) (lf 3457315)) (node (lf 12819112095) (lf 15906611405) (lf 15906726115) (lf 3359079)) (node (lf 127005875298467) (lf 9076798002144061571270) (lf 1007715) (lf 16643981319))) (node (node (node (lf 630797) (lf 14228774996) (lf 630797) (lf 630797)) (lf 1466517) (lf 140202833862871) (lf 1148555360443547838)) (node (lf 118209782161559) (lf 15369543813) (lf 131407143526567) (lf 3309881)) (node (lf 123705863954585) (lf 123709085556881) (lf 8389501029) (lf 3359091)) (node (lf 89464347826477860678565896) (lf 66526963769369) (lf 2056419) (lf 126454038577176)))) (node (node (node (node (lf 1597603) (lf 12214288438) (lf 1597603) (lf 1597603)) (lf 1351139264657915916) (lf 9150593986187843240088) (lf 7986798679)) (node (node (lf 10805715081) (lf 126458065109076) (lf 10805715081) (lf 10805715081)) (lf 31339772715033) (lf 1013431976714764448) (lf 3326211)) (node (lf 119307280490633) (lf 1044953874766020804) (lf 66528037642281) (lf 3227987)) (node (lf 6778298403) (lf 1744981) (lf 132507192058031) (lf 3473789))) (node (node (node (lf 13221666949) (lf 14227767354) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 68725718605909) (lf 136905775456473)) (node (node (lf 1677893651) (lf 15033401440) (lf 1677893651) (lf 1677893651)) (lf 17114325167) (lf 15772442787) (lf 3522835)) (node (lf 6241296397) (lf 1794243) (lf 136904835899561) (lf 3244383)) (node (lf 30239724216359) (lf 9003002017000365523092) (lf 132507191877809) (lf 1695879))) (node (node (node (lf 84122371432581) (lf 15302418532) (lf 84122371432581) (lf 84122371432581)) (lf 1466419) (lf 123160135106764) (lf 1711436586065690716)) (node (node (lf 30238247673875) (lf 17046683772) (lf 30238247673875) (lf 30238247673875)) (lf 1728707) (lf 9003056068993060733092) (lf 3457321)) (node (lf 12819095703) (lf 1695823) (lf 16846282987) (lf 3539303)) (node (lf 8486322024707362447494) (lf 9076798002144061472918) (lf 811059) (lf 17046683655))) (node (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 134152365310100) (lf 140202699612319) (lf 8523849841)) (node (lf 118209782210711) (lf 1630279) (lf 9076870068535266394310) (lf 3211583)) (node (lf 15100813465) (lf 132506252353681) (lf 132507057823949) (lf 3506547)) (node (lf 97318121824393) (lf 119311441764505) (lf 1859763) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 116560447045686) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 6376087579) (lf 16712130791)) (node (node (lf 14027071633) (lf 139652204838996) (lf 14027071633) (lf 14027071633)) (lf 1405189058262908952) (lf 1859683) (lf 3514795)) (node (lf 972865490711134344) (lf 1044953874766020744) (lf 15638257893) (lf 3424597)) (node (lf 6778298373) (lf 12544200348022960848916) (lf 140203773485231) (lf 3383707))) (node (node (node (lf 188423) (lf 15435874362) (lf 188423) (lf 188423)) (lf 62125695688745) (lf 68725987057749) (lf 1121531563521933528)) (node (node (lf 5704458261) (lf 136354743648356) (lf 5704458261) (lf 5704458261)) (lf 1144019320927797406) (lf 13134568226422340206628) (lf 3473689)) (node (lf 1302559) (lf 1679437) (lf 16175145129) (lf 3490145)) (node (lf 96218610196643) (lf 48934106488855) (lf 1085498367919587536) (lf 15033171975))) (node (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 3959840803) (lf 53332690001951) (lf 69826438225983)) (node (lf 47832446984211) (lf 55530505150469) (lf 61029808365639) (lf 3522861)) (node (lf 1318945) (lf 1712335) (lf 62129722712165) (lf 3441003)) (node (lf 57727649128487) (lf 66526426882133) (lf 2056437) (lf 10201022488))) (node (node (node (lf 1187975) (lf 15436734566) (lf 1187975) (lf 1187975)) (lf 93696104730989123407855654) (lf 1843297) (lf 8523751521)) (node (lf 7896026205551422750854) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3227973)) (node (lf 6644129827) (lf 6107603027) (lf 131957302001868) (lf 3408249)) (node (lf 1044931881915957384) (lf 16711885015) (lf 16712114389) (lf 13087604776))))) (node (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 7181131819) (lf 16711885013) (lf 2023543)) (node (node (lf 1433759) (lf 1015887) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 123710025179297) (lf 1729451534196801632)) (node (lf 84628054252200188107210772) (lf 14564335815) (lf 57731273498665) (lf 3260743)) (node (lf 15235063971) (lf 14430150867) (lf 61030076833839) (lf 3539321))) (node (node (node (lf 78582687194285503361908741) (lf 131953610063926) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702699) (lf 14832853147) (lf 17114783927)) (node (node (lf 82814444134824463330082835) (lf 136353804124246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638576148527) (lf 6913024035) (lf 3211535)) (node (lf 6107389979) (lf 12175328519692063703106) (lf 16712016103) (lf 3408215)) (node (lf 15369314469) (lf 121510330785941) (lf 1974385) (lf 11274616839))) (node (node (node (lf 1368199) (lf 1597519) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 8389369933) (lf 8389615707)) (node (node (lf 14295408787) (lf 15436054630) (lf 14295408787) (lf 14295408787)) (lf 12752126112) (lf 130307497681061) (lf 3490079)) (node (lf 86441664369572614550798358) (lf 14832738501) (lf 7181459499) (lf 3424613)) (node (lf 127005875314855) (lf 103367511432038389123694614) (lf 974947) (lf 15436144742))) (node (node (node (lf 6198790635083801870468) (lf 17046683715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282388643) (lf 123710025195735) (lf 140203773386943)) (node (lf 118207768879251) (lf 15369609413) (lf 108203214782563847118569510) (lf 3473719)) (node (lf 53328528744465) (lf 15101206733) (lf 62129722662989) (lf 3408241)) (node (lf 89464347790445215167578120) (lf 66526963769429) (lf 2023651) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 7315267627) (lf 15101272217) (lf 8121147447)) (node (node (lf 5435957257) (lf 117661971955796) (lf 5435957257) (lf 5435957257)) (lf 1107986125593821334) (lf 123709890896033) (lf 3227907)) (node (lf 88520954929301) (lf 15637979273) (lf 66528037642341) (lf 3195211)) (node (lf 1351717) (lf 14430134419) (lf 140203907735787) (lf 3391869))) (node (node (node (lf 10000375941) (lf 1597498) (lf 10000375941) (lf 10000375941)) (lf 12819226795) (lf 9224371956933029675162) (lf 9372063017957162926262)) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (lf 12819292335) (lf 15369789603) (lf 3326223)) (node (lf 2214813709) (lf 1925325) (lf 16175145189) (lf 3539287)) (node (lf 1368103) (lf 8117540287063797563540) (lf 132507192107217) (lf 1597575))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 123160135155924) (lf 8255135803)) (node (node (lf 14295408773) (lf 139654083887216) (lf 14295408773) (lf 14295408773)) (lf 811075) (lf 9003074085041039229124) (lf 3522851)) (node (lf 14966595743) (lf 14832738445) (lf 16846266603) (lf 3408231)) (node (lf 127005875364007) (lf 8191327264458147414166) (lf 1007699) (lf 16644104312))) (node (node (node (lf 9664831620) (lf 14362001487) (lf 9664831620) (lf 9664831620)) (lf 1351829) (lf 123710025162911) (lf 1148555359906676926)) (node (lf 100615985488019) (lf 125908377247941) (lf 135805726941351) (lf 3359035)) (node (lf 15100813471) (lf 16175079633) (lf 7315693645) (lf 3391859)) (node (lf 97318121824421) (lf 123709622509781) (lf 2056403) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351139265060569100) (lf 1794139) (lf 7986798647)) (node (node (lf 11879456905) (lf 131955623329876) (lf 11879456905) (lf 11879456905)) (lf 66524279136297) (lf 1013431976714698912) (lf 3350935)) (node (lf 720660063086346376) (lf 972891882010476680) (lf 13282196226605860044900) (lf 3342675)) (node (lf 2751766533) (lf 12544200349672429731908) (lf 140203907735727) (lf 3506557))) (node (node (node (lf 13221798021) (lf 14362001466) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715651750) (lf 6241869909) (lf 1121531563521933528)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 17114325151) (lf 8634112179769926238370) (lf 3277079)) (node (lf 1279072873855795220) (lf 1925315) (lf 15638241449) (lf 3277151)) (node (lf 56628003282983) (lf 9003002018649834291348) (lf 132507057856721) (lf 14228185172))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 3959873587) (lf 1826911) (lf 2089087)) (node (lf 47830433718291) (lf 1859779) (lf 9003074083391570215076) (lf 3506473)) (node (lf 14966579351) (lf 647239) (lf 16040943787) (lf 3178857)) (node (lf 8486322024707295297670) (lf 9076798001593970114710) (lf 679987) (lf 17046757502))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 1499191) (lf 140202699579551) (lf 8523849825)) (node (lf 6715326495144419672198) (lf 12027664488512300269574) (lf 9076870068535266394278) (lf 3350935)) (node (lf 15100813457) (lf 8855446076609906966672) (lf 131957302051044) (lf 3539315)) (node (lf 792726454291169416) (lf 15101272279) (lf 1728691) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 104576584825608357357961242) (lf 16712130775)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 11585104751532957909034) (lf 6913040483) (lf 3522821)) (node (lf 972865490711117960) (lf 1044953874766004360) (lf 128108608659625) (lf 3473749)) (node (lf 11342749859) (lf 12544200349672429617172) (lf 140203773452463) (lf 3441023))) (node (node (node (lf 319495) (lf 16107044922) (lf 319495) (lf 319495)) (lf 3288670225) (lf 6510321749) (lf 136905708339416)) (node (node (lf 46730922074117) (lf 15301836900) (lf 46730922074117) (lf 46730922074117)) (lf 1564849) (lf 13134550210374361710628) (lf 3490073)) (node (lf 2080595991) (lf 6241755205) (lf 16712016041) (lf 3514795)) (node (lf 100616656707747) (lf 103367511432038939215151174) (lf 1085498367919587504) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 3959840787) (lf 69825364451415) (lf 115457101795695841518534718)) (node (lf 47832447049751) (lf 55531042021381) (lf 56631493189671) (lf 3359023)) (node (lf 2214846489) (lf 1695943) (lf 7584194667) (lf 3211631)) (node (lf 57728185999399) (lf 48934106603545) (lf 2007267) (lf 13087473688))) (node (node (node (lf 1302673) (lf 16107044943) (lf 1302673) (lf 1302673)) (lf 93696104730989123407855638) (lf 106389051217826615441096736) (lf 8389599345)) (node (lf 1253401) (lf 14027382981) (lf 9076870067985174806694) (lf 3342661)) (node (lf 87650737709102135901454371) (lf 5704933395) (lf 1957999) (lf 3424633)) (node (lf 1044931881915941000) (lf 14564384921) (lf 2040053) (lf 11274936360))))) (node (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 14564368537) (lf 8523817079)) (node (node (lf 927837191354318982) (lf 1695868) (lf 927837191354318982) (lf 927837191354318982)) (lf 855784546461073558) (lf 123710025113761) (lf 3162371)) (node (lf 84628054252196339615170568) (lf 14564335813) (lf 66528037642343) (lf 3293511)) (node (lf 12013854883) (lf 14698586323) (lf 110621361578709332567638062) (lf 3187075))) (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 14967070931) (lf 16577781975)) (node (node (lf 10134659219) (lf 14362312790) (lf 10134659219) (lf 10134659219)) (lf 34638576148511) (lf 106993846205060452603936802) (lf 3244303)) (node (lf 120407194820755) (lf 1695949) (lf 136904835915945) (lf 3424599)) (node (lf 125905424130181) (lf 121510599237781) (lf 7584194641) (lf 11275395112))) (node (node (node (lf 1630343) (lf 14228676692) (lf 1630343) (lf 1630343)) (lf 16174686383) (lf 123709890978005) (lf 8389615675)) (node (node (lf 10268876933) (lf 139653412798566) (lf 10268876933) (lf 10268876933)) (lf 565315) (lf 130307766132901) (lf 3277089)) (node (lf 10805829787) (lf 15906480325) (lf 109412288176133265261609002) (lf 3457381)) (node (lf 100617059360931) (lf 122610110881943) (lf 974931) (lf 16107044871))) (node (node (node (lf 139277) (lf 17047249022) (lf 139277) (lf 139277)) (lf 12282388627) (lf 140202833862875) (lf 1148555360443678942)) (node (lf 100615985504407) (lf 15369674949) (lf 131407277777095) (lf 3506487)) (node (lf 10625756950164884619280) (lf 16174948557) (lf 7584194661) (lf 3457393)) (node (lf 89464347826474012186542088) (lf 53332287332377) (lf 2023635) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 11275305000) (lf 1335443) (lf 1335443)) (lf 7315218469) (lf 136904298930329) (lf 8523800679)) (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (lf 1107989974220062870) (lf 1013431976714764496) (lf 3252619)) (node (lf 119307280507029) (lf 14564335753) (lf 62129454227497) (lf 3244363)) (node (lf 2751766563) (lf 14698569875) (lf 132507192090799) (lf 3416479))) (node (node (node (lf 13221601413) (lf 647226) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 1810525) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819292319) (lf 15772475619) (lf 3358995)) (node (lf 1812111373) (lf 1794255) (lf 132506789388457) (lf 3359067)) (node (lf 30239321546787) (lf 9003002018649834406036) (lf 132507192107185) (lf 1695751))) (node (node (node (lf 9739988966106397196292) (lf 15033983072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686353) (lf 123160135155916) (lf 17114816747)) (node (node (lf 954846693886673028) (lf 16644014200) (lf 954846693886673028) (lf 954846693886673028)) (lf 1614019) (lf 9003074085041039229092) (lf 3375401)) (node (lf 12819095707) (lf 15906480269) (lf 15906726059) (lf 3457383)) (node (lf 6715398561535624495238) (lf 9076798002144061571222) (lf 1007667) (lf 1015815))) (node (node (node (lf 13691363460) (lf 14362992726) (lf 13691363460) (lf 13691363460)) (lf 2007205) (lf 140202833862815) (lf 1148553160883421374)) (node (lf 118208171532435) (lf 125908377182341) (lf 131407143297191) (lf 3391803)) (node (lf 10805780625) (lf 15101206673) (lf 8389501005) (lf 3424627)) (node (lf 92919941079177) (lf 14564384981) (lf 2056371) (lf 136349643374616)))) (node (node (node (node (lf 1089541) (lf 12214460470) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 6376104027) (lf 7986667575)) (node (node (lf 14026940553) (lf 136353669906516) (lf 14026940553) (lf 14026940553)) (lf 66524279136281) (lf 1013431976446263456) (lf 3482023)) (node (lf 972865490711134356) (lf 1044949476048404616) (lf 132506789404901) (lf 3375445)) (node (lf 6778331173) (lf 12544200349672429731860) (lf 140203773485287) (lf 3539325))) (node (node (node (lf 1105927) (lf 15033172026) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 8389369947) (lf 136905708437736)) (node (node (lf 5704425491) (lf 126459138850916) (lf 5704425491) (lf 5704425491)) (lf 140200551833775) (lf 1876069) (lf 3375385)) (node (lf 1279072873855795212) (lf 1925339) (lf 16712081641) (lf 3318163)) (node (lf 56628540153895) (lf 1761367) (lf 132507057856689) (lf 14362001415))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 3691405347) (lf 53332690034775) (lf 8523735103)) (node (lf 30238650343447) (lf 1613893) (lf 9003074085041038983332) (lf 3522857)) (node (lf 14966841503) (lf 778319) (lf 9224444023324234498218) (lf 3228009)) (node (lf 1384489) (lf 1777753) (lf 13651140118577370775602) (lf 92369177608216))) (node (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 34638307680279) (lf 8265145767599913156766) (lf 8523817073)) (node (lf 7895918115861830975622) (lf 12027736546106338197510) (lf 8781695141208057757862) (lf 3547567)) (node (lf 1008894837821472912) (lf 1728595) (lf 131957302051020) (lf 3252619)) (node (lf 1044931881915957412) (lf 136904298930391) (lf 9224480056518695862450) (lf 11274764328)))) (node (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 14967087323) (lf 16712130743)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957909018) (lf 7181475939) (lf 3547567)) (node (lf 1269787) (lf 647245) (lf 136905372803303) (lf 3490133)) (node (lf 125905424130211) (lf 121510599237843) (lf 8855513644349823500462) (lf 3211649))) (node (node (node (lf 581639) (lf 16643981370) (lf 581639) (lf 581639)) (lf 7583703081) (lf 8389402717) (lf 136905574121688)) (node (node (lf 5704425477) (lf 139653278580836) (lf 5704425477) (lf 5704425477)) (lf 1564833) (lf 13134568224772871192612) (lf 3522841)) (node (lf 6375596059) (lf 14027432133) (lf 1925227) (lf 3342691)) (node (lf 127004935774371) (lf 103367511432038939215151126) (lf 1085498367919390896) (lf 15301640199))) (node (node (node (lf 10268844169) (lf 16644595832) (lf 10268844169) (lf 10268844169)) (lf 1499315) (lf 105784551419033653416149022) (lf 140204578824415)) (node (lf 84023517546408279781031942) (lf 11953868503918561476612) (lf 108203214782563847118798918) (lf 3359031)) (node (lf 6509830175) (lf 1827023) (lf 7315742821) (lf 3244399)) (node (lf 57727112241161) (lf 66526963769431) (lf 2007251) (lf 10201194520))) (node (node (node (lf 1433745) (lf 16107823216) (lf 1433745) (lf 1433745)) (lf 93696104703966975552176150) (lf 123710025212121) (lf 8389599329)) (node (lf 48929945346057) (lf 14564253893) (lf 1908841) (lf 3162439)) (node (lf 11208532131) (lf 6107619411) (lf 62129856929895) (lf 3449251)) (node (lf 3959808043) (lf 15101272277) (lf 16443547861) (lf 13892911144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235628685031181 0x235445b85071171 0x235e17383aa91ab 0x236644683df111d) (w 0x236e1ef83eb0fc9 0x6e60dc858309c1 0x160e32786510671 0x1e3446ec78f0ef5)) (q (w 0x238619b845091bf 0x1ddc38748e38af2 0x239600083250d1a 0xf52473c78f0e31) (w 0x1da43a348e98716 0x4347868c91d7 0x1a2c3c486a48d1f 0x484476c00100f2))) (q (q (w 0x4e409a80690246 0x23c629c863691df 0x6aa479c1850969 0x170a47ac005001e) (w 0x14bc12681fd012e 0x23e63cd86de91ef 0x1d043a5c79b0e95 0x6dc25d84e111f7)) (q (w 0x23f630a849d032e 0x125247fc8f90ef1 0x17ec31c490186e6 0x1e3c3c649038812) (w 0x24162fe88f08f1b 0x19aa34dc69b0e3d 0xb5c1cc471f8562 0x24262ac8652920f)))) (q (q (q (w 0x242e0b68175010d 0x1a5603c86950d59 0x174c13f46ad8e12 0x133a486c61509c2) (w 0x16c42d781e3031a 0x1dac2eb490f846e 0x30c1c483ae8ed7 0x244e3c786b89223)) (q (w 0x138248ac3850795 0x1dfc3934917836e 0x1b8e3bf86e28e4f 0x1de248cc385079d) (w 0x1dfc3be491b8e96 0x247612f828a8efb 0x1ba23ccc79b0f31 0xe141e846e98d3e))) (q (q (w 0x132626483b0923f 0x18da39dc73d0e75 0x18da28cc61b0a32 0xe8426949218c32) (w 0x54c07b43a18be2 0x113a491c289051a 0x1e243864925866e 0x249e03c83250d4a)) (q (w 0x1b7e36f879b0d6d 0xfc630e83f10c71 0x18fa494c8f90d9d 0x187c31c492b8a66) (w 0x24be12585c0925b 0x24c629a81a503f1 0x24ce20883fd1149 0x46249ac6031131))))) (q (q (q (q (w 0x7ea49bc0cb080e 0x5cc40249398496 0x20b43d580149277 0x1d163bf8744927b) (w 0x126249fc389015d 0x21ac043494186da 0x17c41d549438f6a 0x211e4238014928b)) (q (w 0xe644a3c8e70ef5 0x101c06181189293 0x24fe062893e9297 0x253621e83e50739) (w 0x170a4a7c623079d 0xde41cc495186da 0xc6419f82f092a7 0xe1c1d749558636))) (q (q (w 0x25663c7874292af 0x1d0a4adc243010d 0x1e3c3b2474391ba 0x1a7c36147658e32) (w 0x90c0e081fa8d87 0x2576156828691bb 0x8a40a5c14b010d 0x25862f4828e92bf)) (q (w 0x25760e0895d055a 0x258e16782d10631 0x18943344965802a 0x103c08d49678562) (w 0x140c25e496982e6 0xf5c318496b893a 0x6f4132828c92db 0x25c617384d292df)))) (q (q (q (w 0x1da43c949738bfe 0x186c30e82fa92eb 0x25e61c483b092ef 0x25ee17c862707a1) (w 0x1c124bec6970f01 0x165404347058ec2 0x189415c828a92ff 0x1b063c786c09303)) (q (w 0x18fa4c1c4a90999 0x104431ec63d0bb2 0x261612281fa8c7f 0x7f24c3c1c1010d) (w 0x92c4c4c1fb02fe 0xacc15a80869317 0xdb42068498931b 0x264629b8634931f))) (q (q (w 0xf3a4c9c53d0c7d 0x189414549958bda 0x26660d28272932f 0x133a386c70d0649) (w 0x18ac145499b895a 0x267e17384cc933b 0xeca4d0c22f03f5 0xaa413e49a3885e)) (q (w 0x1dfc38d49a58c22 0x17024d3c7910e37 0xa724d4c595048a 0xde41df49ab8c92) (w 0x53e0a78128935b 0x12ea4d7c52905f5 0x1c2c19249b1893a 0xdc404346898d12)))))) (q (q (q (q (q (w 0x93c12380868e17 0x26d615886689367 0xc624dbc5eb0cd1 0x133202cc05905d2) (w 0x21a4dcc5710956 0x23e43c549bb848a 0x26fe0b98498937b 0x25fa4e0c0e7010d)) (q (w 0x134a4bfc16d02ea 0x270e2ff81a705de 0x12a4173851b09a5 0x271e17683aa938b) (w 0x27260b782490589 0x18da391c79b0e45 0x78a4e5c5f90a56 0x9ea4e6c505036e))) (q (q (w 0x13e24e7c615036e 0x12a431382f90a36 0x274e075828c93a3 0x275632985cb0975) (w 0x1af24ebc2eb09a5 0xa9413d46bd8e7a 0x6540f549d98366 0x27760de828893b7)) (q (w 0x7d24efc53b0b85 0x147426741118222 0x278e30488c693c3 0x18d24f2c40f0c71) (w 0x3ac14549e78a62 0x27ae22a847c93d3 0x27b625e85d10731 0xf424f7c4110c75)))) (q (q (q (w 0x256436849f181d6 0x1c66489871893e7 0x20aa387c70f0649 0x3c414649138c1a) (w 0x24a649481e893eb 0xe5a4fbc517099d 0xde44fcc631128e 0x71414449fb8c16)) (q (w 0x27fe47f863093fb 0x1b4a34bc6970da5 0x149431a46d392fa 0x25f624e84de8c6b) (w 0x1afa352c6a500f1 0x25d43a3469f8d3e 0x1d1e2be85be8d7f 0x9f24bac563117d))) (q (q (w 0x248a500c0d90c2e 0x25d44664a03837a 0x7a24bac5390a66 0xfdc31c4a05835a) (w 0x194c4d38396940f 0x35c06988ec9413 0x1a3405980009417 0x17341cb468d8eee)) (q (w 0x2836205863c8b9b 0x10ec1cb4a0f8a6e 0x128c25288e49423 0x285603183189427) (w 0x174c32986bf0975 0x178c1444a178b9e 0xeb42ef83b49433 0xed62fa83b0875b))))) (q (q (q (q (w 0x52a50dc60304e6 0x52e146828b045e 0x12ea50ec5e70755 0x127428289cd13e6) (w 0x279e2fc89e693e7 0x17da192c7110649 0x13ca388c6210962 0xe5250fc6210b22)) (q (w 0x18c0fd4947928e 0x1bee3bb86fa9443 0x1a1e3c386870001 0x934511c06103f5) (w 0x70c2c984f4944b 0x17da513c5d90bba 0x12ac2d14a298c56 0x20b42c14a2b8952))) (q (q (w 0x28be2548a1e945b 0x1136229832b0899 0x22e2229c52d0999 0xf02518c56b0ad2) (w 0x17742684a3386f2 0xd6c2e044d189ae 0xcb447044d786c2 0x19bc2f1866c91c3)) (q (w 0x19be02e809e8cdb 0x46a51ac98d0cd5 0xae40434a3781d6 0x7142cf4a39856e) (w 0xd842f785530512 0x28ee312866d0cd6 0xb144adc24912b5 0xc6a51ec48308de)))) (q (q (q (w 0x11bc4d98041008e 0x28fe0b9840d092e 0x29064c6846f0cd9 0x290e16782d10625) (w 0x16fa522c5ed0ccd 0x291e240846f1366 0x19b4524c2a3139d 0xd7c40c87ff10f6)) (q (w 0xb5c1894a4b86c2 0xdbc2c18a34949b 0x188c23584970682 0xabc15680868b07) (w 0xd141a08312946b 0x278e30389e2949f 0x2946210841f0795 0x170c1a585490671))) (q (q (w 0x38c08a4a538b82 0xa24073898694ab 0xde41cb49878516 0xb5c058839a94af) (w 0x296e07283ce94b3 0x9fa52ec0e1022d 0x26543354a5f81a2 0x2986311846b07ea)) (q (w 0x19b2531c6471079 0x5d4485898d0b2a 0xfd42c14a658906 0x14842c885c08b07) (w 0xbc616782f094cf 0x20d2521ca4314a5 0x116641b884308b2 0x294e305860d1039))))))) (q (q (q (q (q (q (w 0x29a61f283db1139 0x29ae1f283e90fcd 0x287a489c6071225 0x1aa24dbc591136e) (w 0x179c1e946a98ec2 0x160c41a43cd879a 0x125a1e9c7ab105a 0x19a22c1c35f06b6)) (q (w 0x15f42de47618b2e 0x29b62c885bc905b 0x194a537c5590b7d 0x17da46fc63111be) (w 0xdcc2df4187830e 0xd2c2df4a71849e 0x18c08e4a738682 0x29de2ca85be94eb))) (q (q (w 0x19f453cc6711199 0x108c20f866a94f7 0x29fe2f7866a94fb 0x2a0631580f30515) (w 0x2a0e1ed83e90fc9 0xd34542c02d00dd 0x2a1e02e866f023a 0x386070838f015d)) (q (w 0x129c34986f50e7d 0x1e6c3b544a78002 0x1dae2d9866c8e7f 0x11ac1b683f5091d) (w 0x2a2e078828a9513 0x257a546c4ad0315 0x1e6c37640998132 0x144428988b88ddb)))) (q (q (q (w 0x2a3e234815892bf 0x2548c05503e9 0x176426a468b8d16 0x1aa403c4a938bca) (w 0x2a5617c8a148d53 0x2a5e1bc80d9077d 0x2a6631382f909e5 0x138254dc2b10589)) (q (w 0x2a7e2c08a9d893a 0x168a28cc5f90a31 0xb4417d45a386c2 0x11de1af847685f7) (w 0x12d223cc35f08f1 0xb5447944b585aa 0x16861b085a091e7 0x23621c8c2d30721))) (q (q (w 0x1140ea48d994d2 0x73e02281ce83ab 0x7422cfc3610b3d 0x1140e941d1808a) (w 0x3e602180f883a7 0x3ea07ac04301e9 0x10c07b40fb8086 0xdd61ad837481ef)) (q (w 0xfc2032c04100c9 0xb444bb43f18bf6 0x27162ff89c492ef 0x289a515c3611455) (w 0x17f431b4a278a46 0x37e01d80de94d3 0xbda17ac03f05e9 0xe402742f7807e))))) (q (q (q (q (w 0x14601c8050809f 0x118216fc2c705bd 0xd5c22f446186ae 0x118e1ab846288bf) (w 0xb822c4c3590b11 0xd642c342e1858e 0xe0e16583828b0f 0x24c2495c5f91255)) (q (w 0x9544d2493180c6 0x26be16889ae934b 0x1624d8c5031361 0x5cc4c74059880e) (w 0x289629d8a24931f 0x2a5a0dcc6150371 0x141447e4a9787ba 0x25564b1895491fb))) (q (q (w 0x284a4b1c3db13f5 0xec50549fb859a 0x284e26b8a429417 0x291a51fc36d147d) (w 0xd7c51e4a4386be 0x1a4e3498000947b 0x92000c6910001 0x1a7401246918d32)) (q (w 0x1a663538078804b 0x1e234ec6a300f1 0x1ac405240798d56 0x1a9e35780a48d47) (w 0x512052c6b30149 0x1b2c0be41458d8a 0x1abe364817c8d57 0x88a0bec6cd02f9)))) (q (q (q (w 0x1c541c142238dba 0xe0e38983828d63 0x151a20ec72f0839 0x1d6c2a346b38eb2) (w 0x1b163b685d68a8f 0x175a364c76f0bad 0x1dcc2eb46cb8eea 0x175e3b885d68d9b)) (q (w 0x1aba353c79b0d4d 0x1e6c11146af8f36 0x10763cd841c8447 0x1d3a359c79b0d65) (w 0x1da43b346dd8ed2 0x1aae3b486aa8e27 0x1a4238ac73d0e55 0x1cf40a246918e7a))) (q (q (w 0x1bbe3c786ee828b 0x1b12351c78f0d45 0x1dfc36446c58f1e 0x1b6e37b86da8d93) (w 0x9236bc6f70dad 0x1bdc05240258dee 0x5f637b817c814b 0x1a7237bc7870dfd)) (q (w 0x1e24345469d8f0e 0x1bfe3c4870c8d17 0x1d5a381c7770e05 0x1ddc1c1470d8eee) (w 0x1c1e39b87068707 0x1e2000c7370001 0x1bd434940798e6e 0xb5616a80148d27)))))) (q (q (q (q (q (w 0x52167c2cf0029 0xb4c00a43298652 0xcd619a801485a7 0x52168c2d10029) (w 0x211400a43338666 0x1cae3fd80148deb 0x52397c8670029 0x215c00a473790a6)) (q (w 0x1d3e42580148e7b 0x523abc8150029 0x1f7400a475990be 0x1d9e43180148eb7) (w 0x523b4c84f0029 0x4419c401590b6 0x2600483388023 0xce2009c0130671))) (q (q (w 0xb2417a43398f5a 0xbde16482f685eb 0xbda17ac35505e9 0xd7417d42f786aa) (w 0x1db61ae897685f7 0x1bd2168c04705a1 0x1ecc19c46f58f62 0x1dbe1ae89ae8673)) (q (w 0x1cba395c7a70e55 0x1f0439b472f8faa 0x1cf63e2873c8e6f 0x211a3a7c7b90e9d) (w 0x1ea43ab47718f6a 0x1d663e687588eaf 0x1d9a3adc7a30eb5 0x1ef43b447678fa2)))) (q (q (q (w 0x563e480148ed3 0xf4a3b9c617152d 0x443b843d39062 0x13dc2f284fa8eeb) (w 0x176c2f683b089ef 0x1dfe2ff84d48eef 0x1cba3c3c4a10e7d 0x1e2630389e30396)) (q (w 0x1e3e1a583470765 0x27a3cdc5ff11ad 0x17da3d6c05f06e2 0x1ed62ff87b38956) (w 0x236c44e83e30fcd 0x1d6c1f1874e8fbb 0x165c25785568ff7 0x21161b985c2902b))) (q (q (w 0x211e2ed85ed075d 0x212e45585111009 0x213e310859709e5 0x942429c61104f5) (w 0x1b7c4d2485780fa 0x6bc505485b820e 0x218e0ff88ec90bf 0x219e00980110eb1)) (q (w 0x1dcc15184550cd5 0x6cc42f48d79402 0x1dd6009877490bf 0x236e00980111279) (w 0x18da4bbc3fb114d 0x186c31a49af8a3e 0x2a5e1308766948f 0x852550c37d072d))))) (q (q (q (q (w 0x1a9a551c23d00ce 0x79a353c37d01a6 0x12943574aa58096 0x1345054aa78406) (w 0x2aa6149810b020a 0x2aae02681650215 0x236a433c00910cd 0x14dc31b48db8012)) (q (w 0x6142fb4aad8c3a 0x2abe1fd89e6830b 0x6dc282849d09c5 0x1c0c17b4ab18c2a) (w 0x8ac2cf4ab38d32 0x13e411885a0956b 0xbac2664ab789e6 0x3c00380ce9573))) (q (q (w 0x2af60d489d69577 0xe5a55fc22f03a1 0x2b061f380bb087a 0x1d5a561c7230d6d) (w 0x206400980090022 0x2b1e05380f6958b 0x2b26144828d02a6 0x41a565c1970975)) (q (w 0x20aa01cc03b0072 0x2b02566c6190c3e 0x13f443d4acf86f2 0x2b4e30f863695a3) (w 0x2b3e4568acf1141 0xefa56ac1230541 0x243ba4ad788aa 0x126c0d684f48eeb)))) (q (q (q (w 0x133256cc4bb03c6 0x114a56dc2e50a36 0x10c41cb4add85ca 0x127c25d443186f6) (w 0x102c31a455b8ab6 0x2b8629888bc95bf 0x1caa571c53715a5 0x2b9600480130022)) (q (w 0x2b92503c61d140d 0xb6437f4ae58ffe 0xb82573c55b0982 0xdf41cb8399067a) (w 0x1a7435286f90d16 0xdec20b83968d3b 0x2ba611b81e2882f 0x2bae16582c70731))) (q (q (w 0x49421a84170839 0x6543454aed86f6 0xe5c19e839895df 0xe6611f81e8867b) (w 0x7aa578c33d0dfd 0xb82011c04b0046 0x1a4c37c825b0f0e 0x17da344c3250d12)) (q (w 0x138a3c3c2d305aa 0x6c0f44af3894a 0x64425d401b83c6 0xefc068828a95eb) (w 0x2be61b6849495ef 0x5257dc60b1359 0x21fc00980090022 0x1340b0810a95fb)))))))) (q (q (q (q (q (q (q (w 0x2c0611e81ea95ff 0x1dd2581c2d709a9 0x443b3477590d6 0x2c1644380130012) (w 0xa2a583c57d0aad 0x2c26312825f0562 0x97c585c2b10511 0x1bfa587c625161b)) (q (w 0x156e2ad8ae70aca 0x22f22b2c2a704f9 0x12b426a4ae78c02 0x2c4e17a84e29623) (w 0x9f258ac8e71581 0x78a42fc27b10be 0x276a58bc18f035e 0x2c5c34789db8096))) (q (q (w 0x6b44e888a69633 0x954154827b1402 0x2c762bf84de9637 0x249a58fc38b0bed) (w 0x2c8643a88510f7e 0x249a483c0b1120d 0x133a01cc03915d6 0x2bd2591c4a90a36)) (q (w 0x8c1704af58942 0x129e253873e964b 0x265a3abc2630ead 0x213449349978562) (w 0x23c0854b278f76 0x2ca612a89ce811f 0x239c16e819913d9 0x72c27a4b2b92b2)))) (q (q (q (w 0x1484596c6290962 0x1c3c250868e965f 0x163432786669663 0x95406b85649667) (w 0x276612a89d88acb 0x2cd645189d11181 0x87e10f821b03c5 0x2cde12e837d0d89)) (q (w 0x2b2a59cc58f0b7d 0xbe444e4b3b893e 0xdb41fa8498967b 0x2c9a59fc8b51152) (w 0x1c6c1ca4b2790e2 0xbf42dd4b418f22 0x1e4438d839c9687 0x2d1e2ef84cc968b))) (q (q (w 0x2d261c782630bed 0x2d2e15382a50d31 0x2d36090815d0269 0x295a2a0c5410e7d) (w 0x9843ac4a5787ba 0x97c1394b4f84c6 0x254e1ee895296a3 0x2d4e078838d12f5)) (q (w 0x1b9a557c61d155d 0x14c45064b558e2a 0xdb4205849896af 0x12e42e8839496b3) (w 0x2d762fe8ad296b7 0x2b2a5afc231039d 0x166c3344b618ad6 0x2d962f683ca96c7))))) (q (q (q (q (w 0x134c2ee85f10761 0xa025b3c5ff05ce 0x2da606c83e313fe 0x1654235890b092d) (w 0x95c12c868a96d7 0x8fc2b389f284af 0x3ac48f4b6d832e 0xe044724b6f8c56)) (q (w 0x97c1464b7186fe 0x2cee2af8b3a96e7 0xa2414581cd1381 0x2e408549c1946a) (w 0xd144234b758096 0x119c2494b778eee 0x1b743724b79888e 0x2df652b897696f7))) (q (q (w 0x25da5bfc14901e9 0x1a7c0b1810501b2 0x167a4bbc3e70e42 0x154c14484e90462) (w 0xac4335866d0bde 0x11f422a867b11a6 0x1ce425d85a71196 0x65c38e871b11d6)) (q (w 0x231445e849d16fa 0x2ec27f85250a62 0x18cc21e816307ce 0x14f440785371196) (w 0x25dc5be45a79166 0x18ce149843d0176 0x18cc39cc53d101d 0x169e45985a71052)))) (q (q (q (w 0xbd2319c2930e71 0x2bfc06c80d70d5a 0x1a7c0dc84e3020a 0x185438b87210e96) (w 0x17f431c41b9836e 0x295c453861d0d5b 0x232c462849d0372 0x14f440785370a4a)) (q (w 0xf9c27f88850f9e 0x58c21e85a70c66 0x18ce57080bb1166 0x20a44bbc61f0d59) (w 0x187c2d386ac96fb 0x23122d3c6331052 0xa4c5be46338a4a 0x187c20586ac9703))) (q (q (w 0x2e162fe8a069707 0x10bc22a815b0925 0x36452b8773020a 0x1c545c288a707ba) (w 0x1d343a8869f11ce 0x1ab25c0cb810ea6 0x16044698b858c32 0x18540db8b8109c2)) (q (w 0x12742058b831052 0x232c2d380bb09fe 0x169e57086330a6e 0xc52319c25f0511) (w 0x169c39c4ae185ae 0x1ce612689ba8b4f 0x26ee5008b550ee5 0xbd25aac36706a1)))))) (q (q (q (q (q (w 0x138c5c0c68b0e02 0x2e1e2e3837906fa 0x2e2611782310cd1 0x1e425c5c53d0c75) (w 0x191c4144b8d8d92 0xbbc1674b8f9026 0x2e4e17383b09723 0xb9c5cac4050761)) (q (w 0x98c1308b90972f 0x4125c8c2731436 0x9845014b9982c6 0x25c60d089709407) (w 0x20f25cdc4010c71 0x1a6c3734b9d8a72 0xe5c4738724973f 0x9fc36f81069743))) (q (q (w 0x186c20286348dbf 0x1bf634986fc8c6b 0x149e30d85270c6d 0x170c2dd822b1455) (w 0x16ec11585a29747 0x174425f4ba58b86 0x2ea625785f6974f 0x2b8625e804915c1)) (q (w 0x10bc5d5c3850755 0x2ebe1bc83bc975b 0x2ec608e80a701f5 0xec25d9c0a701e9) (w 0x72c1484bb58162 0x46a5dbc2650c52 0x29fc1454bb980be 0x2eee16b84b894ff)))) (q (q (q (w 0x27ba5dec95916c1 0x2c41d749ef8bfa 0x2a7e2808a9e977f 0x2e2a5e0c42f0755) (w 0xd40fc4bc387f6 0xc40fc4bc58056 0x101431d4bc7804e 0x20f25e4c53d0c77)) (q (w 0x14cc31b4bcb8a6e 0x5240a68a7e979b 0x17bc0aa898094ff 0x26cc2d889b50cda) (w 0x10144c84bcf8562 0x187c47849918bf6 0x17f4208863897a3 0x2ec2218a0897a7))) (q (q (w 0x1a0441b4bd586f2 0x18e4420883d0816 0x2d7429b861f0bfa 0x116c22b892697af) (w 0x2f6630c890288af 0x7525edc5e70761 0x18f25eec4a9095a 0x2e764208673173a)) (q (w 0x27962fe861913c9 0x2f0a482c6191209 0x18fc3ed4bc38c3a 0x14dc339883c97bf) (w 0x210a5efc84117be 0x1f6c2088bdf170a 0x2d405e868a97bf 0xf025f1c10717c3))))) (q (q (q (q (w 0x8bc0e74be58baa 0x26dc50f84fb0962 0x107c50944fb8b22 0x2545ac849717cf) (w 0xc6c01580650126 0x2d66205836d0626 0xe3407a81530cd5 0x11ac1e583cd0bda)) (q (w 0x2fa630e89ca82a7 0x138c06882f307a1 0x2fae47c874b04fe 0x204c5ef829316d9) (w 0x2f2c298883917ae 0x2c543704bcb8c7a 0x20cc1fd883506f2 0x2f2c2058837080a))) (q (q (w 0x15f44864bed97be 0x1164490866d09fe 0x1c8c3a583bf08aa 0xa041518ac10e2e) (w 0xde406c85fd17da 0xfec41b8833106a 0x2f2c1eb840b080a 0x204c1498615036e)) (q (w 0x3d222ccbdf17ae 0x6bc4764ac182aa 0x186c53448ed8366 0x11825e5c4591076) (w 0x14945e54bd78e62 0x1aea22cc4591076 0x110c52b46bb91d6 0x2f7e2b588389797)))) (q (q (q (w 0x2fb6151815b0589 0x28325cdc5fb1735 0x14f45344a0d8a7a 0x102c41b4bef8c32) (w 0x1fdc4208b9d0cea 0x14f44904b9d88b2 0x17f45ce884317e3 0x19b222cc4590fee)) (q (w 0x273a4bfc2c512fe 0x16c45204b9d852a 0x25fa520c24f1366 0x1f6a5f9c8310f56) (w 0x18c414c82c502e6 0xf6c5b089590ef6 0x13fc5f9846b106a 0x1274304853b0fee))) (q (q (w 0x20e41b68a671076 0x19c44218a410a5a 0x1eac418867f106e 0x116441f867d107a) (w 0x18c45de877a97eb 0x20dc235883507b6 0xac440982950cfe 0x116441f86711086)) (q (w 0x36447c8280977b 0x103431887db0ef2 0x240424b83d307ae 0x242c14a81b7177a) (w 0xac4159898d1026 0x182424e8bf50546 0x14b43fb883b1072 0x290429d836d14ce))))))) (q (q (q (q (q (q (w 0x20dc41887ab09fe 0x210c33e883d0cfe 0x2ef622c883f0ce2 0x1984409829711ad) (w 0x2fcc22c883f0562 0x1c5c2e788f90e46 0x1f6c05d8a571412 0xf5c2068379145a)) (q (w 0x125c21783d30696 0x170c2ca890b15f2 0x20c43d5836d0b82 0x19f441e867f106e) (w 0x116441f86711086 0x242c16248d7977a 0xdb42e085950cca 0x20dc41887ab11ae))) (q (q (w 0x210c33e883d0cfe 0x2ef422c883f0ce2 0x2be605d896291af 0x28fc1e987db0532) (w 0x92c3fb8459107e 0x20c43d589b302da 0x125428583d3885e 0x19b42c885b31076)) (q (w 0x26343fb816d08de 0x235c127824b1366 0x20dc41887ab177a 0x210c33e883d0cfe) (w 0x235e22c883f0ce2 0xdb424b8a65091d 0x204a51fc46b07da 0x19a44da82a3173a)))) (q (q (q (w 0xb124dac459107e 0x1d0447c89b50cc6 0x1fdc0cb8b61142e 0x20e427f853b093a) (w 0x290c4d985711426 0x236c24b858d08de 0x11242238a65145a 0x20c43388843085e)) (q (w 0x235c41983ff0f56 0x20f433f883706da 0x26d622c883f0cfa 0x26c45cec7430c61) (w 0x20e40cb8299177b 0x13fc29d852d0fee 0xf8c4d985950b82 0x12643ed846f1216))) (q (q (w 0xdb44da898f091e 0x28fc41a860907fe 0x19c442188d71066 0x19fc41b867d107a) (w 0x1eac4188459107e 0x26d60e0863291af 0x28b44d9836914cd 0x1eac336866908de)) (q (w 0x28b631085911062 0x26344d9837314cd 0x235c41d8a2d056a 0x19fc41b88310f56) (w 0x19c4421867d107a 0x236a46bc459107e 0x28b64188449088e 0x273c0db85d309c1))))) (q (q (q (q (w 0x1fdc2978bde947f 0x116441f829517bf 0x1d2c51f8bde97e7 0x2fcc318877911f2) (w 0x199441d849707ae 0x16fc27f857d0b22 0x242c1b988450c1a 0xacc4c688131366)) (q (w 0x1eac15182b1056a 0x156422c883f1062 0x242c2438a76908b 0x29de162897f92fe) (w 0x235c2ac88450496 0x1eac418867f106e 0x19c4421867d107a 0x29da5efc459107e))) (q (q (w 0x21142ac87ab1062 0x142c1e9883297e7 0x164424a883b145a 0x11bc336836d0b1a) (w 0x2fcc4d98a4102da 0x20c43d58bdf0fee 0x19c442188d7108a 0x19fc41b867d107a)) (q (w 0x19a21e9c459107e 0x1644310866702ae 0x21162ff899e8f57 0x2dba46bc46b0ccd) (w 0x145c517499f85f2 0x299c3d5870a945b 0x27445af8a988e17 0xdb42e04a2f8952)))) (q (q (q (w 0x162c25784f496df 0x2fce12581f697bf 0x2fd62c584af1531 0x2fde08e81490231) (w 0x19a25fcc0e70235 0x12ea5fdc59d0566 0x1be416f4bfd8e86 0x16344b346878d0e)) (q (w 0x270631489c08df3 0x78c369c6d30c61 0x2fee3108bfa97ff 0x3ac31583f3123d) (w 0x21c073828e9803 0xa3e1248243146a 0x18c2598c49f1661 0x2ff62e485d317fa))) (q (q (w 0x10b24a0c3ff1281 0x23a2054c38f0152 0x1d3c16880430c46 0x28043f548e98666) (w 0x29141ea4c03939e 0xd741af83610c46 0x19443118b1e948b 0x8b4117818a963f)) (q (w 0xa1e4b08286980b 0x7e24b0c26713e9 0x149a4fac1f7012a 0x19cc4574c078bfa) (w 0xb42604c8b51166 0xac1784c0b84ca 0x45c013811a981b 0x9940e5828c981f)))))) (q (q (q (q (q (w 0x119c328866a9823 0x305603081fc9827 0x18c0fe4c178a7a 0xa2a60dc53d1833) (w 0xf643f24c1d81da 0x227260fc7e30fce 0x2232610c3e707ba 0x307c610888f07c2)) (q (w 0x30860bb82c4983f 0x754117c085045e 0x308e13980cf001e 0x8c4612c5490b45) (w 0x19aa613c5c30b82 0x21c4c682c5029a 0xd841af86669853 0x28d460e80869857))) (q (q (w 0x2f262fd8bc8983b 0x2a7a60ec2671839 0x140425d4a9f8c1e 0x16543344c2d893a) (w 0x15ac5044c2f8566 0xde405d84431863 0xeac06282ce9867 0xd1c1784c35875e)) (q (w 0x7f402d8c22986f 0x149c5ae8bf3182e 0x18f420584050bfa 0x92c29e8a690bd2) (w 0x7541b8822e982f 0x8cc610422f984e 0x170c2a485a3010a 0x7ec512830f0b82)))) (q (q (q (w 0x92c60b819d045e 0x149c5ae88cd045f 0x186431e840b0bfa 0x22ba60bc53d14d2) (w 0x14f431e840b0cea 0x149c5ae822e9843 0x186431e840b0bfa 0x3084117c53d14d2)) (q (w 0x8bc4654527982e 0x68c397422f8a4e 0x1a044694527833a 0x19ec6044b5d916a) (w 0x29a4205861916ba 0x8bc2d2853d0c7a 0x2d761a385c2845f 0x1332610c1a703f9))) (q (q (w 0xbac18b4c238ab2 0x191c5044c2780b6 0x277613289dc9873 0x7ea61dc5510bed) (w 0xa2261ec1f70052 0xa3261fc1c1056e 0xb4a620c043008a 0x9ca621c19d0346)) (q (w 0x31161c48c430bea 0x11625e6c5f91799 0x55c23b4c478c8e 0x2d6a624c6690cce) (w 0x194c3c8871b0e8a 0x312e1c885f696b7 0x15fe2bf82050a8d 0xf52626c6650589))))) (q (q (q (q (w 0x1aca627c38d01e2 0x3c5014c51840a 0x89c25481d49407 0x2f1c01981fd09a6) (w 0x15da629c007004e 0x1540fe4c558a92 0x17ec31d4c578492 0xcc05382d48c77)) (q (w 0x21a62cc3ab075e 0x248a62dca351502 0x14d426649239882 0x2a461248a9098bb) (w 0x1d6262fc2491829 0x17642674c6184ce 0x443974c638bca 0x9ca632c88b0026))) (q (q (w 0x17a431e80c50992 0x1cbc20085e70bb2 0x6ac13944c98c32 0x1cbc2ec85e9018a) (w 0x14f431e4c678c32 0x13262648c670802 0x319e22384490025 0x25c62ec85e512e1)) (q (w 0xa4c5078b6d1199 0x186430d88c7159a 0x15ec58388fc98d3 0x234c0c088cd0ac6) (w 0x9cc1718c67141e 0x1fcc06583b1075e 0x17642f485e518d2 0x222c56685e30bce)))) (q (q (q (w 0x22fc200861b118e 0x28344084b078c32 0x25c2583c619160e 0x13262648b070a62) (w 0x95447782a504f9 0x1b0409c80671086 0x41435b86b911f2 0x10fc44487d310ca)) (q (w 0x8bc40846b782c6 0x3641f086b70526 0x32c39787f302f2 0x194a35bc0b1018a) (w 0x127425f86bf8d7e 0xb5c5ca46c1988e 0x231c2f385d90d82 0x22fa360c6190c36))) (q (q (w 0x10fc2f386c1172e 0x22d435b8273031a 0x2b3430e88a90992 0x17642f486050c32) (w 0x1ade202863c8993 0x15a445f88cd0a56 0x234c30c84c90ad6 0xf845cc44c98c32)) (q (w 0x25c03246c181b2 0xd40188b9492e3 0xc626485e70bb2 0x17642f480cd04e5) (w 0x9ca018c0310992 0x2c1e06384c98346 0x1cfc3a04b9592aa 0x234c12a864716c2))))))))) (q (q (q (q (q (q (q (q (w 0x181424e85051086 0xde430d88c7159a 0x187445480311136 0x14c431e4b978c32) (w 0x2e5e30c8b97117e 0x2e660fe822703a9 0x1fca634c6d703c5 0x2042635c6190822)) (q (w 0x31ac31e4b97972e 0x31b429e8b9698db 0x20425cbc61918d6 0x107c23c4c6b8a7a) (w 0xc405d889a98db 0x1b2a637c619172e 0x1b02365ca010dd2 0x234a638c7210d3e))) (q (q (w 0xf741bc8c711422 0x75c07e8b59116a 0x233429b87d50eda 0x2e5c30e88a90526) (w 0x1864018889b159a 0x15a42218c38959b 0x2b345acc8d31086 0x2e5c1ee837918de)) (q (w 0xc444d861d1152 0x2d6460b4acd8c32 0x2e5c1ee80fd06f2 0xc444d861d1152) (w 0x31bc30c8acd1022 0xc9417a8b1c8063 0xdec1be86930e12 0x222c0048c64959b)))) (q (q (q (w 0x20fe22c883e963b 0x1db217dc04705f5 0x11c3b7476d808e 0x219e44188668edf) (w 0x213a46dc83111b5 0x193c40a484f895e 0x18d62fd8634902b 0x313a5acc52117e9)) (q (w 0x18ac4b04b978c56 0x1e263c4891292c3 0x2b7a57dc3db15f5 0x15cc56e4adf8c36) (w 0x2b6e2548ada95bb 0x27da5c5c5fd1715 0x18ac4f849f78952 0x235e31188d693e3))) (q (q (w 0x309a5fac625187d 0x16bc62a4c278a6a 0x1a9e12c86a69873 0x28ba553c25b154d) (w 0x18844db4a2f8a36 0x29fe15c8a7e936f 0x52a501c00d1405 0x17fc5c8414b9882)) (q (w 0x2dc61658b709723 0x1a1a27dc62109f5 0x2c60e4687858e 0x30d63018c34983b) (w 0x2bb261fc5f118b1 0x185c5b4464d8c9a 0x28fe30a8a3e95db 0x115a476c03d11d9))))) (q (q (q (q (w 0x264c60b445786ae 0x305e6158c2896d3 0x217a58dc6111635 0xa4c58c485f8526) (w 0x2e1e2e88b869633 0x1a2234ecaeb0d39 0xa4c0dc42c7858e 0x15d4196857a8373)) (q (w 0x11402384f68aeb 0x193c32888da8af7 0x1a9e05a86a68d13 0x30fa46dc62514fd) (w 0xa5c5764a7f8bba 0x2dae1b08b6a95db 0x2e1a5e7c625179d 0x14240dc42cb8596))) (q (q (w 0x2e1e02e81148373 0x1d225a3c5f1168d 0x2e745654c298dd2 0x15c45824c3f893a) (w 0x2fec0e74c4f8ae6 0x13cc2f584b112ce 0x24b262ac62109ee 0x37a62cc5fb0802)) (q (w 0x296a06fc6a90d6a 0x15c426746b5871a 0x31962f5866a94b7 0x1d8a637c2990fe9) (w 0x134084407980f2 0x1d5a0b2c16518e3 0x1634336475784c2 0x31d621d839c98e7)))) (q (q (q (w 0x31de2b8858d0b7d 0x31e62e083430b79 0x2caa05ac0b51541 0xcb44924aa1817a) (w 0x214e1548852924b 0x3022595c5630981 0x14044044c7b8cea 0x230263ec8071016)) (q (w 0x22e263fc5050a1e 0x31f463f88b70a12 0x174c2e2827a98fb 0xde406c83c098ff) (w 0x1a046044c8187ba 0x9e2604cc7b119a 0x2caa13cc2810b92 0xa06287819905ba))) (q (q (w 0x23222e4c69b0da9 0x30aa36ac80b12be 0x34c13f4b2b8c42 0x92c26b425984b2) (w 0x189461544d78a5e 0x14bc0d28bf29857 0xc9c26b857898f7 0x21ea26bc87f0662)) (q (w 0x181c304888b145a 0x135c3ff4c8386ba 0x3216158866c89af 0xd7c1b086711116) (w 0xc9c25b8578990f 0x17e45694c898662 0x19d450788729917 0x17e429589211116)))))) (q (q (q (q (q (w 0xcbc6448877189e 0x5cc2c1432f90fe 0x1de44b685829913 0x292c33f88f910e6) (w 0xac440c829504aa 0x19b4418850b0582 0x222c516887b0b82 0xd6c1af83610ce2)) (q (w 0x221c64181d706ba 0xcbc44184d710fe 0xcc4193857892db 0x32124b6c96d0663) (w 0x20c2641c35f06c2 0x292e40c8a4b04aa 0x13f20a9c62302a5 0x30ac52285eb050a))) (q (q (w 0x21ec40c886f0cda 0x1824306860b1116 0xd7c1b086050c0e 0xf5c2474a4586ba) (w 0x1de43298631085e 0x1b8447c86470f1a 0x222c4398a4b1062 0xd7c338867f190e)) (q (w 0x2062418ca4506b6 0x20c4525c295190e 0x13fc1988517110e 0x75c197888312da) (w 0xcbe43f855909ae 0x222a198ca4b110d 0x321c44344d78ce2 0x25b652286309063)))) (q (q (q (w 0x214a522c67f1105 0x2914443485384aa 0x25b63bc896c948b 0x27cc43d8b2b09ad) (w 0x14b443b856b032e 0x2b4226bc2371032 0xd741b081ad036e 0x25b21aec5e30bd6)) (q (w 0x160c13d83d711f2 0x1a2415182c104aa 0xd74338888b0cda 0xd7c193836109ae) (w 0x221c40c860d09fe 0x20c452288730b7e 0x21fc1ad83610662 0x1ffa160c883065e))) (q (q (w 0xb0643f82c10a76 0x2ffa193c1b704f1 0x18ac4f44331831a 0x135e315828886bb) (w 0x16ea146c0e30519 0xd6c197887f0582 0x17b41ea42c186c2 0xcbc29b85ba8b07)) (q (w 0x21fc160836106b6 0xcbe2078c888583 0x2e0c439867b0581 0xc21b0cc831116) (w 0x21cc20886390cf6 0xcbe2fe82c1065e 0x21cc1608681110d 0xc433988869063))))) (q (q (q (q (w 0x21ce41882c11736 0x10bc24e81b914ad 0x123c43d887702b6 0x102c56f8b57092e) (w 0x1ebc1a9835b06be 0xf741b088190582 0x17f44188a0710de 0x1f84439886b0176)) (q (w 0xe2416941b9865e 0x9fa197c1a10352 0x19f4443435391da 0x6e60dc88830582) (w 0xd6e441867d0581 0x222a0dcc1b90ffd 0x17f4160867317e2 0x19cc01841b98372))) (q (q (w 0x221c0dc835a8583 0xd6e34987088373 0xeb21afc2971401 0x274445d436185ce) (w 0x308a3d7c8c3114a 0x24c03247e185ae 0x206628784ba8fff 0x1e6a418c5370c79)) (q (w 0x10a42fb486b87de 0x21ce174831290df 0x2454527841f10cd 0x21de5ac852105f2) (w 0x21ee1d58033075d 0x242a043c1b9010d 0x6e44d9487f8372 0x52e0dc814a9107)))) (q (q (q (w 0x2992443c1b9130d 0x6e44c6488b8372 0x25b60dc8a389217 0x28d204cc1b90131) (w 0x6e400949878372 0x460dc80108027 0x1ce2004c1b90011 0x6e44e047398372)) (q (w 0x26ce0dc8a40931b 0x1c2a4e0c1b9179d 0x6e44bf470b8372 0x27a60dc8a7692ff) (w 0x3072503c1b918b5 0x6e41474a358372 0x28e60dc8c66851f 0x21aa0dcc1b912b5))) (q (q (w 0x2b041e5486b870a 0x2906309881c92b7 0x291641186171141 0x290652286151481) (w 0x73a522c59109e9 0x16540434a4b82fe 0x29de1328c6094cb 0x2ba250fc521143d)) (q (w 0x14842dd4ac1835a 0x72c4914ad18b22 0x93c1b88a129247 0x2ba656e886695bf) (w 0xbe42c8852118a9 0x2e0e25685f69657 0x1cf25e7c59712cd 0x2fc600880130012))))))) (q (q (q (q (q (q (w 0xb3a4b3c59112cd 0xce460ec0110026 0xbb617782ed1847 0x4400480130ed1) (w 0x44009874e85df 0xfd424b4c2b8012 0x281611b8a0498b7 0x2f3a630c0110029)) (q (w 0x99c6054bcf8c9e 0x319e1c685f69817 0x302a3dac64f0f69 0x17cc0e284f9187a) (w 0x229430988c2987b 0x182430588a08c27 0x10f423e46138c26 0x321648988d09907))) (q (q (w 0x13f24f1c9e311a1 0x13d2643c597095e 0x1d623b7c4fd0ede 0x21a644ca771516) (w 0x39c0434c8d80be 0x25b4144828b039a 0x14c08e4c8f9882 0x324622a866c80a7)) (q (w 0x221e620896d110d 0x16f2649c1cb09f1 0x1cda64ac5bb013a 0x325e00480110026) (w 0x134a64cc0110eb5 0x11c43334c9b85ca 0x15c44334c9d8ca2 0x5a40434c9f8ae6)))) (q (q (q (w 0x72c1444ca182de 0x7ea651ca770eb2 0x170a147c1c5051e 0x11d40434ca5849e) (w 0x1d863278760994f 0x299a4c0c0e71301 0x19440094ca986e2 0x4c64c4cab8c9e)) (q (w 0xcc2694c998012 0x329e653866a8067 0x1e1e06280cd0f0d 0xc5a491c00f1245) (w 0x324a656c029006a 0x68c3ac4c938962 0x31c3ac4caf833a 0x18a46084cb18182))) (q (q (w 0xfc51987b69823 0xd545594cb38076 0x32360208c8c9567 0x32d601d803f0785) (w 0x1da255fcabf16e5 0x9ca5b9c1a90342 0x68c3b84cb78162 0x68c3b44cb9833a)) (q (w 0x302c4f84cbb833a 0x17fc5c949f18bea 0x45c049814a997b 0x32fe31580eb0232) (w 0x3306173852d0625 0x330e24e850516c1 0x3ac65f8c111961 0xdc418d4c1184be))))) (q (q (q (q (w 0x331e2558556998b 0x33122ebc6ab0bad 0x14d418c46ab8a76 0x3241684cc985ce) (w 0x38c08c494b9296 0xf6444b4ccb8182 0xb3c1d84ccd87be 0x2c1c021819d1886)) (q (w 0x32c301811904e6 0x332e12f80631996 0x333e0d481a10e55 0x2d7a25ec2dd0979) (w 0x2d7e27c84f302fe 0x1cf21adc35b05ed 0x1d62668c1a10352 0x12f2669c1a10352))) (q (q (w 0xd418c44bd8332 0x6dc4294cd592aa 0x33660db8a9c99af 0x30b24f7c52513dd) (w 0xbac2684c2d831a 0x25f6281897c99b7 0x1d1438d8ba70729 0x33762568972974f)) (q (w 0x1ac2622c6031889 0x30413946b18d26 0x1c0417b4cdf84c6 0x304063872e99c3) (w 0x271419783b099c7 0x29ac3f1432f85ce 0xb641ce4a6b87d6 0x87610e84e099cb)))) (q (q (q (w 0xbc403280970625 0x29341ca4ce792aa 0x68c0ce8014949b 0x28cc561810699d3) (w 0xe3407883ce9587 0x37e01d80de99d7 0x266a676c255107d 0x18a44fe499b8342)) (q (w 0xde41ed839693fb 0x12742828aca99df 0x333e0d28cce99e3 0x137a679ccaf1019) (w 0x5267ac2c9059a 0xe5267bc1a10352 0x1d9a220c44105b2 0x159c4d84cf9833a))) (q (q (w 0x323267dc18d19d2 0x2e5267ec11d01ce 0x2e2c03185e90eda 0x46a5c5c5fd0a7a) (w 0x2e645e24b9581d2 0x18ac4ee8c889733 0x1ce460a8086978b 0x7040fb4c158a76)) (q (w 0x322629d8739182a 0x274a67fc54b0969 0x34451949d38c56 0x31c06087669a03) (w 0x10c07980869a07 0x341e31488c29a0b 0x1d5a684c5d10735 0x18a4649475784be)))))) (q (q (q (q (q (w 0x321e3108c869927 0x32723b0c6210ec1 0x18044cd4c9d8c46 0x29ae23d8a6a9337) (w 0x29fa675c62b19d5 0x5bc5c34a7f8086 0xe862ff83a0970f 0x1aaa4cfc3ef133d)) (q (w 0xfc55946ab80c2 0x2a561fe8a949567 0x323a61ec5e91879 0x9944914c8f8c52) (w 0x33662828cd89247 0x15fa629c1a718a5 0x180c3c3457f8c96 0x328e3148ca29a17))) (q (q (w 0xcba598c2cd1661 0x10445c5432f8bfe 0x30fe2828c3e9717 0x1b2a43bc62710ed) (w 0x171c56646cb8c2e 0x2a562948a94959b 0x221a491c6291245 0x185466c48878c4a)) (q (w 0x15762ae857e99b3 0x21da2bfc609187d 0x18a4147487787de 0x2b361bc8acc851f) (w 0x37a61fcc8d0629 0x1fc206fc13d0146 0x33e209ec8a701d6 0x6a41394cf98346)))) (q (q (q (w 0x187c6834d0d818e 0x14e06480529a0f 0x324c687c035059d 0x12a428b89f7099a) (w 0x34460e3828693ef 0x344e29d87391311 0x5252dc4ab14b5 0x30d268ac0cd018a)) (q (w 0x2f945004d1790f6 0x2f9606c88f90e46 0x346606680c50ed1 0xc9268dc5730999) (w 0x1d62192c56f0ac2 0x134268ec0cd018a 0x9c5b34d1f8ae6 0xc4c04b80650052))) (q (q (w 0x308a690c2e70632 0x21ee43d83ab05c6 0x308e20285311a41 0x266c6698cdb0eb1) (w 0x17ac256878699b7 0x6942698b670bca 0x1e1e17385ff0a6a 0xd7243bc8771185)) (q (w 0xc3ad4d2384be 0x14ec2e04d258016 0x347e1728d1e9a4f 0x26aa694c061013d) (w 0xc92695c25b0406 0x11543b94d2d8d2a 0x21243db89269a5f 0x2676078899c9a63))))) (q (q (q (q (w 0x2992694c7391a51 0x2996335866908de 0x330c0cb8c690e91 0x32ac6304c698a0a) (w 0x318632786510012 0x11da698c86d1a61 0x2a9a0a8c1510856 0x78a215c18f0362)) (q (w 0xe5a699c50f032e 0x63c3574d3586f6 0x34e625a85f69a6f 0x34ee05d843d12c5) (w 0x34f61f483e71161 0x11843988be115e1 0x106c09f854502f6 0x5ee2568b02827f))) (q (q (w 0x106e2b9852d0b75 0xa7414f8cb3027d 0xb3437788e70e2a 0x1b2c37086e706ae) (w 0x36412a827d1376 0x191c1ee8379076e 0x11ac62d413f8c2e 0x11cc33542cd86da)) (q (w 0x1b2e03083168a8b 0x88a4ddc61717c9 0x10e4672422383fe 0x18944b68a648873) (w 0x2bc627f831694cb 0x298433685951a09 0x18c24b6c46b12da 0xdc44ef4b0389fe)))) (q (q (q (w 0x2f2e05d8bca93bf 0x316e35c8be591ce 0x233a48dc91b0c61 0x180445b4cb38bfa) (w 0x17f430088ba99cb 0x34fe21384789a0b 0xf3a6a0c42908f1 0xd7a6a1c38b08e2)) (q (w 0xd7a6a2c63111fe 0x19944804d4784aa 0x352e1a585769a93 0x51622d81210289) (w 0x2a2a22dc2ed1a35 0x1e42c34a8b84ce 0x14b4662407986b2 0x5fc0c18288998b))) (q (q (w 0x29942f78bf48307 0x92c54d817510fe 0x69429781fc9a37 0x10a419b8d389a9b) (w 0x15ac2bf4d3988ee 0x1cdc3b3872b0eb2 0x193c5d44d4f8e7a 0x35460a480f69753)) (q (w 0x27140d081a905a1 0x61665581849aa7 0x1cf46aac5030e6d 0x6a40d082d29aaf) (w 0x2e660158b989ab3 0x2e1a4cec25f1339 0xb6002802d01f6 0xd6a5c3c23f1a65)))))))) (q (q (q (q (q (q (q (w 0xde457d83bd01b6 0xcdc2bc4d3387b6 0x8e41084d5b8656 0x1b6c55188ef03fe) (w 0x191c32987970d86 0x58c21f8d5d8ad6 0x29163108a449abf 0xfac3184d618a46)) (q (w 0x8b611682089ac7 0x60640a87610302 0x3c25882f91895 0x1b0605d86c0902b) (w 0x1fea4ccc25f1331 0xeb41c2838905d2 0x1702625c3d7075e 0x186c4f74d6586e2))) (q (q (w 0x2e365c6865293df 0x2e9262dcc5b0d81 0x2c5435c4d6786ce 0x27ea58ac3790d82) (w 0x1e3432986c50ade 0x9542b2835293f7 0x1345f1870086a7 0x6cc0a18ab305ee)) (q (w 0x9fc50081af036e 0x1dcc3c2869f11f2 0xde43bc87230782 0x14b466e41b381b2) (w 0x2f8e323873e9567 0xeaa120c24103d1 0x2400882cf05a6 0x21ea66ec3390026)))) (q (q (q (w 0x15fa43dc5f10966 0x193c5b14d698532 0xba41718c1c96c7 0x35ae30c8990983b) (w 0x2dfe08680a716fd 0x19a250ec5d91439 0x18c261dc64f1876 0x2de45094d6d87c6)) (q (w 0x19404a87ff1282 0xdb4189831b05d2 0x242c6a48a7096f3 0xefc2e88b6094e3) (w 0x35be18683b09a93 0x35c646686751195 0x18fa35fc56b0d7d 0x220c1624d738a6e))) (q (q (w 0x26be30d89ae9aeb 0x26ac090812310c5 0x330a431c649053e 0x38c14546bf8d7e) (w 0xac46914d778562 0xe3407283d09af3 0x148c61e89fc9af7 0xbc1a482f0987b)) (q (w 0x63c0ca88e48693 0x25bc4a581189afb 0xfcc31580eb1802 0x12a44f0494b80c6) (w 0x18c29481f892df 0x2ea63108ba893c3 0x27564ac878d13a9 0xefc1de80d506b5))))) (q (q (q (q (w 0x19443278bf086b7 0x300634088c0877b 0x35fe46285fd15c6 0x2b8c50485691181) (w 0x20ec46286470886 0x1fac45080bb06f2 0x17f41eb840f07ee 0x187c31c8d7f115a)) (q (w 0x31644494ae38bfa 0x2b8e6bf88ad15c6 0x3c0718abf0515 0x111c1764abf84be) (w 0x1ed462cc3af0762 0x29560608a548f6b 0x261c0b780eb1771 0xff43e2825f06ba))) (q (q (w 0xbf4181809e9aff 0x247c4c382bd057e 0x231a48fc62b0516 0x343c0c28d818ce2) (w 0x2314037891f01e2 0xec41d78035068a 0x230c12f87c504e6 0xe14301862b15c6)) (q (w 0x2b8c33888c2923f 0x6242fb4d83918a 0x231c15883bd0c66 0x180c315825f1b06) (w 0x334062873d070a 0x357a6c1c2e3123e 0x22b445b8d5f832e 0xef41a584490efe)))) (q (q (q (w 0x27740c488090bee 0x21543e182b10c66 0x1fac315825f10f2 0x2c41c286031afe) (w 0x334062873d02f2 0x23146c18bab1b02 0x2b8c461826d1076 0x360248fc91f0c06)) (q (w 0xfbc48f4d838562 0x2aee6bf8abb123f 0x231c4568d1b1181 0x1f14338867f0cfa) (w 0x23026c2cae31186 0x19fc33e88ad12da 0x74403f896d8f8a 0x19c446382b10c66))) (q (q (w 0x18ac55d88c51b0a 0x231a55dcae31186 0x74403f867112da 0x2a2c0c1873d0346) (w 0x2b8c461862b0c66 0x2aec462825f04e6 0x2b8c46188c51b06 0x2b8c6c188c292db)) (q (w 0x36144624abb918a 0x19c433488c69b07 0x23142ed81d10462 0x18ac55d863312da) (w 0x361657188c31b06 0x2a6c0ad81971ab9 0x19f446388c11106 0x1f0c05d84430ce2)))))) (q (q (q (q (q (w 0x224c43c88550f8a 0x230c12f8a81123e 0x20ec0bc87eb15c6 0x360c6bf88091b0a) (w 0x25b44628abb19ca 0x35442b988f4923f 0x2a6c4f48bf102e6 0xa2c0e8822716c6)) (q (w 0x346c60981830c66 0x22b446086250562 0x19c433f867d118e 0x2b8c461825f0f8a) (w 0x176c5c4496d923e 0x3c05381d104e6 0x3dc0b98a9a9577 0x33a5c4c085044e))) (q (q (w 0x9cc24b8495074e 0x299433685db0b66 0x220c127846f01ce 0x74443f8007058a) (w 0x18cc1458abb1712 0x230431282b11a36 0x19fc33e88c7115a 0x230c12f87c50ce2)) (q (w 0xe9e4b6891f15c6 0x18c4ae8ca10229 0x15e248fc0e30182 0x110c677496d8f1e) (w 0xe9e1d388c494cb 0x12840d782030d5d 0x23b605988ec9577 0x1b02571c6230cd1)))) (q (q (q (w 0x11ec4508acf0e32 0x18741fd8638959f 0x304e3708a009713 0x3f4149822f1011) (w 0x22b456788929a37 0x18f430e8a0d080a 0x357668d853911e2 0x2ab668d8aad159d)) (q (w 0x357c0b28b7511d9 0x2aec34f827f0aca 0x194c3c5879711f2 0x191c12a856b032e) (w 0xc20b2c43f02c6 0x59445b89cb0cea 0x228452080d907c2 0x1f0c556889307e2))) (q (q (w 0x202468d887910aa 0x22b20b2c8231aba 0xe9c2fe8165141e 0x34fa0b2c83b118a) (w 0x21fc0b685e7185e 0x250442383af091e 0x2de21f8c36d07fe 0x125c15184ff147a)) (q (w 0x1df4445835f0c62 0x1e2c3c888c711f2 0xfc421786530ce2 0x1f1405883ff06da) (w 0xa5c30680fd04aa 0xf8c5ea889305f6 0xd7e32388a10ad6 0x18c402484ff0635))))) (q (q (q (q (w 0x1e4434f877d020e 0x1e0c58143f18f2e 0x4142ca86bd16de 0x231c0ad82c310fe) (w 0x194c21786711282 0x1f141ff836d07e2 0x2f54449860306be 0xbec45080d907c6)) (q (w 0xa5c306883b0c8e 0x59446183a71046 0x2a221afc8c50ad6 0x231c166c2cd1116) (w 0x23143e2835f0ce2 0x19b21afc1651186 0x16342ab8a43045a 0x31642f285e30ae2))) (q (q (w 0x6a41c48c350f6a 0x2e441348cd10342 0xaf463b422d8f8a 0x11fc2448bf118e6) (w 0x2fc2134c449088e 0x24042b9857108ce 0x1f1415f890b14e2 0x12142378d7487e3)) (q (w 0xb142d984948aaf 0x155c336859510fe 0x9a6134855787e2 0x2c405d8893045a) (w 0xd7c67288b70f8a 0x9a63e282688f6b 0x19b416185ad12fd 0x2fc23e1c493091e)))) (q (q (q (w 0x220c4f485730ae2 0xfc43e1846708de 0x15c426a43f18f8a 0x12b41f883a91472) (w 0x9b406680c50e7a 0x2daa116c269045a 0xef445088d706da 0x1f142ac857317aa)) (q (w 0x242c3b582c484d3 0x313239ec49706e6 0x1cf42378a431106 0x1f141f8888b04d2) (w 0xfc62f28c6484d3 0x258c13f81df020d 0x228447c869f01a2 0x1c5c3908425151e))) (q (q (w 0xd141ce8bf107ea 0x20241f884cd05ae 0x220c12585af1366 0x183412a87c5058a) (w 0x110c1d38823052e 0x9a4245847f11c2 0x224c0b288c307d2 0x22dc3da8ce5045a)) (q (w 0x231441d864706be 0x4fc16688a08917 0xa5c3e2848b0546 0x230c32a83a71046) (w 0x3394116889302ca 0x20ec456835f116e 0xef446b448b918a 0xaf409f8a731142))))))) (q (q (q (q (q (q (w 0x11fc245866d0546 0x19541d38823052e 0x59446183e904d2 0x22dc672822d1126) (w 0x20ec32388ad06be 0xfa41348557118a 0x191c3e2822d1126 0x594461883b118a)) (q (w 0x22b41af8ce5116e 0x59446188c51b02 0x23140b288c30cfe 0x8b633f88c482cb) (w 0x8b4134cd731185 0x1faa116c1650fd6 0x1142134c16504d2 0x19c4462435f883e))) (q (q (w 0x2a1408e426984d2 0x199464687ad14e6 0x220c16282b31216 0x10344c7873d08de) (w 0x1f1413488c702e6 0x8b445681650fd6 0x59433988c082cb 0x19f4460422d918a)) (q (w 0x2e22134c8c502ca 0x9a446183a78bfa 0x10145c242699142 0x23140b28c00877b) (w 0xf5c5ea88928917 0x22b40188b851736 0x19f446186550916 0x594460856904d2)))) (q (q (q (w 0x9a6462883b0c8e 0x1fac1348673118d 0x9a646281651182 0x230446286811159) (w 0x2c4532448b82ca 0x279433e88c28aaf 0x9a411688c70916 0x59646281651182)) (q (w 0x8b606b815d0209 0x3302134c16118e1 0x1a9a245c36d07fe 0x2cc1a946a78246) (w 0x2bd45518aa91416 0x256436d8511032e 0x1de447c89d90ef6 0x1e1434f8b750c1a))) (q (q (w 0x1dae2888d628e7b 0x1ed603f808502ed 0x24fa3e1c23f13b5 0x14b442247eb84c6) (w 0x208e4ea877a9013 0xfce1c283f3075d 0x277a02bc0571841 0x1fc29d85c1184a)) (q (w 0x242c653483b86e2 0xff451b48558c46 0x21e44ae8ca090f3 0x242243fc06301d6) (w 0x1240fa488b8886 0x228611985a29127 0x3102456c1b715d9 0x1d5e3d480030eae))))) (q (q (q (q (w 0xf7c08d81730f79 0x22de020804307ae 0x18943ea86710fa1 0x1ea43ab861f0f9a) (w 0x1ea645b87fa8eaf 0x13f21f9c0cb07e5 0x188c1ea48b78b22 0x2ffc04581e69183)) (q (w 0xde446087b88117 0x2306023804306ee 0x11c020836d062d 0xfe40b9811a9187) (w 0x34d2462c0410086 0x92c0fa44338866 0x23b60228041118f 0x15ea480c5710b75))) (q (q (w 0x2bc22bdcd570b22 0x15ea484c0470082 0x34001800b09fe 0x1dec3d486308af7) (w 0x34001800b12b2 0x1ea63dc87570c1a 0x634463c8c70f4d 0x11402089b119e2)) (q (w 0x24fe3e8867d0f92 0x5cc476826d0229 0xa5c14a87a30f4e 0x15ec49f87a911db) (w 0x15c40b288d70f82 0x1040218c870b1a 0x1cbc3ab8047008a 0x1f2433f87bd0ce2)))) (q (q (q (w 0x343e885590cfa 0x23b24a0c0030016 0x1ef43ab80410086 0x1f4433e87c90cfe) (w 0x5943d489b091db 0x7ec2d5852311ae 0x333c12587c10af6 0x1cbc02280410f4e)) (q (w 0x1ef4001800b0ce2 0x1f4433e87c90cfe 0x634476800d0ab2 0x132c26388c291af) (w 0xc46b81d70356 0x1f2433f87bd001a 0x258a265c7d10cfa 0x9cc3b880b10886))) (q (q (w 0x4a421685f5070e 0x119c6ad88e90c02 0x2c338872f0102 0x19fc3de800d0006) (w 0x235e26588ed0fa2 0xf5c3d489bf02a5 0x15cc3e08d4f1986 0x142c46b833906d2)) (q (w 0x1d5c13a804709b2 0x2c338872f0c5e 0x19fc3de800d0006 0x25043e8867d0f92) (w 0x13ea3d4c1d711da 0x1d5c13a80470a42 0xc00586710e5e 0x1f4433e87c9001a)))))) (q (q (q (q (q (w 0x59246bc1d709f7 0x132c46388d70f52 0x19f43e480450082 0x54c3fd44cb8fa2) (w 0x1d5c13a804707ae 0xc00586710e5e 0x1f4433f87bd001a 0x1ef41eb89bf02a7)) (q (w 0x22da3d4c7d10cfe 0x19c43978047008a 0x1f2400680030016 0x178c2f587d10cfa) (w 0x1dec47686308bc7 0x178c0b2893f12b2 0x15cc3e0857b0f52 0x1944327833906d2))) (q (q (w 0x1d5c30685590996 0xc00586710e5e 0x1f2433f87bd001a 0x24fa265c7d10cfa) (w 0x15ec2b586310e86 0x1cbc3ab860d0f82 0x34001800b0ce2 0x15ee3e8867d0f92)) (q (w 0x142c3d3824b12a1 0x1f2433f87bd09fe 0x31ea2f1c7d10cfa 0x1f4433e87c9008a) (w 0x24f41518b288e87 0x1cbc3ab804314c2 0x34001800b0ce2 0x5943e8867f0f7a)))) (q (q (q (w 0x34945e587708f53 0x1ea43dc898f0916 0x23e447387430f4e 0x15ec31887790ef6) (w 0x1ef43ab860d008e 0x1f4433e87c90cfe 0x178c001800b001a 0x54a245c4cb02ca)) (q (w 0x1f2433f87bd131e 0x13ea265c7d10cfa 0x122c2c884f70a46 0x19c43978047008a) (w 0x1f2400680030016 0x23b426587d10cfa 0x164429084f68917 0x19c43978047008a))) (q (q (w 0x1f2400680030016 0x106a265c7d10cfa 0x31a43e0848b0682 0x132c0b28757036e) (w 0x92c3d3823711da 0x13ee3e8867d0f92 0x1cbc20f82bd0cd9 0x34001800b0ce2)) (q (w 0x331a2bdc7d10916 0x15ec19c864f0ae2 0x6dc63487c109f6 0x1e9c3ab820911da) (w 0x8dc26581650496 0xc00586710e5e 0x1f4433e87c90106 0xd144614209801a))))) (q (q (q (q (w 0x16c4245867f0f7a 0x1f4433e87c90412 0x2fc4fd877a89f7 0xf6c4b18631016e) (w 0x107c3b888e91182 0x13ec19c8415088e 0x95432382090b1a 0x92c3d3850b127a)) (q (w 0x1d5c30687b1006e 0x3400186710e5e 0x19f43e4867f0f7a 0x122c21788ed0fa2) (w 0xde26581650016 0x2ec3d181730229 0x1ef402080430162 0x178a104c7d10cfe))) (q (q (w 0x8244b18a090ab2 0x23041ed893d0c8e 0x111c20f877111d2 0x3400186710e5e) (w 0x23b43e8867f0f7a 0x594005848b085e 0x193c4a044cb8996 0x2c3e886710e5e)) (q (w 0x16fa27dc00d0006 0x1cbc2c684fb06da 0x34001800b0ce2 0x19f43e4867f0f7a) (w 0x27e201bc0370fa2 0x231423581531182 0x242410489630f72 0x11241a083450ee2)))) (q (q (q (w 0x10bc26580370672 0x1cbc3de88ed0916 0x18343e886710cfe 0x1d5c00680030016) (w 0xdc50787cc806f 0x10429b831a82a7 0x82601b87cd008e 0x14e402280411271)) (q (w 0x1f3219cc0370f9a 0x1ee2245c037120a 0x1dc41fd8293162a 0x26441b382091a4a) (w 0x34001800b1ae6 0x1d5c01b87cd0c32 0x54c3b4848b0f4e 0x54e00680030016))) (q (q (w 0x136419685371acd 0x54e01b87cd02a6 0x147c27c85dd135d 0x1140a987c50c36) (w 0x54e01b87cd008e 0xd94104c67b0ed1 0xc00582e5062e 0x1f543e48041001a)) (q (w 0x2e1a245c153008e 0x6dc54f87530dae 0x10444aa44cb8eae 0x132c14987a3126e) (w 0xc021848b0f82 0xdc3e687570082 0x13dc0b287d50f92 0xcb42d08047008a)))))))))) (q (q (q (q (q (w 0x1f02022c08302a6 0x1d5c14984cb0a62 0x122e3ea80370f9a 0x122c3d189690411) (w 0x3400180430016 0x1f5401b87cd0082 0x82429287c48413 0x1f2401b87cd008a)) (q (w 0x2e143e6404582a6 0xe9c3e64209806e 0x316c3e843a7806e 0x34001800b0ed2) (w 0x1d5c14983a70f72 0xe9c2058b84874f 0xe9e02280370f9a 0x1ec1d383bd1285))) (q (q (w 0x1f3402280830102 0x104410443a7806e 0x1f3402283a70f46 0x28343e64045806e) (w 0x1143d383a7806e 0x13ee30c8a688917 0x1f5228fc0370f9a 0x1f3429e851f0cf6)) (q (w 0x1e9c0a987c9006e 0x2c2458769008a 0xeb2022c00d0006 0x104418a41538196) (w 0xdc3e680470082 0x1e8c0228343068e 0x1e9c1498b148917 0xfec29e87710f72)))) (q (q (q (w 0x122c18a8317080a 0x34001800b0ed2 0x1f343ab80470082 0x1141a18347006e) (w 0x10420583148917 0xd1c01b87cd008e 0x11624580450686 0x592245c4d90c59)) (q (w 0x145c0b245198a32 0x14e626c85a28a2f 0x59217dc4d905f5 0x12bc0b244a98952) (w 0x12d626c84b4895f 0x5922bdc4d911e5 0x13b40b244eb89d6 0x16462c8816489db))) (q (q (w 0x5922d1c4d911a9 0x13e40b244f389e6 0x13d627a816489f3 0x59227bc4f702c9) (w 0x13640ea44fd89fa 0x167e26c859e83ab 0x74a0e8c4d903a1 0x14840b241d389b2)) (q (w 0x146e28d81648a43 0x592292c52502c9 0x14a40b245e38c52 0x147628e81648a53) (w 0x592291c52302c9 0x189c0b2461b8c36 0x188631081648c4f 0x592278c4f102c9))))) (q (q (q (q (w 0x7140b244e789ce 0x12c62588164838b 0x5922ccc59902c9 0x165c0b2458b8b16) (w 0x16762ce81648b2f 0x592274c4e902c9 0xbe40b245938b26 0x72e0e5816485f3)) (q (w 0x5920dfc1bf02c9 0x70c0b244ef89de 0x7360e681648387 0x5920e4c1c902c9) (w 0x27440b2462992f6 0x1d0e4e281648c5b 0x592388c71102c9 0x289c0b247a394ce))) (q (q (w 0x1ea642781648f4f 0x5923d8cb1b02c9 0x2cb40b247b995b2 0x1f0659781648f7b) (w 0x5923e2ca6d02c9 0x2b6c0b247d19646 0x1fee59e81648fab 0x592427cb5302c9)) (q (w 0x28b40b248b7931a 0x1eae3d581649183 0x59231ac63502c9 0x2d640b248c397be) (w 0x231e5178164918b 0x59246acbb702c9 0x26dc0b248d7956e 0x23b654c816491d3)))) (q (q (q (w 0x2e92385c70b02c9 0x301c0b248f389b2 0x242626c8c02920b 0x59249ccbfb02c9) (w 0x136463e493f98aa 0x1dbe3b781649283 0x592147c28f02c9 0x324c0b24951952a)) (q (w 0x259e4b3816492f7 0x5924bfcb2b02c9 0x328c0b2498d943e 0x26465688164931f) (w 0x5924c1c98302c9 0x1d840b249af979e 0x26ce26c89e28ec3 0x184a4dbcca902c9))) (q (q (w 0x323c0b2461389b2 0x248e4918164937f 0x5924e2cc1102c9 0x2d7c0b2499f933e) (w 0xcbe197816493a3 0x33fa4edc9fd02c9 0x291c0b249e389b2 0x27a64fb816493cb)) (q (w 0x5924fbc4d91731 0x35840b249f9948a 0x6060c0816493f7 0x5924fecd5302c9) (w 0x30f40b24815902a 0x27864f08164941b 0x50fcba902c9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(13,89464347826477860678582277),(17,732891937874158013240905506821),(18,130868728892618215167950853),(22,529893349174646373061598748805),(24,16712130686),(25,73753035317191151377883269),(27,1106041),(28,254443782487278882599412736104065745586019662980874256),(34,1679495),(39,1188963496839159812),(40,1188972292932182020),(41,7969952794534355280005),(43,8560320671284265689221),(44,1044952224827121797),(50,756688309946753156),(60,311994743918519630106273644550),(67,95668115996806),(69,49183890307789213739101065177066668049),(71,693273020434100502167801700360),(76,105015240040582),(82,130869245464505973024653331),(84,9224371956933029175443),(90,12544200349672429264915),(111,25994783057009696403808272),(112,66195256380948201331654803),(122,819742003801809042),(123,963857191877664914),(124,963870386419859607),(125,963870386419851410),(136,53198971810228306418278551),(158,824241753258901528),(159,20937876472523666272633333717880201241),(162,1062181873367994655061034917910),(165,9076622340864248823952),(167,12819062930),(168,123160269340827),(169,990910679573102745),(178,1884262),(189,9003074083387409195077),(190,130869835760325128897200163),(192,1148547663123488870),(193,1107989974220054691),(194,631423777976407215946939539619),(195,75566940623001156505100451),(217,4203851097823481878873585925299034852170080262),(220,97318121750662),(223,92919941062758),(225,96218610196582),(226,100616656707686),(228,96218475946086),(229,100616522457190),(230,100617059360870),(231,819750800968704162),(232,783718705347706983),(233,819750800968704103),(234,819750800901554279),(260,17114529927),(270,886400735498763035597200678959),(271,89464606297072073175277604),(273,124825649438162294101368870),(278,84628054252212832893607956),(279,16711491736),(288,732894659248524227467725119496),(299,14499438109751106387972),(300,93696104703966974746763283),(308,84628054252205135909535761),(316,11437260579666835849238),(320,107599010140682712871411717),(323,104465886920854),(326,9076622340864584392851),(327,70124449807171928621891686),(352,136905774571633),(355,37726371519691933227391263385283316031883854266372),(357,7261360160768445546259188925120516),(358,1148550411231879302),(359,887298196832829572),(360,109412279795844),(361,950348591616016516),(362,1022406185653944452),(367,1459212463857246212),(368,1459221259950268420),(374,1053968221517553861),(375,1053965472738410592),(376,1026937276964839556),(378,21878194247),(379,21878325319),(380,14430036070),(381,14362927207),(402,15053106174029839581250),(403,93695551328666912121233430),(404,923326993851793540),(407,8449581680386408235110),(408,3346897201759181679724271046565926),(409,986377388634980484),(410,1058434982672908420),(412,16174620807),(414,12544182333624451440660),(420,125358554259597),(425,28317910073432023154060602921871686607079924170756),(429,3813588059175486950821527250347799596257820676),(430,968378385771675801),(431,122610379292876),(432,1031445275444158612),(442,1080987069898653840),(449,14647120165776485146642),(456,981902380739747986),(460,89464680084048367610806280),(464,8560320693827207323812),(467,15100878983),(470,990910679573102740),(474,9002984002600916377748),(478,17114800341),(486,999917878962077846),(489,1024058),(504,140202968072382),(505,1098999269787607193),(523,12544213862120780636180),(525,1085498367449628877),(526,124826092304153396034289690),(533,1860043274912604195),(536,12544222869320035377172),(537,12544348970109601751060),(540,102762421346443917250895892),(544,12544240882069076066381),(550,15034196180),(553,9003096605238199337156),(555,2150175607069896720337866078683142),(556,2039866),(557,4949504701120663904890212757184717),(559,12913153249393756520478),(560,12913288357932669026334),(561,12913288357382577635358),(571,1008928926708973726),(572,1144036915530088606),(581,9372063017956088922215),(595,37726371519691933470824745679074433960165406457860),(596,15369789542),(599,15772442726),(600,15235047526),(602,1053967672365301863),(606,107598235323386772274356229),(612,1098976176955883653),(613,40805932393951846392594473),(616,1062977070777794724),(619,968378385771675814),(627,131407277514854),(628,131407277252710),(629,131406874599526),(630,135805726416998),(631,131404995551334),(632,135803042062438),(633,9076870068534930620518),(634,9076870068534930358374),(635,1071984267951915110),(636,9076843043636752203878),(637,17114800360),(638,9076870065234516426854),(651,132506789388390),(652,16711983206),(653,15638241382),(654,128108473950310),(655,17114660999),(656,16175145062),(657,132506788896870),(658,16712015974),(659,1144007225158811774),(660,15637749862),(668,1144045712696524903),(672,124826092412250233525387314),(674,9408965512753342562463),(675,126941712560545388294848554),(683,12544457075194570924117),(685,65305546110558776927524043133746167844),(686,15495773987504701325371),(690,93696104717478324525588505),(698,16108069092),(701,1053967672365326439),(703,36573991003988746660413481),(705,9261373532570748764310),(707,13503584177088541573166),(708,13503584176538450182190),(709,132507192090726),(712,140203907735654),(713,132507191599206),(715,140203773485158),(716,131407411535974),(718,140203772993638),(719,1080995317913337959),(720,1144046262788374702),(721,1080989263015518311),(723,1121524408642084889),(740,2793769),(742,12544339963460102823956),(747,2474746155116483213256017660117027),(753,16577388646),(777,136353804116071),(781,16712130662),(784,17114783846),(787,16577650790),(788,972895731106103398),(790,125908511146086),(793,135252682399910),(794,16711852134),(797,136905708339413),(798,16712007896),(799,16712007833),(806,124834135071056535090585620),(822,140203706269886),(823,62870636635070971071570060),(835,25390246427773483714920452),(836,140204578537530),(837,14499438098204019703812),(838,119988322720105807885680644),(839,14647012050793696116740),(840,129659803073003585993244677),(841,15089733908562725355524),(842,15089787958356128956422),(843,3481897),(844,14610172612439680614406),(845,3514709),(846,3791262811320206461029392480079714459777548292),(847,3547417),(849,126033542186047456325828627),(850,14462598659850004201478),(851,15237393443291700338707),(852,14794640053176776130566),(853,1085486270741029009),(854,16712122584),(855,124825206662251983023669283),(856,1825629815405912092242252031639556),(857,124826092376219787239112746),(858,9076798002144061104275),(859,16712007893),(861,2924825),(862,3514649),(863,4612235514213554683945),(864,84628386433234242466406425),(865,3547421),(866,15385134061506068627506),(868,15532708014095745040434),(869,8560226107788530884753),(870,15790962431127678763058),(873,10957910980216551571512),(874,9150666049826107293801),(875,3547433),(877,3547437),(878,3481959),(879,19607897928538539447156311339269521416),(881,3449143),(884,3547447),(886,3383611),(887,3416379),(890,89070240825423),(891,3187015),(892,1148555360108110007),(893,3252549),(894,11990680904179520684036),(895,14499618272979467206722),(897,3252551),(898,3285319),(899,3318087),(901,77078245457933743560900710),(902,3252585),(903,14610298737421724516418),(904,77078245471463234409357414),(905,3481969),(906,3514711),(908,2793753),(909,3449173),(911,1148555360443547831),(913,3383639),(915,3449175),(917,756693807639068712),(919,1144003375592931454),(923,1026909785281298532),(924,1085464828318040198),(925,3514721),(926,34437981671712676911211771277834663155313869586457),(927,15237560108916392214578),(929,125908376911974),(930,3449189),(931,1085497266528452719),(933,3383655),(935,963859390498111574),(939,1105974),(940,1116981777828708472),(941,729666712316706840),(944,140203504681062),(946,3023189),(947,89070240825468),(948,1008895386771816544),(949,930967483902535827544567259161),(950,16712130759),(951,74357719574409954863661158),(952,954852191243370580),(953,12617996332616766644249),(954,1053962173800874068),(955,1130522268021588116),(958,3449209),(959,8707894651364685938852),(963,8449581680388421787782),(964,9371698170855431282807),(966,3416445),(967,9003078578194030895252),(972,3383679),(973,1031445275444158674),(977,1148550410090709094),(979,1103514411602354278),(980,1148547113166618726),(981,1148555360107487334),(982,8892123365033620152460),(983,9150332724075624693846),(984,6288113992057980560283909306638361),(985,75566940623006105582846130),(986,123157047681176),(988,32521712275779370751121438640929232278638356144164),(990,1071984266945257574),(992,1085498364362252390),(993,89464680084048367610699781),(994,9408924974860010389606),(1000,1099008066819752038),(1002,1099008066820087910),(1006,1008923974476701785),(1008,9003056068993060020293),(1013,117108324352147),(1021,1008915724783845462),(1023,756693258285949060),(1028,1085497267938148565),(1034,5071211541164764744863114568425574),(1036,107598567396306946577735716),(1041,113945870671143168243367972),(1046,1085497268139065455),(1048,16712081624),(1053,9372031483410298249361),(1055,983098),(1058,1062977070778040533),(1059,1130524467246309524),(1061,8412724196295184293984),(1063,972895729294139494),(1065,11437553315291949621286),(1066,9408965495707892056198),(1067,1080961229026295967),(1069,2576083914944398493133443833167880),(1071,421969742677092898114105378711087295365124),(1073,427415755929323171560023963161679183790084),(1075,1117021365079736440),(1077,125908847091925),(1079,74357940935343790536409266),(1081,8560262144832692600965),(1083,74962293142164266279698534),(1084,968374535937269896),(1085,73752850809213623079706787),(1087,968374536541249670),(1089,132503030710406),(1091,9408663734191557648528),(1093,1711498158918287445),(1097,792726454291169289),(1104,1144045712696983743),(1110,299612925378793133324431073305),(1115,6752310055833672138854),(1120,1148550411500175462),(1121,9076883580983482564710),(1122,132506923491430),(1123,8449577159745693040742),(1130,855784545454309478),(1131,628947897750370604594906054758),(1132,1008923978503233625),(1133,140200014782623),(1134,1044935730609332360),(1135,2535603294400404397170350321500216),(1136,15772393684),(1137,1067478470845169868),(1138,2150158270771006118228631549427716),(1139,3416405),(1140,9408924972658705547366),(1141,3481957),(1142,1071984269831364710),(1143,386576056526328996030301003998396661497862),(1144,1121531563522007209),(1145,76775681939150651088568423),(1146,125355601207443),(1147,8892393618945487437969),(1148,3383607),(1149,2941285),(1150,4058770141607484645417),(1151,3088695),(1152,8892402629447505453264),(1153,136905708183705),(1154,16711491686),(1155,12544673261168609632338),(1156,6287923342037010454826710857039913),(1157,140200551514246),(1158,7261870194180952373614738944606230),(1159,402934868776915099712931983710390831095846),(1160,9003002018649833939091),(1161,139650191532151),(1162,9076798002144061595846),(1163,886400735498763035597200613417),(1164,9076798002144061595798),(1165,13245307245356535971896),(1166,135252682399894),(1167,824251650810208390),(1168,140204444647656),(1169,963870936511217766),(1170,15772418269),(1171,2150158270771006118235229424582662),(1172,93997819650032720083730440),(1173,136904567357609),(1174,136905573990583),(1175,1085498367650955433),(1176,125905424138393),(1177,119307280253014),(1178,16442687572),(1179,117108257243272),(1180,140204511191142),(1181,756693258352721960),(1182,89070240825402),(1183,9408911461859823255654),(1184,1080989266169634919),(1185,954858789118541908),(1186,9003033546046450606276),(1187,13909259411126936551492),(1188,13909241395078958186516),(1189,968391030155321497),(1190,12544330959009425686548),(1191,9408839395470833500310),(1192,968381683366830182),(1193,12544177830023884120084),(1194,70126110225840184721735812),(1195,9003002020299303198868),(1196,3416421),(1197,4990007617582793537179848369430674),(1198,100617059377302),(1199,1080989263015518249),(1200,118209782268051),(1201,36573843380488864300204052),(1202,70125667260751747770007684),(1203,1148555360107683942),(1204,1121520012542263432),(1205,13134626772667739963428),(1206,73753219807150989410713748),(1207,9003074084491282948260),(1208,941344691298836612),(1209,1044961022799683748),(1210,76775977073509290317160557),(1211,16711876791),(1212,9002984002600916123795),(1213,1044943977483362406),(1214,108203325499060384929980486),(1215,1148550410560405606),(1216,1148518522240098457),(1217,9003074085041038983270),(1218,8892375574860164022408),(1219,105015642554502),(1220,1044931881915932808),(1221,1085495064887845000),(1222,1148550411298848870),(1223,74960411403094023478378598),(1224,1148550411970019430),(1225,16711491737),(1226,9261373532570816012438),(1227,140200014921878),(1228,1099004215442088084),(1229,129757943210147),(1230,118210252169363),(1231,968391030155190374),(1232,8560149534498828394632),(1233,9002970490152766570589),(1234,11437553315291949621270),(1235,3121493),(1236,9408924972659376513193),(1237,11585127269531094761514),(1238,103367511432038939215175702),(1239,140203504623718),(1240,13134626775416653520932),(1241,1144050653250642023),(1242,1107989974220136617),(1243,1148550407942971494),(1244,9003096604688644874436),(1245,1022565072027804383796517068825),(1246,3121463),(1247,9408663734190483832934),(1248,9408924973207454621830),(1249,8560320698775009304709),(1250,74961370777921386825318502),(1251,73752924596188818204934349),(1252,104464947290257),(1253,136905708413157),(1254,732891636823294734149783724068),(1255,93695551328666912121307177),(1256,609136625364764877852272533606),(1257,968374537145335961),(1258,126035128867289459990429732),(1259,9003056068993060470917),(1260,93696104717478324525719593),(1261,855784546461098086),(1262,1107989974220087459),(1263,1085497264380911761),(1264,761199607497826406),(1265,1067478471247413351),(1266,136905573990502),(1267,136905708314840),(1268,4949504701725015994597852306260070),(1269,106393699810843989130215456),(1270,7221379649562506678158901750562836),(1271,16711999641),(1272,7969961814379738636420),(1273,267426182051991750787713015844),(1274,1044928033423917201),(1275,574463724540408509378176524391),(1276,9408924972660584398950),(1277,9408924969358224310374),(1278,1031441426012061798),(1279,11474419814280419016760),(1280,93694961032856553415655449),(1281,9076761955202013356184),(1282,89467041551042968243478536),(1283,7932924208295128989830),(1284,309521886043754414385807376404),(1285,1582191373794443236556237485244420),(1286,8892186428074330759270),(1287,16712081633),(1288,102763306790159455309414420),(1289,72846340916446987921522864),(1290,8560262136585549848729),(1291,37782916828106975730884644),(1292,1130507972357013670),(1293,972894630655066260),(1294,1112510068736827588),(1295,9408938485107660308582),(1296,1044931881915957401),(1297,1044931881915957393),(1298,132502493905041),(1300,75566866754954021060403378),(1301,1144045712361414830),(1304,131956697178221),(1305,103367511405016791560798230),(1306,1107986125325230224),(1309,77077876437491573635530921),(1311,7261870194180952373618037546737705),(1316,93698798140271469724581929),(1317,819750800968704165),(1318,6896593734709465357077566899003474),(1319,1044956624082018502),(1320,9076793500193768792262),(1321,117659958976631),(1322,824246703007883400),(1323,12544200349122673451028),(1324,12544673261168878067794),(1325,9003096604688644874404),(1326,7969714103204348854419),(1327,93697322468299567371010086),(1329,131949784948848),(1330,12544348986602209058836),(1332,16712122600),(1333,954846692007223385),(1335,1085498366040080493),(1337,1085498366912733360),(1338,972870438983245972),(1339,1116993324915392632),(1340,1144046255137038448),(1341,139654083879033),(1342,1148553159742546110),(1343,8375812720143709257879),(1344,968378385771675807),(1345,963853891261898837),(1347,547234787033035532597908938897),(1349,1108003718585311379),(1350,8449410519962276364451),(1352,761199607497760901),(1353,1112518865702125732),(1355,98416089661564),(1357,140200014905504),(1358,108203214782563847118823462),(1360,1032473428561955796012945842181),(1361,1351139264590807057),(1362,732891937394475107832152924165),(1363,15237474508083852247075),(1364,3122224120148755144278218918196238449356472324),(1365,693275741697817789794676277265),(1367,16711983319),(1368,13208332683067693391913),(1369,1085493418573201571),(1370,1080995317913796785),(1372,9003074085041039229061),(1373,1022569000003632902621112860707),(1374,1099005867797004421),(1375,9076834012795984093331),(1376,89467041551042968243478564),(1377,19607898005299889564447825843500253192),(1378,1053962173263822902),(1379,963857191877664917),(1380,74356833937019841417511061),(1381,13134568226422340206633),(1382,32702359268957250212457692545367717987218651922436),(1385,136905574121655),(1386,11585104749883086422035),(1387,103371385356380809277882390),(1390,1099010815599329485),(1391,8892375600152220205201),(1392,7221072671868413954247777107345417),(1393,1148555359906619582),(1394,1053962173263708200),(1395,16442687588),(1396,614092012852929720479681036408),(1397,1531272257522393108),(1398,36573843357957120254591001),(1399,118779396932022974044848134),(1401,108203214755541697383677987),(1402,13134568226422339739683),(1403,56829486763040181729826283276793995346),(1404,36573843380488864300204057),(1405,12618117933655130808342),(1406,1080992568060772464),(1407,84628054252205135909519377),(1408,89464347826474012052168712),(1410,128657491853436),(1411,1098976176955924613),(1412,17114259606),(1413,1148553157192073382),(1414,140204242821286),(1415,17114259622),(1416,9003074083389556687011),(1417,886463599936530901493638414374),(1418,3579060210200236974105),(1419,89464347826481709439066147),(1420,65968943141580608564037695745023950854),(1422,1144042962843959422),(1423,9408938480160462266546),(1424,564532698138107373520033136656),(1426,53839737680053527868115015603807658009),(1427,554629177676250378731163729936),(1428,93695551328668561455898665),(1432,250093812170447533423001124868),(1433,1148553161084854494),(1434,8855468570962234753110),(1435,126035018231857714397929491),(1436,8892393622246639665327),(1437,1603340298196131881),(1439,76775681867052368005955670),(1440,14056833363716612964420),(1441,8892402629997261021381),(1442,14056833363716612849684),(1443,1062977070777917636),(1444,9224480056518695936147),(1445,119686534117683002794442758),(1446,10478164997470417002516),(1447,136351455412344),(1448,134152700854420),(1450,8892393614000101294220),(1451,16711983329),(1453,2535603290470878943056946906439748),(1454,8892375593004522053808),(1456,13134644787616005505065),(1457,1148553160681832623),(1458,9261373532570816012486),(1459,8560320693277451124884),(1460,136900540088432),(1462,4169428086949073575977),(1464,262469585527588075253608267780),(1465,1031447471044313184),(1466,84628054252205136379322373),(1467,1130522268021661844),(1469,2941239),(1470,136903694188598),(1471,100066363891861),(1472,25994524856629262324645892),(1473,75566940623002805772632227),(1474,17114800344),(1475,10920981453923043057702),(1477,1121521665769283737),(1478,309521886412761358952064237618),(1479,12214820918),(1480,8449581680387482091654),(1481,9003042551046480740500),(1482,7969961801734012739720),(1483,999917328065290387),(1486,13171520269061697765432),(1487,2793783),(1488,12654880814114687041556),(1489,76775681939149551375769808),(1491,1042378157802076468892043608100),(1493,9003002018649968648388),(1494,9002984003701568995421),(1495,103367511432038939215175750),(1496,534854781217969167059612000392),(1497,819742003801809045),(1498,9002984002601856040981),(1500,972865490711134353),(1501,13134969048988400787554),(1502,2454463748535957987331105765130276),(1503,9003002018649834405909),(1504,9002984002601856041053),(1505,136905573982377),(1506,74961333771843249795793016),(1507,1044928033423794309),(1508,136905708183721),(1509,1531292598621872153),(1510,136905708314793),(1512,1121530463808577705),(1513,16712122521),(1514,37783433354948290946965529),(1515,14462814860124271362078),(1516,140204444393625),(1517,9113790569483148492948),(1518,1031449121452834983),(1520,118780098020886115820675078),(1521,124826203092707527279206450),(1522,1878069769929400345),(1523,72846340925455836443705520),(1524,136905372770519),(1525,37727754299303043124454777736270461246021935972390),(1526,11811676193),(1527,17114800297),(1529,1085495064887869604),(1530,1148518522240229545),(1531,972864940955304072),(1532,7969817686545936883848),(1534,299614134341569300789526421540),(1535,2454463747326441660207795185958948),(1538,8338788606713825362083),(1540,139654084690045),(1541,109413689352324),(1542,1026937276964839561),(1543,972865490711134341),(1545,125731495252644226545369113),(1546,8892114362782906040454),(1547,77078245480451741697835142),(1548,1044931881915941017),(1549,1121493075581239449),(1550,1053962173867925638),(1551,1008923978503487577),(1553,9187509990133301837976),(1555,1031438677166071941),(1556,2924855),(1557,1053962173935091798),(1558,13134824936549372452965),(1559,1148555360443703471),(1560,309521885785499997353873653780),(1561,37783433323423093555372057),(1562,66498890031626627358703748),(1563,1067478470241067140),(1564,131407545991345),(1565,77078097897524390775996594),(1567,65289668996545128644722841),(1569,950352441181880454),(1570,959382730449256582),(1571,16711131259),(1572,77078245480485829914345686),(1573,604181237950387020868101283929),(1575,1085497817693896828),(1576,124826092376219787239112763),(1577,73753035317166962457616517),(1579,1044928033289543813),(1582,9003074083391570215081),(1583,127554691563665),(1584,1148555909796561008),(1585,1112518865903722660),(1587,75566940623001156840734867),(1589,1144051210187161640),(1590,1144036915731415198),(1591,6715371514091954159641),(1593,1148550411903025342),(1594,102763306790159455309299732),(1595,9408924974310053511344),(1596,1085498367650930864),(1597,132506520461478),(1599,11437427216151650689062),(1600,103367511400512091415044121),(1601,106389051217824416216514592),(1602,1144050657008795767),(1604,8892154895179552374918),(1605,136904768790711),(1606,95668116070537),(1608,140203706007647),(1610,1085498367919587473),(1611,1053967671761666148),(1612,1053962173263577112),(1613,9003056068993060806820),(1614,140203706245335),(1615,9150670558377631498360),(1616,95668317397126),(1618,1085497268139327633),(1621,140204578537635),(1622,1044949476048150661),(1623,1116985627394588792),(1624,1116981778298609784),(1625,16442687608),(1626,12618104422856315822087),(1627,134152365309973),(1628,954856040809250900),(1629,1008899236337696864),(1630,1031443076219551892),(1631,7969961814379671527572),(1632,8892362086604223414470),(1633,1603350193733673001),(1634,8892362086603216265352),(1636,8449581680389763965064),(1637,972894629782691993),(1638,1117009262330716247),(1639,125905155538984),(1641,1117018612743422072),(1642,70126110225840184721973384),(1643,93696436957031684236566569),(1644,13208364209366676987945),(1645,9150648037630714986616),(1646,73753109063630655013429452),(1647,134151425695891),(1648,26307510343),(1649,1144003376062832766),(1651,4706083593994918269281531493286020),(1652,1080956830375624816),(1653,999917878961954963),(1654,8053514291),(1655,12544330956260780974100),(1656,1603340847884836905),(1657,1116983427096051752),(1658,13208400242012188368963),(1659,1080989815724458096),(1660,92919806705788),(1661,881485849756110304603473240165),(1662,65288746551235259491606676),(1664,103368729025234195102474310),(1665,89070710726780),(1666,16442654820),(1667,135801967935590),(1668,12544231877068844466196),(1669,75566940483363176556175494),(1670,1099004215106412677),(1671,887299847174111366),(1672,855784546259722390),(1673,8892091841485831471238),(1674,1080981019430133872),(1675,73752592536779443454361734),(1676,1008923425392205920),(1678,1117009816449097848),(1679,1085495068914720932),(1680,70126147119328881896915096),(1681,118210252169369),(1683,1085498366040080553),(1684,596749969313893412943820849286),(1685,1414200106143932451),(1686,2535571098588731946560855728062470),(1687,12618577296968697438233),(1688,529870376669163829950157144080),(1689,3813592145222508267785030352119133762570207236),(1690,12544200351321898524692),(1691,124825206662251983225012259),(1692,334878395169593665187956620903309435486366),(1693,36573843403006862437056537),(1694,1117015858863579161),(1695,1144036915261628574),(1696,1144052309028421790),(1697,9408947483511224983702),(1698,20106967018098211224183449375629262873),(1699,93696215524046855152787481),(1700,484618917527829562866940207142944716955670),(1701,131957302051037),(1702,1085493416090214536),(1704,963858841145106578),(1706,68914749120711866337534055),(1708,1031440324218732678),(1709,15906668763),(1711,170157966931502886444376188834144990691334),(1713,113643491687322917278253081),(1714,1085498367650693265),(1716,36573991003988746660290585),(1717,140204444623061),(1718,113643491687322916607164441),(1719,73753072152125359902589065),(1720,139654083772513),(1721,16712081561),(1723,9408947463717465038995),(1724,140202162446489),(1725,9076770979995400216723),(1726,2150158270771006118232481115291654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395781,get4 s2395781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5924b7c96f02c9 0x136469c416593de 0x289e26c8abe93df 0x20ea516c4d91569) (w 0x1364450483b89b2 0xce619c87c889b3 0x132a01bc0370f99 0x1044b4875b0526)) (q (w 0x2c00180370086 0xda265c757001a 0x18d467347c996ae 0x1f2439b84cb0a4a) (w 0x11402382090e5e 0xc006800b0e56 0xdc021804112d2 0x10c50780148087))) (q (q (w 0x34001800b006e 0x10e01b840b074e 0x18f418a853706e9 0x11403d80470082) (w 0x1da2020c043006e 0x1cac1498043162a 0x1ec04180811286 0x34001800b0eae)) (q (w 0xdc1fd8040808f 0x2abc001804505e2 0x2c023874f006e 0xbc2023c003001a) (w 0x104431f80410a62 0x1d6c01b80450006 0x34001800b008e 0x2c1de872e8083)))) (q (q (q (w 0x10401b800d0006 0x14dc33d8014808b 0x101402187690c7a 0x2c0228041006e) (w 0x1cba020c003001a 0x10419c851f0cf6 0xc00580430ed2 0xdc020853d001a)) (q (w 0x173c2ea8a088007 0x362e686528017 0xde2ca82b30cd9 0xf42020c4550cb9) (w 0xdc4365404392b6 0xfbc1e540458a76 0x1ee17a8af2808f 0x303a040c3e90c61))) (q (q (w 0x73a041c9f101d6 0xc0434209844e 0xce60018882810f 0x2621bac0031215) (w 0xc4c340998006 0xca60018328874f 0xcd2169c00305a5 0xc4b243358006)) (q (w 0xcce00183328997 0xb3a16ac00305a9 0xc5c842cf8006 0x173e00187388a3f) (w 0x2702365c003116d 0xc385472b8006 0x1ce60018c168e17 0x30d23abc003140d))))) (q (q (q (q (w 0xc621475b8006 0x6e600181b88f93 0xa3a3e6c0031a15 0xc650428f8006) (w 0x22860018c449107 0x3222197c003065d 0xc68b48b78006 0x250e00189e89217)) (q (w 0x344a4adc0031829 0xc69449658006 0x1e1e001878692d3 0x30724c3c0031a1d) (w 0xc6ac49c18006 0x247e001891e93d3 0x2152166c0030599 0xc43f48558006))) (q (q (w 0xbe464088a28007 0x32c08b487f85e6 0x281e51888ca93e3 0xa1a507c0d91349) (w 0xdd43354a2f81ce 0x28e62858962946f 0x1dca51ec3a70589 0x34ac43146598cb2)) (q (w 0x17940c4828890c7 0x290e17984de9483 0x15161ba8545010d 0x315c54881d50a45) (w 0x291e1f78628948b 0x18c2530c5910ccd 0x97c68649499292 0x29b617c8d7a94cf)))) (q (q (q (w 0x27f64fe80c5065d 0x29c613082630ed1 0x22d43398831115d 0x2a1620288b3170a) (w 0x2272544cbef1009 0x1e4438d8a571786 0x110c2fe856b0ca6 0x2a1444780bb1166)) (q (w 0x22cc54488b50c86 0x307c5ea4a89900a 0x133c2ac8bc3113a 0x248445a864301fa) (w 0x2a3e459888f0a66 0x2a3c2f288f11811 0x17f40d285331242 0x2a244558a851166))) (q (q (w 0x149431b4533900a 0x2a2630d85fd11e3 0x2a3e336864f1459 0x311c54ac4430d7d) (w 0x14cc542888f1166 0x2a544594a999512 0x2a7e1498cd6952b 0x1c6c5e58aaf1139)) (q (w 0x22ac2b486530f22 0x110c22c86471532 0x2ab6542888f1166 0x9541548b9f1211) (w 0x227440f8bcb0526 0x2fa42958c8b0062 0x116455688af1396 0x2a1444780fd1166)))))) (q (q (q (q (q (w 0x146454c88ab0a66 0x279a22cca991156 0x35cc45745198822 0x1f9a295c4590fce) (w 0x19cc018845917a6 0xec222cc8b30a56 0x31e42bc452b930e 0xc45e645338f8a)) (q (w 0x18842c886689213 0x2d9c1d083b29397 0x27e21d0c5ff05ce 0xbba4f3c5170952) (w 0x12b416a4a8598f2 0x19441258a849533 0x2a162c889cb0ec2 0x2ab61a283410639))) (q (q (w 0x22d42c6864f15c5 0x161a557c8b30ce2 0xe9c5064ab58442 0x28360e2824b144a) (w 0xa3e2948063051d 0x22d2512c647106d 0x97c4cb8ab78ce2 0x2afe45984591162)) (q (w 0x2a54567c967156d 0x22bc13788b7100a 0x180444788ab0cfa 0x2afc07385db0c06) (w 0x2a5645984591162 0x22bc45a83391535 0xde450485690ce2 0x32c44788d90886)))) (q (q (q (w 0x116445880b1021a 0x2afc075889d01ce 0x17b44f7410d9166 0x73401b8c2f0352) (w 0xa240c188830ed2 0x19c445a82b11536 0x97c22c88b11166 0x22cc33e88af0672)) (q (w 0x22d24f7c4591162 0x9cc33889ef0c4a 0x38c12f8a95021a 0x22c455f80eb01ce) (w 0x22cc51288b308b2 0x110c1f9888e821b 0x22ca1f9c8b3085e 0x27be22c88b1156e))) (q (q (w 0x292a54ac345089d 0x12a43e284cf044e 0xce43854abf93ce 0x194461787ab15a3) (w 0x12a43108add05de 0x2afe55f857115b3 0x16342b88c9506e9 0x22cc33e88af155e)) (q (w 0x6a4048806c955f 0xd9c2688b550b86 0x10b2048c57305ca 0xe2c33586b5029e) (w 0x244177865108e2 0xf5c46c8623155e 0x14b455f850b0c62 0xa544f7860d089a))))) (q (q (q (q (w 0x22bc086881f100a 0x22cc22c88b10cfa 0xf5c5c9414f8c02 0xcba35ac3870c02) (w 0x22c4318850b080e 0x2a541d84adb88b2 0x147c5b983891222 0x2b6c1eb86b51223)) (q (w 0x201414a860d029e 0x1164458810d103e 0x1804488414f8c02 0x243c16246b5880e) (w 0xfc401b866d1106 0x9cc0578b729223 0x273c12a8836952b 0x145c55f4adb8546))) (q (q (w 0x26e404882ee957f 0xe5416b852d0c02 0x2b8e459844306f2 0x14b40488aaf05dd) (w 0x239c571889d0123 0x1ad4226888f0ef6 0x22c433e88af029e 0x2abe45989ef08b2)) (q (w 0x1134557809111b1 0x19f445789ef0d6a 0x24645984591162 0x24442be82a3147d) (w 0x1ad60db8471193a 0x30bc06885e91529 0xb1412a888304fe 0x11cc2138339106e)))) (q (q (q (w 0x1ad456d891102a2 0x6dc28580910ca2 0x23e43a586d7157e 0x18040a787790f0a) (w 0x201414a89ef0c1a 0x19f4457810d103e 0x24645984591162 0x20dc08c825514bd)) (q (w 0xf5c36b81e70092 0x6dc661857f0e92 0x43440f82950c1a 0x15ac22c88b11096) (w 0x24445581971166 0xfcc411414f900a 0x5a41eb84770c62 0x116445881150232))) (q (q (w 0x14844fc41519166 0xa40d5817f07e7 0x183413f80d102a2 0x65c2b5884b052a) (w 0x19b440280911156 0x9cc32885eb0b22 0x20dc12a85db0bde 0x19f4457814f1396)) (q (w 0x27bc45984591162 0xfca0a8c10d103e 0x272c2f58151035a 0x19f445789ef029e) (w 0x54645984591162 0x5441ba824f136d 0x19f445789ef029e 0x53e45984591162))))))) (q (q (q (q (q (q (w 0xb5c44783d70759 0x130421784430c62 0x23e44ac89d50ef2 0x15ac0cb814f0dc2) (w 0xa5404888ab1096 0x207c30688b3100a 0x24622c88b1021a 0x53e4598a250ca5)) (q (w 0x22cc2218407111d 0x2a144db837482a3 0x22bc125852307e7 0x22cc22c88b10cfa) (w 0x14ec1258c188d6b 0x26c44dbc18d11b3 0x22cc33e88af0d6a 0x2444f784591162))) (q (q (w 0x2f8a4e5c7910e8a 0x5441d74a2584aa 0x110c44786031142 0x272c0a7842f1166) (w 0x14d44eb41518122 0x9cc2f98a711397 0x2460488601034a 0x244455856b02a1)) (q (w 0x269c0a740919166 0x18c29d898a82a3 0x15f432086689317 0x25fc47e8adb0d7e) (w 0x275444e86e10c46 0x212c14a819712c6 0x1164458898b100a 0x2c44f7810d103e)))) (q (q (q (w 0x110c06380c10ed2 0x12dc04880cb111e 0x2782086c8b30ad6 0x19f4457498b837e) (w 0x1164458810d115f 0x544532410d9166 0x4c2ac8b1f113a 0x14b456e899b14b6)) (q (w 0x2c44f784591162 0x32c447844314e2 0x12b45b986011166 0x3043b4810d1156) (w 0x6e2048c091018e 0x22ba086c2c3172a 0x22cc22c88b10122 0x180c68c82728123))) (q (q (w 0x276c4fa83a682a3 0x22bc45949a7838a 0x19b2457c4591162 0x97c4cb82b10792) (w 0x230444e881f0b22 0x1824305860d116a 0x22bc22c88b10c0e 0x20144cc881e93eb)) (q (w 0x11644588299052e 0xe8252fc0910fce 0x22bc0a7842f0a5a 0x268a1d0c77b0f1a) (w 0x2dcc1c4814f05ce 0xe843bd878d0c06 0x17cc4e18a708743 0x22bc0d2852f02a2))))) (q (q (q (q (w 0xe8668c83a09347 0x142c55f89af15b1 0x268c40283a10c62 0x116445889f514be) (w 0xe8668c8603115e 0x19b43bb83c71139 0x18c42c889670c16 0x212c14c857f006a)) (q (w 0x116445888050356 0x346445780910fce 0x54415889971156 0x25b42e141ab84be) (w 0x2a6c51a8c3b0136 0x2fd44508cbb03e2 0x54414481ab0496 0x22bc12f86250562))) (q (q (w 0xfca0d5cd190c06 0x13fc42585030496 0x207c30682970c62 0x22bc04887e70356) (w 0x11644588671116a 0xeca0d5c8ab1166 0x10bc281849d1776 0x180c450814f0d6a)) (q (w 0x1e344ac88ab1a32 0x22d41d081ab0ef6 0x22cc22c88b10ce2 0xb7c00b8768878f) (w 0x1c3c1d986fb0712 0x10bc222843705ae 0x65c4ea84c11676 0x25641e388051096)))) (q (q (q (w 0xe8445581ab0ef6 0x180c1c98871109a 0x22c433888b51a32 0x1fea0d5c8b308b2) (w 0x29c45288b1f096a 0xec417382e91382 0x312c1c28623124a 0x6ac1eb87dd07c6)) (q (w 0x22cc68c8671116a 0x2443f384591162 0x61413941ab8c06 0x98430183b105c6) (w 0x350c38f80f4830b 0x215443d807d08e2 0xb8c6558c2f0bee 0x188c1c2800f0752))) (q (q (w 0xac415a80f48743 0xea63118a7d1a86 0x3d42df8665079d 0x188c15882b50672) (w 0x14ec35f88048767 0xce441b85c30c8e 0x22bc4c888b308ea 0x11c3a68a42878f)) (q (w 0x15f432086530f1a 0xecc1e3866d0cd6 0x26443048503093a 0xea422783670696) (w 0x6141d083ab085e 0xf5c3ee83850c46 0x180c04884591162 0x6ac130800f1166)))))) (q (q (q (q (q (w 0x6741394185915e 0xe1c62443a184c2 0x2c321d4c5ed070a 0x2c9a1d9c6210396) (w 0x5744ec8b3b086e 0x23e44ac89d502c2 0x18c43bc877b0e7a 0xcec1d9881f0c1a)) (q (w 0xea43888cab106e 0x65c2bf86210b22 0x2134402884b0532 0x1f9c22c88b110e2) (w 0x98445986030122 0x22ac0c288af0356 0x12c40df89fa82bb 0x22bc29d8bf282c3))) (q (q (w 0x66c21b86b08753 0x26c432980d301b2 0x1cfc4ac878d04fe 0x18c43bc877b11f2) (w 0x6f440f829704aa 0x140c24e83a9035a 0x20dc32381610c12 0x1eec0c2815d033a)) (q (w 0x1f9c22c88b1109a 0x22cc1c988af0122 0x34e45581ab02f2 0x6740df852317e5) (w 0x34e06989ee82bb 0x2aca0b0c52d12e5 0x22bc0d580d30342 0x14bc4cd89a281a7)))) (q (q (q (w 0x15ac4558559115e 0x20b448641859166 0x8dc06c88f90e96 0x18c45ff889d0ef2) (w 0x6341d883d707de 0x2d1c4cd84d11a32 0xa5c0db82e70a5a 0x180c45780910fce)) (q (w 0x15ac45589f50ab2 0x614402850b1166 0x6ae22c88b101a6 0xac41d4c1d10511) (w 0x17ac33888b5185e 0x156445788090bca 0x97c22c88b1030a 0x22ac0d081ab103e))) (q (q (w 0x61645980d30ad6 0x97c0c28ab302a1 0x22ac45781ab103e 0x54606988b30ad6) (w 0x22ac0a884a91011 0x22cc06985590ad6 0xdd447440d3915e 0x1fec0228671116a)) (q (w 0x2e9c4d882d70a46 0x53c5ea87910e8a 0x6340d288ab0ad6 0x116469e88af1162) (w 0x223c22180910fce 0x22cc41b864701a6 0x30bc522873882a3 0x29c412f8671116a))))) (q (q (q (q (w 0x54413985e90bde 0x22c4459824b0742 0x22ba0a8c459115e 0x2f543fd41858a42) (w 0x1f9c22c8d3d0ad6 0x24fc45588b30122 0x191c2c88185157e 0x22cc41b8671116a)) (q (w 0x1164069888f1162 0x34b400641ab915e 0x15944ec8aff0866 0x23e434f88e70f1a) (w 0x18c43bc87850ef6 0x207c30681ab0a16 0x34f4438884d0f76 0x116445888050532))) (q (q (w 0x2443f380bb106e 0x22cc069888f0886 0x89c3da8a9a8357 0x5541e484768767) (w 0x23a41e3c66d0ca2 0x7442c8818512ce 0x2d440c182890766 0x97c31282b1132e)) (q (w 0x22cc33888b50356 0x22c40488151115e 0x25fc44e415188b2 0x65c5fe86310366) (w 0x2afc455884b0ad6 0x22bc459884d0f76 0xa64069888f1a7a 0x183404887e7100a)))) (q (q (q (w 0x60e22c88b1103e 0x183414c8bfd0365 0x7a402686988357 0x110c0a741b39632) (w 0x18c43bd878d029f 0x34c4478d3d0a06 0x54430088ab0ad6 0x22c414b860d1166)) (q (w 0xece04887e708b2 0x1e340a7c14f1165 0x2ada1e4c6310ef6 0x22bc12587a70e16) (w 0x22c445981510bb6 0x2ada1f9c3b308b2 0x18c40d5889d12fe 0xfcc402884b032e))) (q (q (w 0x1eec30682970766 0x34f445788b1109a 0x1f9c22c80d3111e 0x1804455856b0122) (w 0x22ba0d5c8b302a2 0x207c0a885db159e 0x22cc22c88b10356 0x1d143c8814e8767)) (q (w 0x22cc2b580d3111e 0xfce0a886011156 0x6f402d8a350ed1 0x2fcc0fe8c5f010a) (w 0x26c40c6853b116e 0x1164458824b07e6 0x22ac2b585d9115e 0x207c45981510c02)))))))) (q (q (q (q (q (q (q (w 0x20120d5c3b30356 0x15ac1d981ab1ad2 0x22cc0a886011156 0x34c4478d3d1162) (w 0x54604887e708b2 0x239c0d5c4430019 0xa641e443b38f1a 0x34c4478d3d0a16)) (q (w 0x22c430480910fce 0x87c27043c988b2 0x2c9c6be85d1036a 0x2bfc05a8397169a) (w 0x15842b788370886 0x1b5c47384330792 0x1dec3a5869f0d86 0x142c31887790f0a))) (q (q (w 0x21343dd88050532 0x223c69e88b310e2 0x2c404887e701a6 0x1164458860902a2) (w 0x22d42ca87388793 0x17ac33885bd11ee 0x22ac29784cf18c6 0x22c445985590ad6)) (q (w 0x9b4457824b08b2 0x2ada1f9c15104e2 0x33c17780a908e2 0x134401385eb0ae6) (w 0x14bc6a684d314b6 0x9c413688af0496 0x2f5444e88b1089a 0xe7416b88370c8e)))) (q (q (q (w 0xfcc0a787910e36 0x34f40a880b10792 0x110c04887e708b2 0x9e45980d3111e) (w 0x14ec138c1ad17e5 0x12ec16e81930596 0xe7401388ab0a06 0x1d342e8871b0e8a)) (q (w 0x53c1d98a090f22 0x20dc323844307e6 0x22cc45887bb04da 0x34c4478d3d115e) (w 0x2c404887e708b2 0x5f2013c3c902a2 0x1e5c16582030326 0x194c005874d05ba))) (q (q (w 0x110c1d98b5b1412 0x2e24e856b0c8e 0x19c41518a851169 0x207c306829704f6) (w 0x116445881ad038a 0x9c29180910fce 0x24fa0a7c8b3115e 0x259c4cb82b1078e)) (q (w 0x61433888b50b22 0x22bc458825f038a 0x5f6459802708b2 0x6163d5893915a1) (w 0x22bc01381830bb6 0xecc370814e8307 0x92c29187c50ab2 0x19c412a88b50306))))) (q (q (q (q (w 0x22cc458817d103e 0x34c4478d3d115e 0x2c404887e708b2 0x24641b802702a2) (w 0x92c29188c30a65 0x164431089e70306 0x22c44598671116a 0x2440138459115e)) (q (w 0xa2415889ee81a7 0x244069825f0bc6 0x99c1464027804e 0x34e06582728123) (w 0x15120a7c53b1831 0x4444ae41518ca2 0x2c4a088c8830382 0x2f6a0bec1b10e02))) (q (q (w 0xd9c4c841838bb2 0x235c2a48982851b 0xd6426f42ef89e6 0x92c51043c786aa) (w 0xfce33888848793 0xf6c01382cd10d9 0x2dec13f42cd87ca 0x1a0443e445989ca)) (q (w 0x102e205802689a3 0x14ce31382f909f1 0x4c00880090de9 0xffe1ff80268a8b) (w 0x9a200c401004d 0x103c01343f787ee 0x100e2018026881f 0x9a23fc47f004d)))) (q (q (q (w 0x1124013436586ca 0xda61b480268893 0x9a235c46b004d 0x11a4013446788ce) (w 0x11be237802688d3 0x9a236c46d004d 0x120c01344818902 0xdb61b680268907)) (q (w 0x9a1b7c36f004d 0xdcc0134487890e 0xdae1b5802686e7 0x9a244c489004d) (w 0x1034013448d891a 0xfd61fa8026881b 0x9a1fcc3f9004d 0x121401343ed87da))) (q (q (w 0x5ce0b98026890b 0x9a223c447004d 0x5b4013446588ca 0x5ae0b5802682db) (w 0x9a0bac175004d 0x1264013417182e2 0x123e24780268933 0x9a249c493004d)) (q (w 0x12440134495892a 0x9e24b80268923 0x11da226c47b0899 0x11ec225447788f6) (w 0x113e23d844e8897 0x104a0bbc47b02ed 0x183c4d9441388f6 0x125e03f888288f7)))))) (q (q (q (q (q (w 0x29b220dc3670835 0x14ec1e446b187fa 0x1ad603e89688793 0x2aea22dc32b08b5) (w 0x185c699470b8326 0xd4e14983528e3f 0x1ce620681730931 0x21c19c85930b81)) (q (w 0x12640a681750e7b 0x11ac6984769891e 0x1e9e1b685c28eef 0xfde30e83f70c71) (w 0x1876311846b1665 0x1ed6249809b091d 0x6940d480cb12e1 0x1d0c19783190626))) (q (q (w 0xcbe1ff89fd05ce 0x100449547bb89fe 0x141c28488810ffa 0x18d444047bb8f76) (w 0x1eec43a850d0a02 0x1f7633e887c8f77 0x2e1444447e7910a 0x220420087fb8ce6)) (q (w 0x1f9e43e88850fce 0x1fee20087fb1109 0x123a197c51b065d 0x2222402c3690892) (w 0x264336881f8ce2 0x111c2a28a130b16 0xdb4440848f004e 0xffc40286350a42)))) (q (q (q (w 0x1ff2416c8850fce 0x2642e0853b1986 0x111c2a2858d0cda 0x22141b6848f004e) (w 0x25643f383ff100a 0xf1c1f988890e9a 0x182443a8503093a 0x20c44404099905a)) (q (w 0x2661ff87e70132 0x123c4dc84470a89 0x20141b682e70a5a 0x2642ff87e707fe) (w 0x1bd60d086f48133 0x181c30587771111 0xc7c03b807500e6 0xeaa3bbc3230642))) (q (q (w 0x2b723f3c41f084e 0x1f9c2a28449128a 0xffc173852d1372 0x2202416c0990bfe) (w 0x1fee416887d0ff6 0x1fec41bc67d1109 0x284a3fdc82d10fa 0x12640aa84470672)) (q (w 0xdb40658173022e 0x212e5848816905b 0xfcc06880d91112 0xd5c1aa87230786) (w 0x283440b484d87c6 0x18c414c82970ffa 0x1f7c1f1884d0ef2 0x2643bb8521105a))))) (q (q (q (q (w 0x212a426c83710fa 0xf8c1e180d101b2 0xdd2425c35706aa 0x223e162887180be) (w 0x1f7c0658173023a 0x222423783391096 0x137c3a8871507e6 0xd641aa884d093a)) (q (w 0x2643bb87fb10ea 0xf1a26fc83710fa 0x5cc08b43c7893a 0xffc26f886c8e2b) (w 0x1d46235881e89bf 0x137e04c888509be 0xbe446289c10625 0x1dde1b683ff08ca))) (q (q (w 0x7ce2e081f309ed 0x162c04384690a89 0xc6c17181f30b26 0xffc04c86ab0626) (w 0x112424c41f386da 0x1f9c0a6854505c7 0x2640308303010e 0x2594485414d87fe)) (q (w 0x270420f842708d2 0x2642c9814d063a 0x7cc1b683ff0c06 0x5344e0831c8d57) (w 0x17042e7824508d2 0xffc30180990d56 0x24ba04cc1f306da 0x1ff41b680990b16)))) (q (q (q (w 0x1eec288850310fa 0x1fec43a84df09fe 0x53631e88808133 0x21f431c82c11109) (w 0x17ec200814d0a6e 0x9ca04cc0991102 0x140c1e3414d8f9a 0x91633f888483e7)) (q (w 0x35ac43e43c78132 0x220433a86811112 0x2664428099078e 0x2214205853709a1) (w 0xf1e2fe86370c72 0x21f4268c40b1061 0xf1c01886730cea 0x91444043c7910a))) (q (q (w 0xdbc18d4245878e 0xff42368087191a 0x18040d28cde89bf 0x9c23783388d57) (w 0xf1c1f988808f77 0x14740d289a68fbf 0x6a437a47e784be 0xbe41fa83128deb)) (q (w 0x20de237866c8ff7 0x1e8c425c339056a 0x22041f988890b22 0x916122836d078e) (w 0xdb23d1c46b091d 0x9143ee484d8cfe 0x9161e38881110a 0x1d3444ec9591985))))))) (q (q (q (q (q (q (w 0x21d4457c1f31157 0x220430488850dea 0x221237ac245078e 0xf1c4408609115e) (w 0xfc42674875848a 0x156443e82b10a5a 0x19c4329867d1112 0x191c22183c71102)) (q (w 0x2644348601105e 0x2c2c444482f910a 0x1d2c27283f3035a 0xd641aa882f0f16) (w 0x97c1e388810c12 0x1bd443a8b21048a 0x1dc03a80730a16 0x22041918321063e))) (q (q (w 0x33ac3158245078e 0x5d401346f587ea 0xe9c4da482f86de 0x1ff441788758eae) (w 0xfd412f862b0dea 0xd940b680268deb 0x19441e7854501ea 0x222433585ed0c9e)) (q (w 0x151637a83f50fbe 0x46c16280e90371 0x22be1fa806302e6 0x3bc04385950fb9) (w 0x19b42a285ed079e 0x1f7c44486230cd6 0xf1c4408885115e 0x21f2077c3f5105e)))) (q (q (q (w 0x1de4318867d059a 0xfcc27288890e96 0xd542858295036e 0x221404c886906b2) (w 0xf1c44082450c12 0x3bc1ba881e859b 0x221441782cd0ffa 0x205c1fa83c71102)) (q (w 0x220444287510dea 0x5b404340ef878e 0xdb416289a90a8b 0xdd433e887d0496) (w 0x22140d2853518be 0x7cc59083f31112 0xf6c5d787290dba 0x26443480ef10da))) (q (q (w 0x2204304835506ae 0xc7c1908075078e 0x914191807300ee 0x205c0d68b0e80e7) (w 0x1ff428582cd09ca 0x1b741f9888900e6 0x21b41ed8baf0e52 0xd5c1ac835501de)) (q (w 0x2204304809910d2 0x220433f8245078e 0x2152039c885078e 0x6e41218475151e) (w 0x15640bd40758492 0x110c47383b3073a 0xf0426e827e80ef 0xfa41bc80d90e7e))))) (q (q (q (q (w 0x26639188f90c1a 0x1242077c42710dd 0xdbc18a417b88d2 0x684062832883e7) (w 0x9260428856848b 0x335a166c3390589 0xa544ff831f852a 0x38c4c743218c0e)) (q (w 0xa5c4b143238516 0xd5e1728c5c86ab 0x7421acc3690931 0x1cc47743c182fe) (w 0xfce0398a0a878f 0x1a62248c0731551 0x1cc38744dd80e6 0x1a9603986a48d33))) (q (q (w 0x1a52354c0730d51 0x1cc37f469580e6 0xe603980388deb 0xb1a2adc0730ab5) (w 0x1cc49342c780e6 0x1a76039869c8dff 0x2d2a387c07310bd 0x1cc5b8472980e6)) (q (w 0x1f760398acc8ea3 0x37a3efc0731661 0x1cc47240df80e6 0xc9603983248ffb) (w 0x357a40bc0731af9 0x1cc1a9481f80e6 0x2156039886286a7 0xe2039c0730365)))) (q (q (q (w 0x103c35641b395fe 0x11242238ac490af 0x218e37d869890bf 0x1ece311864f0f65) (w 0x2c72434c62114c1 0x112442284470ae2 0x21be2c5890090db 0x118417b87050e69)) (q (w 0x3643b98a33045a 0x178c2fb44618176 0x1c64230470584be 0x105444d844d1796) (w 0x1c9243ec2950c1a 0x226c43e888197ca 0x2216200863890fb 0x222601884050c71))) (q (q (w 0x191c42148b18bf6 0x48c05981349167 0x142c23d8630916b 0x182c454447b8c5e) (w 0x144453d8631118a 0xa6423d832f117e 0x11c29087769187 0x11e1c2862705f2)) (q (w 0xfac33888a9119a 0x226a3bbc67d07c6 0x22cc35f48e58ce2 0xdb424788b3885e) (w 0xbd4383876291d3 0x20ac66c8ab10b0e 0x17dc3a0862b0e96 0x16fc2ac854d0972)))))) (q (q (q (q (q (w 0x21c29f82170b1e 0x21ec0ba82d71382 0x242c59f8bab04c2 0xe141b686031166) (w 0x11b419c8465093a 0x29ec454850b11d2 0x1ddc338867d117e 0xfa41f583d711ca)) (q (w 0x111c58e470787c6 0xb9c43589b90892 0x29ec454852d0ec7 0x17fc1f183eb0ce2) (w 0x111c3cd47078e0e 0x1c1c4724777870e 0x1194417470787d2 0xb941758b1d00ca))) (q (q (w 0xfd417c87fb0636 0x23a628d836d10de 0x108c41586010e09 0x21f6254887d0842) (w 0x1cf60ba816d0e79 0x23be58e860115b9 0xdb40138499083e 0x12a443e88ee9203)) (q (w 0x21bc25488ee90fb 0x22043b948ef8a36 0x1804382882b1103 0x115447784270852) (w 0x22a439e887d092a 0x75c1b6886f11d2 0x12a4338889b01fa 0xa64383847b0a36)))) (q (q (q (w 0x21f60e686328853 0x10a633f842914f5 0x126418d8a4f1819 0xfd417c873d0ff6) (w 0x22a4474c36d0a42 0x20430588ef8cfe 0x226c21488bf0a22 0xa64383867108f6)) (q (w 0xe9c43e442994f6 0x1cf2302c6051226 0x18c427f887d86da 0x5b4043860508f6) (w 0x1262492c47b02ea 0xffc1b684a910da 0x18c427f8511117e 0x230c58e486d88f6))) (q (q (w 0x9c24c84650892 0x21b430588a907da 0x19c453d8429124a 0x1d5a461c2990e0e) (w 0x97c46183730c0a 0x21b430589131152 0x1c1c338847b124a 0x19fc2148a7b0532)) (q (w 0x303c06087888853 0x97c4e980eb197e 0x5ac0bd46059226 0x7240098c8d14a2) (w 0x18b4463831b05ca 0x231431382f90ff6 0x5ee290840d06da 0x1484254886f1201))))) (q (q (q (q (w 0x20b444d470786da 0x22fc288863107b6 0xce423688a90e0e 0x1264013841f1426) (w 0xdb4206852102e6 0x233433f84290fe6 0x321441582950cfa 0x330444d47898c5e)) (q (w 0x11b445482fb07b6 0x9c20f8a130672 0x23341b6852d0932 0x5cc23d83d70cfa) (w 0x1fcc41582950f12 0x1afa436c67f0852 0x22cc24c48c38c8e 0x23341b6817307ae))) (q (q (w 0x11ec43688bf0fe6 0x20ac14a867d0f12 0xd7223dc67f0852 0x20c1aec05f074e) (w 0x20e07581730236 0x182c45483f90c09 0x1afc03e86ca8c0b 0x9c217841f08f2)) (q (w 0x1034041836d0932 0x29ec12f88430c8e 0x10a43f988bf02e6 0xd7a3c4c47b0cfe) (w 0x12640138cc1149e 0x14b4041836d05f6 0x29ec0b9840d0e0e 0x11ec33f84290fe6)))) (q (q (q (w 0x5cc38347898f12 0x73426f486d881a 0x3ac31682f9079a 0x5ee0bd84df881a) (w 0x1dd2459c3e31119 0x19aa480c5710ae6 0x1e9a492c62308d6 0xf5c01347a78a76)) (q (w 0x24ae1a58494924f 0x24e630c853714d1 0x18f420586751131 0x24e629b89391136) (w 0x9a49fc67f02e5 0x19fc44c494586e6 0x5b40ba808692cb 0x23e43a5890c92cf))) (q (q (w 0x25b61fa848e92d3 0x25c631382f914a1 0x1e8e1eb8a6b0f45 0x11424bfc46b0795) (w 0x4943fe4991868a 0x19f444c49a38246 0x6e416249a7912a 0x2254340840a935f)) (q (w 0x26ce4d38897170a 0x22544d986731135 0x26d6205863c9367 0x26cc44c49c38a7a) (w 0x9a4e9c9391367 0x27d624989ef8682 0x27ee29d824b1425 0x200421788c31065))))))))) (q (q (q (q (q (q (q (q (w 0x1264013841f13f6 0x26cc206836d02e6 0x7aa505c8991122 0x1dec36b895915c2) (w 0x14ec4d44a218f0a 0x274c4b288969353 0x97c4c04a0b9416 0x290e33888989303)) (q (w 0x226c4e98a45912e 0x297e126883a94a3 0x26ca521ca431135 0x9c2530c8010496) (w 0x256427089b1031a 0x18243bc877b0e96 0x284a138c503093a 0x188c3d1882f02a2))) (q (q (w 0xf5c1f1888d08d6 0x15f41388d630c62 0x170c2e089a90ab2 0x225c44885030c12) (w 0x14ec50587e313a6 0x298452889b31002 0x1e8c4b2836c8f47 0x1e8e4e988971366)) (q (w 0x22644b2c67f02e9 0x2a6c5fa88db010e 0x1e8c14b881b04be 0x225c4008a5114c2) (w 0x1e8e50587e313a6 0x22442bf856b1131 0x274c44b87a30532 0x9a3d1ca0b0fc6)))) (q (q (q (w 0x11ac41780370a8a 0x11b4013454586da 0x151452149a982da 0xf5c1f18a6b111a) (w 0x274c44b89b30f46 0x1d823d1ca0b0fc6 0x17042bc837306ea 0x1d863e2859118f2)) (q (w 0x11ba3e2c67f0a42 0xce415a866d0cfe 0x225c4d985910f8a 0x239444c87a313a6) (w 0x1f1644c89d3112e 0x230428b8b431305 0x19440c248c18b22 0x23042b887751367))) (q (q (w 0x1f14254860115ba 0x24e444b48e591ca 0x21a2472c89911ca 0x8c4515486988ce) (w 0x2912505c4cf0b7a 0x24044cd4a2b9272 0xe9c07682869487 0x91c12783390782)) (q (w 0x2916217849481db 0x1cac0e881511485 0x1f141258247049e 0xac4312863311ca) (w 0xda2395ca2b1136 0x1dd449f85bf02ee 0x2d8c61786511202 0x189444b80870b2a))))) (q (q (q (q (w 0x236c3e289391132 0x226c39582b1058a 0x1cac16289651456 0x2264515889b0562) (w 0x225a395c939112e 0x16fa46dc93912ca 0xdc23384871202 0x19fc0b680870b2a)) (q (w 0x226c3e2889911b6 0xb0c49c88971456 0xacc15a895a91b7 0x24060d2824b058a) (w 0x126429684671425 0x1de431883d7105e 0xdd44e7837311f2 0x142c30482c50546))) (q (q (w 0xf5c1984965852a 0x16cc1f88027099e 0x212c23785af0b62 0x259411b8339057a) (w 0x142c0db82950cfe 0x20cc12a89011002 0x28ac44d860111b6 0x1f1444c88e50c12)) (q (w 0x1cac40d8939112e 0x15161fa854487e3 0x269a395c9d3112d 0x6e23e2c72b07e2) (w 0x1f8a40dca2d106e 0xcfc18c48339166 0xc428c433f8636 0x236e49f811c906f)))) (q (q (q (w 0x18c60d83fd11a2 0x2342472c52711a6 0x236241bc8370cfa 0x20dc46648d9834a) (w 0x234a41bc8d311b2 0x24fe46889018cfe 0x236a4b2c1730239 0x18c06588d3080e)) (q (w 0x23440188bc891b7 0x20dc5c548db91b6 0x98413949a791b6 0x226c22188d293a7) (w 0x6e44724a2b91b6 0xff408c8bf701ca 0xe741bc80b11152 0x236c44d8a2b072a))) (q (q (w 0x70c4c2411980c6 0x173c0608bf68387 0x18c4f081fb0a4e 0x1434466850309fe) (w 0x269c4688837117e 0x47424b80868a4f 0x6fc67188e597ee 0x143446681c30a4e)) (q (w 0x22fc4d388d10a06 0x70e03184ff106e 0x1034293c9a7127d 0x28ae33f88d0930b) (w 0x21e407584970295 0x14ec1b6831c81d7 0x125e53d88d28297 0x52c43cc9a711a2)))))) (q (q (q (q (q (w 0x46416b89850a4e 0x26dc260411980c6 0x26dc2b588d2936f 0x20dc45f814b05ae) (w 0x21e448081c300c6 0x23ac4c289a711a2 0x23ca08cc1190e3a 0x70e61b82f1065a)) (q (w 0xd44fb825f01d5 0xc6c17c81c3000e 0x21e429d814b06da 0xf5c1ed83e51152) (w 0x226c41b80630232 0xd64d388d111b6 0x14ec0a5836d0385 0x236c41b88790a4e))) (q (q (w 0xd42f485d9160e 0x2fdc0dc411980c6 0x13c44f081fb04da 0x236c08c852912aa) (w 0x17642f48b07106e 0xd64c28063006a 0x156423086450ca5 0x92c47487a71152)) (q (w 0x244c3188a7b0a06 0x12dc1c9882b052e 0x31ac31b41198886 0x7520a5c0310bfa) (w 0x14ec53d41c3844e 0x15f442685c085e3 0x19f4466824b04e2 0x52c46882f10ad6)))) (q (q (q (w 0x23ba138c8d303ae 0xd43f983931796 0x202178c8e7096e 0x2334178850304e2) (w 0xa5c64288d30cfa 0x1fcc0eb814b11a2 0x2f2a138c82b006a 0x23a43c888a90e36)) (q (w 0x18c453d85030232 0x1c9435c877b0cfe 0x2344642829704e2 0x75c25b88d30296) (w 0xd43f983931056 0x42c5f6827a8233 0x171c5f488d1052e 0x1245ea8a091152))) (q (q (w 0x353422186470ab2 0x92c46981ad1416 0x95405d852f18f6 0xd43f986011086) (w 0x125c35c86e1034a 0x6aa0a5c90911a2 0x92c4698a0b0ab2 0x1e3424b852f18f6)) (q (w 0x2424468814b11ce 0x22fc30080bb034a 0x20ac08c80350fe6 0x52e01886ac8233) (w 0x4641eb83e911a2 0x226a08cc0350fe6 0x22a20d5c1191162 0xf5c1f183af070a))))) (q (q (q (q (w 0x26a40dd895a84e3 0x233429d836d17e6 0xfac1f188a90cfa 0x9b401a87f307ae) (w 0xbc606280cd0e5e 0x12e432982d71759 0x18c43bd89590f1a 0x11862b58503093a)) (q (w 0x1a7c13e8bed0209 0x1de43c280d911f2 0x140c23086311152 0x9543018787117e) (w 0x9ac05888430c8e 0xd43f9829705e2 0x6ac4688c851056 0x334397815d0496))) (q (q (w 0xbc608c889b018a 0x2344178867f07fd 0x29ec08c889b0356 0x2342178c1ab11a2) (w 0x27ea230c1ab14f6 0xfac138836d088e 0xeba138c7f307ae 0x194c217852787fe)) (q (w 0x2284323877b0f1a 0x210c30182f10cfe 0x6ac46881191136 0x228430185268bb3) (w 0x19160d28a5a8a4f 0xffc38ec36d1425 0x18c427f8527088e 0xa5c642867f0bb2)))) (q (q (q (w 0x9c4125882b0fe6 0x6ac46882f108c2 0xd408c889b0c06 0x31ec2978a0a8357) (w 0x15642b588bf034a 0x180c230824b0356 0x46646981191136 0x233451585fd17a1)) (q (w 0x22da0d5c6810232 0x180c4d4827104da 0xf8c44d836d1152 0xd43f983d707d2) (w 0x2f5444d42718232 0x18ac2bc88a90f1e 0x31ec136826f0bce 0x2140e088b70512))) (q (q (w 0x15642a484d90a72 0x28341b687a70b82 0x97c01a87f30a76 0x21d2178c24b0232) (w 0x9c417844618c56 0x6ac323867d119a 0x25d45ea42719086 0x22c439583d71152)) (q (w 0x17f449683f70c6e 0x6ac13888d10062 0x46401a87f30c8e 0x242a01ac8d31086) (w 0x466301800f07fe 0x10a0d5c53512e5 0x902021c5f504c6 0x6645524241809a))))))) (q (q (q (q (q (q (w 0xb7468484bc84e3 0x1c0c03d40bf817e 0x36406b84dd07e6 0xbc62c485a880f7) (w 0x1ba25ec26318cd 0x149e04f85c3069e 0xca22c4c3d70e0d 0xb12194c0c5019a)) (q (w 0x101c08e45d982e6 0x9dc1df470780c6 0x145c40542778baa 0x12a4267451d8a3a) (w 0x69e0d389ca8bab 0x220a395c4070f35 0xdb42dd48378486 0x21d62068a74909b))) (q (q (w 0x126243cc73d0929 0x236e1ff88b186da 0x14ca475c36d0929 0xb4a477c4b1037e) (w 0x124a480c38905d2 0xdbc0134909881a 0xdbc043491382e2 0x256e1c482d292ab)) (q (w 0x5ae0b8816b010d 0xfb41c2862312fd 0x44402e8a3c92eb 0x19e4466498583ea) (w 0x19ec46849a79192 0x269e4d389b78d06 0x125a4e5c25f0d95 0x19cc46744978cee)))) (q (q (q (w 0x125e24b88d113c3 0x97c44382b11391 0x27de33a88ce910f 0x2342088c8370221) (w 0x221c4db483793ee 0x272404349b79326 0x28ba4e4c0e7050a 0x26144fdc1b9057a)) (q (w 0x26140e089c8930b 0xaf441d89a6930b 0x92c6b8483b874e 0x26dc4c9883b058a) (w 0x20ee1478111110e 0x221e031840d0235 0x44608889851076 0x126241dc6751179))) (q (q (w 0x220c08a4985950e 0x247c67949a792ba 0x33524e4c1d70222 0x2f2428c841105f6) (w 0xa3c03180030a7a 0x14664e4861f0222 0x30e07180c3134d 0x47229ec19d0221)) (q (w 0x44230fc1730806 0x38c65c49c98346 0x26dc0888173110e 0x332a4dbc53b112a) (w 0x26224dbc9b7080e 0x1645fc84cb0372 0x30c46e8883080e 0x166147894b05f6))))) (q (q (q (q (w 0x28ba061c26d134d 0x27ec4c4494b855e 0x1dc24d3c11102fe 0x269c02c89c9123e) (w 0x30c0884059936e 0x30c14282c48187 0x4440e081ed1106 0x1cdc1e48cfa8187)) (q (w 0x1cfa0f6c1d7199e 0x15ac3238443142e 0x7b43a0893d19f2 0x333c39b8d55093a) (w 0x75c4e4874f06f2 0xa3c3048111031a 0x247c061851900b2 0xe03180030a7a))) (q (q (w 0x2d4202cc40f0c71 0xd2c61540c38c06 0x174c2e5829e8223 0x49409086fe83db) (w 0x105c37a8bd6850b 0x5c44c2428f867a 0xa2c1e085e28793 0xbcc6804417850e)) (q (w 0x32340b881f30236 0x27e44af453d810e 0x20323a7c4ff0a16 0x6e451145198a32) (w 0x18cc3b8c2af074e 0x20342f181c50a52 0x30e68e80c2923f 0x233c49ec6731191)))) (q (q (q (w 0x233c125893c930b 0xabc0aa8a3a934f 0x6e4121824b1612 0x269e40689a711a2) (w 0x20340fb853b1309 0x261658788d1134e 0x233c22186491861 0xf7461949b7907e)) (q (w 0xde405d89b69393 0x234428c87ef07ba 0x22940d288bb161e 0x20344c28cf312c2) (w 0x10bc21f811892c3 0xffa08cc8cf0712 0x12fc16b83b10cea 0x46432987910e8a))) (q (q (w 0x20fc46786490ad6 0x225c3018d1d0712 0x67445d849d12c2 0x26140c681a519e6) (w 0x203448f8b0f11a2 0x170c2a484d88233 0x354414544bf8b82 0x17d42f38389070a)) (q (w 0x1ad61b886b492c3 0xb124c2ca5f074d 0xfbc17d49b792ce 0x14d40fe49fb863a) (w 0x70434089b69417 0xac446789a70232 0x1a044644a23901a 0x2322517c8cf1457)))))) (q (q (q (q (q (w 0x33cc45b4a3d9446 0x28f403e880d133a 0x1e3c4ef4a438562 0x2b1c1f08bd5112e) (w 0x22ec2b58a43114a 0x19043288d4d10ce 0x19ac04985db0bda 0x1f451e8a9b18e6)) (q (w 0x265c31285190fde 0x4640e089b704be 0x203415888cf134e 0x21c0a482c4947b) (w 0x4640e0825f132e 0x290e40682b1134e 0x24c6a68d5b13bd 0x11dc51188c91536))) (q (q (w 0x4640e082b1136e 0x28f403e880d134e 0x353445d40939486 0x20fc05d8a2f0016) (w 0x225c4db83e70f96 0x13fc15888cf0186 0x2f14679805518ae 0xac45218093133a)) (q (w 0x269c48f85190fde 0x4640de81c1035a 0x22dc464400b901a 0x2c33a88d080ab) (w 0x23dc1d34093919e 0x19cc2ac82c51192 0xf744e48bd51176 0x233c32180c3112e)))) (q (q (q (w 0x19cc02a40c391a2 0x2294230807d11a2 0x233c12f89670186 0x6f44d385190fde) (w 0x4640e080930016 0xdcc2934055901a 0x19cc16288c9074e 0x7bc0f881a3119e)) (q (w 0x2344049896700aa 0x269c08c81c10016 0x95442a400b901a 0x24e034806700ab) (w 0x26dc1ba86651289 0x194a061c59512ce 0x1e4415082130262 0x1d243a286ed0db6))) (q (q (w 0x46632384bb0e82 0x234a0dec4030e29 0x146633b81f18f12 0x3302293c40b13c9) (w 0xdb41ff832f05f6 0x215625681aa8e2b 0x14ca477c52911dd 0x23de0e584b10a42)) (q (w 0x1f32480c9010759 0x1f2413980cb1406 0xe242f3860304be 0xfb45d547c9870a) (w 0x6b454e81c48f9b 0x1be632786f8923f 0x26da4d3c9670929 0x14a43b849e58372))))) (q (q (q (q (w 0x2a2c2954771838a 0xce2295c3850c56 0x4724c0c5d91302 0x1fc02f853d120e) (w 0x2602483c379081a 0x142c48b49818562 0x142c48d89178c1a 0x8dc0f4491b8c1a)) (q (w 0x6400f81e69447 0x135428b85768033 0x25aa00fc4a909a6 0x282a51ec503173a) (w 0xdb40134a0b80c6 0x1c1e06587069487 0x42a528c1a50e85 0xb7e16f8021003a))) (q (q (w 0x1dda2a0c5430a81 0xfb41d7454387fe 0x21f446d4777870a 0x1264237895490fb) (w 0x260a52fc9670926 0xec2530c2e70a36 0xba630182e9019a 0x2392535c4490755)) (q (w 0x1242472c0cb00be 0x9dc13f449196ea 0x9de57688f90e46 0x29b61c4838501f5) (w 0xdd24b2c40d12c9 0xfd42358925105e 0x10c621887fc94e3 0x1ee253ac00b104d)))) (q (q (q (w 0x13da3dcc6d712b2 0x67c42a4a7d8a92 0xc862858320833f 0x1ff210ec2210439) (w 0xdee1ca837d06f6 0x2a162af856d0de9 0x137248ac3ed1229 0x2212543c68f01ba)) (q (w 0x14843fd45fb8bf6 0x13044d882d70ff7 0xdb43fd488586da 0x2a2e1ec83948ff7) (w 0x137251bc82f146d 0x8a43344a8f8e06 0x6e254ac5950b82 0x11bc4f24a9b88de))) (q (q (w 0x235c2a484f293cb 0xbbe25482ee953b 0x19aa552c16b004d 0x157254dc9b71536) (w 0xdb43dd455d8946 0x202c33e880e8f77 0xc52557c80d1553 0xd161a28aad09ce)) (q (w 0x8ba273c98903a9 0x18545f5422f9326 0x2ace25882d4955b 0x22fa55bc9e71669) (w 0x13da55dc8a90c5a 0x227c4af82f90b22 0x13ea55bc4ff156e 0x2afe45d84fb89fe)))))))) (q (q (q (q (q (q (w 0x612566c4ff1241 0x2b464fc8acf8bd6 0x6b427f850f1192 0x13ee27d81b7157e) (w 0x2802535ca6b10cd 0x1a044674abf99da 0x6dc4f38a2e95b3 0x219a517c1ad09f6)) (q (w 0xffc2a18a5f0696 0x2b0a56dc5ff14c2 0x2b6c44b83dd0176 0x77c0ee80d9145e) (w 0x16742cb84f905e6 0x13fc31084a909ea 0x12dc0db87af0c2e 0x28da517c1ad09f6))) (q (q (w 0x323251bc65108ce 0xd14561c02708de 0x297c51b886706ca 0x220c2cb8621081a) (w 0x28bc3f78ad90b3a 0x12a427a89e71192 0x13fc31081ad09f6 0xcac2bb4345836e)) (q (w 0x2400882d093cf 0x17e45664a2f8026 0xc721a2c4fb068a 0x5ac17283651586) (w 0xdb443744fb881a 0x219c6828adc9587 0x12dc27f88c91586 0x169424b4ac38952)))) (q (q (q (w 0x27dc1a281b71586 0x852561c34511a2 0x1bb436d8acd8126 0x145256dc78b0f2e) (w 0x1c362b786990e1a 0x266a570c345106d 0x32c65888971116 0x2b8e20681169117)) (q (w 0x3643f781731116 0x18b4452488b81a2 0x2174049488b9116 0x1c3410a4af18552) (w 0x1bbc4d5820515e2 0x1b6444589a50dc2 0x77427f81ad007a 0x12dc42e81db03b2))) (q (q (w 0x190c5618415036e 0x95457085a5119e 0x1b661a288d10552 0x23e44d286431115) (w 0x77427f81ad0db2 0x234457088cf036e 0x2c405746d9868a 0x334c0128263071e)) (q (w 0x260c2ea869305ae 0x2bc410a8559064a 0x180414f811f0146 0x1bb436d89a501a2) (w 0x1b643c5879711f2 0x6bc01e82550552 0x76c0ec81dd09fe 0x10540db885d03be))))) (q (q (q (q (w 0x234446786431586 0x11a419c4025868a 0x28e39e85c3092a 0x2322012c025107d) (w 0xd1401280af892e 0x291c43b8a7e804b 0x47e25885f107de 0x1056321856b0ca5)) (q (w 0xaa4467856b15b6 0x76c0ec803d107e 0x22ec1a288d110ba 0x219a0ecc42f004a) (w 0x19d443e46d98b16 0x1c3632189c9112e 0x14cc08f867511d1 0x47e45d870d114a))) (q (q (w 0x19d4386c36d0e71 0x2344467811f0fde 0x22ec28788c903b2 0x6dc27f8345004a) (w 0xaa432e4025835a 0x3641ee8106823f 0x9430d8a6883b3 0x229a012c4ff036e)) (q (w 0x13fc25485330ce2 0x6b42888ab71576 0xd160db80250a26 0x144c55b86711575) (w 0x6b40db80250a22 0x942888345117a 0x1c3420f8026868b 0xdb4206873d10ef)))) (q (q (q (w 0x2b9c56e8b0510fb 0x234c33c836d10de 0x9428884a90fe2 0x12a40d684ff13f2) (w 0x2ec0ec488b836e 0x11543b9872d0d3e 0x7624d5c89911d6 0x10bc05d8cef0e32)) (q (w 0xdb444c873d1356 0x7744698679065e 0x27e41a2802503be 0x6dc25481ad09fe) (w 0x9428988cb1116 0xbdc5f087008e33 0x1c8c34f8a3303b2 0x16243bc878501b2))) (q (q (w 0x21b423d889b0fe6 0x6bc01e827510ca 0x9430681df03ba 0x6b44fc8719068a) (w 0x6dc27f832f0952 0x943388718807b 0x19fc1b6873d007a 0x6dc27f8719004a)) (q (w 0x19fc1ff8a5e807b 0x13d42cb859d1a96 0x77625488450c42 0x23340efc679065d) (w 0x33dc26941dd83ba 0x180451b8b4905fe 0x13ec5e587ec85ff 0x188425482ff15fa)))))) (q (q (q (q (q (w 0x1f541a1892a85ff 0x180417f865f18c2 0x259c2cb872511ce 0x28dc57e42ff8b3a) (w 0x21fc3f684fb081a 0x16742cb862105fe 0x188427c84f50cfe 0x2254254860d14f2)) (q (w 0x6dc27f871903ba 0xd14289803d035a 0x6b4568403d804a 0xf44af84ff036e) (w 0x19c445e41dd804a 0x7741a1c8bf05ff 0x960128511007a 0x59e35486c702cd))) (q (q (w 0x7762c282010a8d 0x25f2100c36d1549 0x17c18e43458c12 0x11ac41744fb86e2) (w 0xffc3cd454787ea 0x162634183f48b0b 0x197e0d4851b13ad 0xbea363c52111d9)) (q (w 0x326a38cc31d07ea 0x1dc23cdc601034a 0x148439e4771930a 0xbe446b473d86da) (w 0x235e14a891a9117 0x1fc4455c8ab19b1 0x2a0c38a87e29237 0x151433887f29257)))) (q (q (q (w 0x246c3f487f11256 0x25f633e87ec9257 0x1fc433f87f11256 0x261633f87f09257) (w 0x1fb416b855908a5 0x110c33e83950ca6 0x172c24d87e90c02 0x1dec3c688e70ba2)) (q (w 0x183428582950c62 0x3484296897c88a7 0x261422987e307fe 0x1de43a584e505e6) (w 0x1fa4495863111ae 0x75c30687f11236 0x114e0db850b052a 0x227a48dc52d1a41))) (q (q (w 0x24ae31883e30a8a 0x160a4bec01b1701 0x227c492862308d6 0xa8c06880d905e6) (w 0x1d2c63f827f09ca 0x22fc495877911f2 0x18342e9849d1172 0x160e0db850b052a)) (q (w 0x79a495c92b1171 0x227449549ab81fe 0x1d343a587790852 0x19c433f8583122e) (w 0x142c14a860d0cfa 0x15146308a708b07 0x160c229489d8892 0x1de43068d6c8b07))))) (q (q (q (w 0x2db445e492b8e96 0x645554a47852a 0x1c04384868b0d2a 0x2a9666c88bc94ff) (w 0x358c3bc8aab8e96 0x2ade28582950c1a 0x142c14a860d0c61 0x2aae2c18aaa9577)) (q (w 0x270425c858f14dd 0x180c5d54ac385ae 0x11944b383391586 0xf5c46d848f08da) (w 0x214c4204ac386da 0x2c1430e88d315a3 0x232c56184470892 0x142c14a81b7093a))) (q (w 0x229c66c87530dd2 0x2aec1f188bd0e82 0x160c2298a47156e 0x2043e28aab0ef2) (w 0xa543068aab0ef2 0x2c1c4530a16 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,12282306713),(4,128657491853445),(5,136351723749416),(6,940937193163728710173769506836),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(12,89464347826474012186419205),(13,89464347826477860678582277),(15,73753109104155353735790694),(17,732891937874158013240905506821),(18,57728051781671),(19,999917878492004448),(22,529893349174646373061598748805),(24,16712130686),(25,73753035317191151377883269),(26,17047036030),(27,140203907596463),(28,31060032041904160473561124407502513469175244161040),(30,1031382042719625255),(32,115460643593078191449555006),(33,74356907868122320521814168),(34,1085476375002161297),(35,1085485721991299168),(39,1188963496839159812),(40,1188972292932182020),(41,7969952794534355280005),(42,6368991072266166685358398306828292),(43,8560320671284265689221),(44,1121531563521286240),(50,756688309946753156),(57,27038940019215878157921162376815636148890854637574),(58,77077876405966375841243239),(59,8458368988678972271509316188151828),(60,311994743918519630106273644550),(61,32702415020820245889904151481413022556878094254084),(64,113643491687322916472946713),(65,972895729294188640),(67,11678236816),(69,49183890307789213739101065177066668049),(71,693273020434100502167801700360),(72,1107986124788408467),(73,777464730501241050458788831238),(76,68623870035980549999484169862271877145),(81,596758434119190718152421720160),(82,130869245464505973024653331),(84,9224371956933029175443),(87,139654621692024),(90,12544200349672429264915),(95,881516070503235680685217095685),(97,9408924976508204089440),(105,1098995419013480601),(111,3173083200348500451344),(112,66195256380948201331654803),(117,9076766458802244624520),(118,72844532937341889567416423),(119,9076897086833958805682),(122,819742003801809042),(123,963857191877664914),(124,963870386419859607),(125,963870386419851410),(134,7969961811080532664456),(136,8744810654761798516822),(140,2535568626940742438801234924486692),(143,945824577910340333719836385335),(158,824241753258901528),(159,20937876472523666272633333717880201241),(162,1062181873367994655061034917910),(165,16711876734),(166,75566940622994007532011682),(167,1085464278562275481),(168,1148553159607959696),(169,990910679573102745),(174,132502493880422),(176,1085493419446018212),(178,16711360614),(179,29015916919841163460083718),(181,95668317397088),(182,10805829728),(184,88520954880096),(185,10805780576),(186,10805715040),(187,725166411626971233),(189,596757225082668093041615356000),(190,7951590965366732203787685978251299),(192,1148547663123488870),(193,1112507869512106132),(194,140204511731814),(195,75566940623001156505100451),(207,125908376952995),(211,1099004218327769221),(213,1031448573777354916),(217,31060032041904160473561124407502513475222893699092),(220,11879653534),(222,959350843336982624),(223,92919941062758),(225,819752450168995943),(226,100616656707686),(228,96218475946086),(229,100616522457190),(230,100617059360870),(231,819750800968704162),(232,783718705347706983),(233,819750800968704103),(234,819750800901554279),(236,693272719272588296476063596552),(238,126941712551537639015858223),(239,1031441421180018790),(246,1414184712981143578),(248,1693493106324742185),(249,7969885260330617077856),(256,8892330561404214124640),(260,819752450236145826),(270,108203214755541699262930991),(271,89464606297072073175277604),(273,124825649438162294101368870),(278,84628054252212832893607956),(279,2039977),(288,732894659248524227467725185041),(290,8449568165190620586116),(292,131953274978463),(299,14499438109751106387972),(300,93696104703966974746763283),(308,84628054252205135909535761),(312,732891939054749630109824786437),(315,4605268599770385954129057959335842446661853206),(316,11437260579666835849238),(320,107599010140682712871411717),(322,262466260354309251631188934662),(323,104465886920854),(326,1148550411969994854),(327,462804956503583053925042784675061964193812),(352,136905774571633),(355,4605269960899894192796785007392835296508821508),(357,7261360160768445546259188925120516),(358,132503903142046),(359,108312768168068),(360,109412279795844),(361,116009349562500),(362,124805442584708),(367,6572193984604608457150586564116505),(368,1459221259950268420),(369,7969952820926124130400),(372,118761551708293),(374,1053968221517553861),(375,5152341179580183173386633358114918),(376,500956458844291995273170048441107347800110),(378,21878194247),(379,21878325319),(380,14430036070),(381,14362927207),(383,125352849383524),(399,93696437038120666986373161),(400,38387859348749458099068969),(401,5030646705635671413984887353311334),(402,1837537374759501890),(403,93695551328666912121233430),(404,117111747002517),(407,125908376404064),(408,3346897201759181679724271046565926),(409,120407396073604),(410,129203489095812),(412,16174686366),(414,12544182333624451440660),(415,1044953874564694152),(417,139653278539876),(418,13208413752811003355206),(420,125358554259597),(425,421969742433686649593598532539770254524420),(426,299612924972964776347204526100),(427,9003074083391570288809),(428,8892321554207039815776),(429,3813588059175486950821527250347799596257820676),(430,968374537145229449),(431,122610379292876),(432,1031445275444158612),(434,14027432032),(436,132505178579040),(437,114912723607648),(438,16174948448),(439,14026940512),(441,132505178087520),(442,17114325136),(445,462801633149620047120851225673417487335428),(449,14647120165776485146642),(456,981902380739747986),(460,89464680084048367610806280),(464,134151761322132),(467,12819292304),(468,609123930057148857516322734183),(470,990910679573102740),(473,15385147566806721536020),(474,9002984002600916377748),(478,17114800341),(480,783718705347731559),(483,47189459995473967980527260616219557894),(484,65289668897451092026204256),(486,999917878962077846),(489,1024058),(502,119311441764448),(504,16174973012),(505,163424709612943488351884935172),(506,14564384864),(507,136905573982304),(508,119311441272928),(511,14564368480),(512,136903762026592),(513,119311307055200),(517,16711884896),(518,14563876960),(519,136903761535072),(521,9150562459341049495649),(522,1711437685778587740),(523,57430728741762265953640598),(525,132507124932813),(526,124826092304153396034289690),(532,13873095526462532165657),(533,1860043274912604195),(536,3791270979592454923379585587350416290236907524),(537,12544348970109601751060),(540,102762421346443917250895892),(544,12544240882069076066381),(547,121510733455456),(548,121510330736736),(549,995415378645057633),(550,14832795745),(551,121510666272865),(553,45943645752874333901234200),(555,2150175607069896720337866078683142),(556,19608344260406571403088364355438559254),(557,604187585586018543077418508493),(559,12913153249393756520478),(560,968374537145360528),(561,12913288357382577635358),(562,122610245099616),(563,140202699612256),(564,122610244640864),(565,140202699579488),(566,122609976205408),(567,140202699120736),(571,1004422578033639521),(572,1144036915530088606),(573,113648398809488996678180905),(575,122610379333728),(576,122610379268192),(577,122610378874976),(578,122610110439520),(579,122609573568608),(580,121510599204960),(581,9372063017956088922215),(582,121510061940832),(583,999920078052524128),(584,381130873798182412903419017594761765920788),(585,999920078052130912),(586,999920077515260000),(587,139654621692017),(588,990910679237263456),(595,37726371519691933470824745679074433960165406457860),(596,15369789542),(599,15772442726),(600,15235047526),(602,1053967672365301863),(606,9224480056518695903379),(607,76775681921121956176199783),(612,1098976176955883653),(613,8560262116790984835204),(616,16712081504),(619,968378385771675814),(620,1144045712696664167),(622,1783450743219552262),(623,70126147114808786574688352),(627,574459190847246546381508247655),(628,131407277252710),(629,131406874599526),(630,135805726416998),(631,131404995551334),(632,135803042062438),(633,9076870068534930620518),(634,9076870068534930358374),(635,1071984267951915110),(636,9076843043636752203878),(637,8892375597401964224657),(638,9076870065234516426854),(651,132506789388390),(652,1693493105989132329),(653,15638241382),(654,1049464614775734312),(655,1031443076219175060),(656,16175145062),(657,132506788896870),(658,16712015974),(659,136905573056608),(660,15637749862),(661,4949442798375600840768149733523604),(665,1044959372793659494),(668,1144045712696524903),(670,465542171079513143954078691128558647697493),(672,15237542090670196015154),(673,125908779966560),(674,140203907539040),(675,140202162135136),(683,12544457075194570924117),(685,7971868421699069449160649796501540),(686,1891573973084069947),(690,93696104717478324525588505),(698,16108069092),(701,1053967672365326439),(703,36573991003988746660413481),(705,68914380073228305625964585),(706,1031445275242807392),(707,13503584177088541573166),(708,119311441010801),(709,132507192090726),(712,140203907735654),(713,132507191599206),(715,140203773485158),(716,131407411535974),(718,140203772993638),(719,1080995317913337959),(720,1144046262788374702),(721,1080989263015518311),(723,1121524408642084889),(740,2793769),(742,12544339963460102823956),(743,132503030800542),(746,9003074085041038721126),(747,2474746155116483213256017660117027),(748,104465417052256),(753,16577388646),(765,136905708183648),(770,76772693192752559991742560),(777,136353804116071),(781,16712130662),(783,959350843202666592),(784,17114783846),(787,16577650790),(788,972895731106103398),(790,125908511146086),(793,135252682399910),(794,16711852134),(797,136905708339413),(798,16712007896),(799,16712007833),(802,9003096604688644874409),(806,124834135071056535090585620),(812,103367843441905417717211161),(815,1099004218327474278),(822,140203706269886),(823,62870636635070971071570060),(835,25390246427773483714920452),(836,140204578537530),(837,14499438098204019703812),(838,119988322720105807885680644),(839,14647012050793696116740),(840,129659803073003585993244677),(841,15089733908562725355524),(842,1841997538375368710),(843,3481897),(844,1783483732595408962),(845,3514709),(846,462800636147486130590527714933782005989380),(847,3547417),(849,126033542186047456325828627),(850,1765436344710070278),(851,15237393443291700338707),(852,1805968741356404742),(853,125905424031891),(854,16712122584),(855,124825206662251983023669283),(856,1108003716101988454),(857,124826092376219787239112746),(858,1085460429667442828),(859,16712007893),(861,2924825),(862,3514649),(863,4612235514213554683945),(864,84628386433234242466406425),(865,3547421),(866,15385134061506068627506),(867,1085498367248359526),(868,15532708014095745040434),(869,824256598612508774),(870,15790962431127678763058),(873,10957910980216551571512),(874,9150666049826107293801),(875,3547433),(876,74962293223230708235829350),(877,3547437),(878,3481959),(879,19607897928538539447156311339269521416),(881,3449143),(884,3547447),(886,3383611),(887,3416379),(890,1769972933713297474),(891,3187015),(892,140203907702967),(893,3252549),(894,11990680904179520684036),(895,262470491963644309505084358662),(897,3252551),(898,9224471039422762508390),(899,117109331067033),(901,124825317383255969558241315),(902,132505916350560),(903,51509978324425546537373823031492870148),(904,77078245471463234409357414),(905,3481969),(906,1085493418640711776),(908,70125372279507242420330592),(909,3449173),(910,72846340916446987921260640),(911,465526384590318603467602988161275751612420),(913,3383639),(915,3449175),(916,14610105065593773359110),(917,1031445275242807449),(919,1144003375592931454),(923,1026909785281298532),(924,120960238952544),(925,3514721),(926,132501956509792),(927,15237560108916392214578),(929,125908376911974),(930,3449189),(931,1085497266528452719),(933,3383655),(935,77077433733635004814925865),(936,32039744327097051387052036),(939,968374537145401488),(940,1116981777828708472),(941,8117540287063797284996),(944,77077913376036607578914912),(945,5152336226913036505730888070316128),(946,3023189),(947,89070240825468),(948,72846340911942288244785248),(949,930967483902535827544567259161),(950,16712130759),(951,74357719574409954863661158),(952,1144046809322545321),(953,12617996332616766644249),(954,1053962173800874068),(955,9003002018100078084192),(958,3449209),(959,8707894651364685938852),(963,1031443076219289769),(964,13873095527012557070377),(966,3416445),(967,9003078578194030895252),(972,3383679),(973,1044961022799618217),(977,125358553489492),(979,1085497264380911712),(980,1148547113166618726),(981,1148555360107487334),(982,8892123365033620152460),(983,9150332724075624693846),(984,6288113992057980560283909306638361),(985,77078024070012401092280498),(986,999920078052008032),(988,39556538100518852147676734809331839536603643322404),(989,9408924963861202993248),(990,1071984266945257574),(992,1085498364362252390),(993,89464680084048367610699781),(994,1736788),(996,1126017018992451753),(998,9003002018100078477408),(1000,1099008066819752038),(1002,1099008066820087910),(1006,3991987215448883082575401922032945063151058948),(1007,30529029805961730265759748),(1008,9003056068993060020293),(1011,125906363687014),(1013,117108324352147),(1021,1085485720850448480),(1022,262470491963644302907209203716),(1023,756693258285949060),(1026,8892330561406831796320),(1028,1085497267938148565),(1034,5071211541164764744863114568425574),(1035,262470491963644306756775067654),(1036,107598567396306946577735716),(1037,631421964218652825692427575392),(1039,20771236197689596407122685676897861638),(1041,113945870671143168243367972),(1046,72846340925453087462858848),(1047,122060287385696),(1048,16712081624),(1049,7896161310239695249492),(1051,139654620708961),(1053,125352849211489),(1055,983098),(1058,1062977070778040533),(1059,1130524467246309524),(1061,1148550412103983200),(1062,1085498367919587424),(1063,972895729294139494),(1065,11437553315291949621286),(1066,1031441423998943395),(1067,136905707692128),(1069,2576083914944398493133443833167880),(1071,8634071639123921993782),(1073,1463728159052103746),(1075,1117021365079736440),(1076,9408965510004562772064),(1077,125908847091925),(1078,76775681907580916361642080),(1079,8892389116999154401382),(1080,140200551587977),(1081,8560262144832692600965),(1082,761196308224704608),(1083,72845861278577572019642464),(1084,72846340920951686522781792),(1085,73752850809213623079706787),(1086,8892375599048345567328),(1087,6937178355816141729410347478474777),(1088,4612109404626821242905),(1089,11678261401),(1090,7221134570983157627015819827085348),(1091,761196308224720992),(1092,136905573965950),(1093,628947897750370604594906194022),(1095,1148514672741392521),(1097,792726454291169289),(1102,9408834891321315295328),(1104,117112149713044),(1109,4612181471018025934889),(1110,299612925378793133324431073305),(1111,968378384831946848),(1112,1085488470972170336),(1113,7896161293195117494297),(1114,10478164997470484111379),(1115,1085468126852972702),(1120,9408938488407940440166),(1121,4612149944720518766633),(1122,132506923491430),(1123,8449577159745693040742),(1130,855784545454309478),(1131,36574064790963392231170089),(1132,132506520461465),(1133,1085488470770843744),(1134,1044935730609332360),(1135,2535603294400404397170350321500216),(1136,15772393684),(1137,1067478470845169868),(1138,972894629178581137),(1139,3416405),(1140,8892357582454772252768),(1141,1085489570752233568),(1142,1071984269831364710),(1143,118208842719334),(1144,136905708437606),(1145,76775681939150651088568423),(1146,125355601207443),(1147,1085485719978532966),(1148,3383607),(1149,2941285),(1150,4058770141607484645417),(1151,3088695),(1152,8117540287063864393876),(1153,136905708183705),(1154,16711491686),(1155,465562773383241448825939010283629353558101),(1156,999920074293977184),(1157,9003002018649834406050),(1158,7261870194180952373614738944606230),(1159,402934868776915099712931983710390831095846),(1160,3300857417943134081378073508734458286546690086),(1161,999917874800894048),(1162,9076798001594171441248),(1163,108203325463027739284398121),(1164,9076798002144061595798),(1165,72846230213461797540003992),(1166,135252682399894),(1167,886420382720331309042683936869),(1168,140204444647656),(1169,963870936511217766),(1170,1148555358362910816),(1171,999913477223743577),(1172,93997819650032720083730440),(1173,108505556890900999902257177),(1174,136905573990583),(1175,1085498367650955433),(1176,125905424138393),(1177,119307280253014),(1178,16442687572),(1179,117108257243272),(1180,136905372631124),(1181,756693258352721960),(1182,1117024657507065976),(1183,139654620758113),(1184,1080989266169634919),(1185,604187585659791991528058142822),(1186,8892330561403274535008),(1187,13909259411126936551492),(1188,2454463747326441790830877889462292),(1189,100616455315609),(1190,12544330959009425686548),(1191,9408839395470833500310),(1192,968381683366830182),(1193,12544177830023884120084),(1194,114910643339360),(1195,9003002020299303198868),(1196,3416421),(1197,117112149655684),(1198,100617059377302),(1199,1080989263015518249),(1200,7859263339387531042968),(1201,36573843380488864300204052),(1202,84122572750944),(1203,11678261344),(1204,1022571721747150178252203802646),(1205,13134626772667739963428),(1206,999920077985415264),(1207,9003074083387744747622),(1208,995415928669397094),(1209,1044961022799683748),(1210,1148536116775272544),(1211,16711876791),(1212,9002984002600916123795),(1213,1044943977483362406),(1214,3300651861137812504542803888721575920288284678),(1215,77078097771412606093410400),(1216,1148550408412799072),(1217,9003074085041038983270),(1218,83571004678168),(1219,108312969625746),(1220,1044931881915932808),(1221,761198507919089766),(1222,1148550411298848870),(1223,74960411403094023478378598),(1224,121510666338501),(1225,16711491737),(1226,9261373532570816012438),(1227,140200014921878),(1228,1099004215442088084),(1229,129757943210147),(1230,118210252169363),(1231,968391030155190374),(1232,8560149534498828394632),(1233,262466260354309245034119086084),(1234,11437553315291949621270),(1235,999920077515374688),(1236,972895730971959392),(1237,6003850761109731511015797864734743),(1238,103367511432038939215175702),(1239,104464947347614),(1240,13134626775416653520932),(1241,140203907571814),(1242,16712007776),(1243,104465417224288),(1244,9003096604688644874436),(1245,1022565072027804383796517068825),(1246,3121463),(1247,9408663734190483832934),(1248,128657491927237),(1249,16711491680),(1250,74961370777921386825318502),(1251,73752924596188818204934349),(1252,4612235513113103474713),(1253,100615582777446),(1254,732891636823294734149783724068),(1255,93695551328666912121307177),(1256,609136625364764877852272533606),(1257,134151425777812),(1258,126035128867289459990429732),(1259,9003056068993060470917),(1260,93696104717478324525719593),(1261,855784546461098086),(1262,1107989974220087459),(1263,1085497264380911761),(1264,136347965653105),(1265,1067478471247413351),(1266,9408843884774057910368),(1267,131957302051035),(1268,125908242702482),(1269,106393699810843989130215456),(1270,7221379649562506678158901750562836),(1271,8191349783005704224864),(1272,972894628239057046),(1273,267426182051991750787713015844),(1274,999917878290677856),(1275,136347965653089),(1276,9408924972660584398950),(1277,70125556787482029456425063),(1278,1031443076219461734),(1279,11474419814280419016760),(1280,93694961032856553415655449),(1281,9076761955202013356184),(1282,89467041551042968243478536),(1283,131956697071725),(1284,309521886043754414385807376404),(1285,1031421083033829529),(1286,132503433453670),(1287,93696436884974090198638617),(1288,102763306790159455309414420),(1289,72846340916446987921522864),(1290,8560262136585549848729),(1291,37782916828106975730884644),(1292,1130507972357013670),(1293,972894630655066260),(1294,1112510068736827588),(1295,9408938485107660308582),(1296,513181702691892848882239763234423254097956),(1297,89467041267289802433413128),(1298,124826203092707527279206455),(1299,9076622335366153789543),(1300,75566866754954021060403378),(1301,1117024657372807265),(1302,1080995317913362535),(1303,128657491853511),(1304,131956697178221),(1305,103367511405016791560798230),(1306,1107986125325230224),(1307,1148553159608303712),(1308,299612622741509872689978089492),(1309,77077876437491573635530921),(1310,299617156619224849215849431076),(1311,7261870194180952373618037546737705),(1312,1022421581300121763),(1313,1085489570483798112),(1314,999913477223743581),(1316,93698798140271469724581929),(1317,819750800968704165),(1318,6896593734709465357077566899003474),(1319,1044956624082018502),(1320,125908376952934),(1321,117659958976631),(1322,824246703007883400),(1323,12544200349122673451028),(1324,12544673261168878067794),(1325,9003096604688644874404),(1326,7969714103204348854419),(1327,1148538865755471968),(1328,1099008066820153446),(1329,131949784948848),(1330,12544348986602209058836),(1331,1099004215441956997),(1332,16712122600),(1333,41211017356697515880281249965847543904),(1334,959382731321753751),(1335,1085498366040080493),(1336,140204511518816),(1337,1085498366912733360),(1338,136347495350312),(1339,1116993324915392632),(1340,1144046255137038448),(1341,139654083879033),(1342,8744815164407397269606),(1343,16422712824022317660709547125798269650074551064475364797595654),(1344,968378385771675807),(1345,963853891261898837),(1346,1769974583719051330),(1347,14456693229382109350876470473903882244),(1348,2039910),(1349,102762273749972779681857604),(1350,8449410519962276364451),(1351,1472702368930988038),(1352,761199607497760901),(1353,1112518865702125732),(1354,77078245480487479718576303),(1355,98416089661564),(1356,125909316288644),(1357,77078245480459438279434336),(1358,628947897750384115393788166246),(1359,93696436957031684169343001),(1360,1032473428561955796012945842181),(1361,1351139264590807057),(1362,108207273129313756537872425),(1363,15237474508083852247075),(1364,131952670613544),(1366,4605438757239141006398939833099897351342276646),(1367,136355549347880),(1368,13208332683067693391913),(1369,124804368728166),(1370,13503584177088541573183),(1372,9003074085041039229061),(1373,13872496535615249506345),(1374,1099005867797004421),(1375,93696178630558707532357657),(1376,89467041551042968243478564),(1378,1053962173263822902),(1379,963857191877664917),(1380,74356833937019841417511061),(1381,13134568226422340206633),(1382,427444501478674079117043871328879683862534),(1383,140203907637350),(1384,11437553351026077524006),(1385,136905574121655),(1386,11585104749883086422035),(1387,103371385356380809277882390),(1388,136347495833697),(1390,1099010815599329485),(1391,8892375600152220205201),(1393,720660063086346336),(1394,1053962173263708200),(1395,16442687588),(1396,614092012852929720479681036408),(1397,1531272257522393108),(1398,36573843357957120254591001),(1399,118779396932022974044848134),(1402,13134568226422339739683),(1403,56829486763040181729826283276793995346),(1404,36573843380488864300204057),(1405,12618117933655130808342),(1406,1080992568060772464),(1407,84628054252205135909519377),(1408,89464347826474012052168712),(1410,128657491853436),(1415,17114259622),(1416,9003074083389556687011),(1417,886463599936530901493638414374),(1418,3579060210200236974105),(1419,89464347826481709439066147),(1422,1144042962843959422),(1426,53839737680053527868115015603807658009),(1428,93695551328668561455898665),(1435,126035018231857714397929491),(1436,8892393622246639665327),(1437,1603340298196131881),(1439,76775681867052368005955670),(1440,14056833363716612964420),(1442,14056833363716612849684),(1444,9224480056518695936147),(1446,10478164997470417002516),(1447,136351455412344),(1448,134152700854420),(1453,2535603290470878943056946906439748),(1454,8892375593004522053808),(1456,13134644787616005505065),(1458,9261373532570816012486),(1460,136900540088432),(1462,4169428086949073575977),(1466,84628054252205136379322373),(1467,1130522268021661844),(1470,136903694188598),(1471,100066363891861),(1473,75566940623002805772632227),(1474,17114800344),(1475,10920981453923043057702),(1478,309521886412761358952064237618),(1479,12214820918),(1483,999917328065290387),(1487,2793783),(1488,12654880814114687041556),(1489,76775681939149551375769808),(1491,1042378157802076468892043608100),(1495,103367511432038939215175750),(1496,534854781217969167059612000392),(1497,819742003801809045),(1498,9002984002601856040981),(1500,972865490711134353),(1501,13134969048988400787554),(1502,2454463748535957987331105765130276),(1503,9003002018649834405909),(1504,9002984002601856041053),(1507,1044928033423794309),(1509,1531292598621872153),(1514,37783433354948290946965529),(1516,140204444393625),(1518,1031449121452834983),(1522,1878069769929400345),(1523,72846340925455836443705520),(1529,1085495064887869604),(1530,1148518522240229545),(1534,299614134341569300789526421540),(1535,2454463747326441660207795185958948),(1538,8338788606713825362083),(1541,109413689352324),(1542,1026937276964839561),(1543,972865490711134341),(1545,125731495252644226545369113),(1553,9187509990133301837976),(1555,1031438677166071941),(1556,2924855),(1558,13134824936549372452965),(1564,131407545991345),(1567,65289668996545128644722841),(1571,16711131259),(1575,1085497817693896828),(1576,124826092376219787239112763),(1577,73753035317166962457616517),(1583,127554691563665),(1584,1148555909796561008),(1585,1112518865903722660),(1590,1144036915731415198),(1591,6715371514091954159641),(1594,102763306790159455309299732),(1595,9408924974310053511344),(1596,1085498367650930864),(1597,132506520461478),(1599,11437427216151650689062),(1601,106389051217824416216514592),(1606,95668116070537),(1608,140203706007647),(1610,1085498367919587473),(1611,1053967671761666148),(1612,1053962173263577112),(1615,9150670558377631498360),(1618,1085497268139327633),(1621,140204578537635),(1622,1044949476048150661),(1623,1116985627394588792),(1624,1116981778298609784),(1625,16442687608),(1626,12618104422856315822087),(1627,134152365309973),(1630,1031443076219551892),(1632,8892362086604223414470),(1633,1603350193733673001),(1634,8892362086603216265352),(1636,8449581680389763965064),(1638,1117009262330716247),(1641,1117018612743422072),(1643,93696436957031684236566569),(1644,13208364209366676987945),(1645,9150648037630714986616),(1646,73753109063630655013429452),(1647,134151425695891),(1648,26307510343),(1649,1144003376062832766),(1652,1080956830375624816),(1655,12544330956260780974100),(1656,1603340847884836905),(1657,1116983427096051752),(1658,13208400242012188368963),(1659,1080989815724458096),(1660,92919806705788),(1662,65288746551235259491606676),(1665,89070710726780),(1666,16442654820),(1667,135801967935590),(1672,855784546259722390),(1674,1080981019430133872),(1678,1117009816449097848),(1679,1085495068914720932),(1680,70126147119328881896915096),(1681,118210252169369),(1683,1085498366040080553),(1685,1414200106143932451),(1687,12618577296968697438233),(1690,12544200351321898524692),(1691,124825206662251983225012259),(1693,36573843403006862437056537),(1695,1144036915261628574),(1696,1144052309028421790),(1698,20106967018098211224183449375629262873),(1699,93696215524046855152787481),(1700,484618917527829562866940207142944716955670),(1701,131957302051037),(1709,15906668763),(1713,113643491687322917278253081),(1714,1085498367650693265),(1718,113643491687322916607164441),(1719,73753072152125359902589065),(1721,16712081561),(1723,9408947463717465038995),(1724,140202162446489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ac4dc84491609 0x232c29682e70a86 0x226430ec5ff114e 0x18343694a4787d2) (w 0xe2369c50b052a 0x2bfc1cb833d086a 0x35c4be82190176 0x96451f890d09ca)) (q (w 0x239c2e884a50946 0x235c47c874b0d3e 0x2043bc87850ef6 0x183443087cf1132) (w 0x160c52386d3052a 0x187428581b708a6 0x8ec547461d8b06 0xfc4be82f501ae))) (q (q (w 0x245c272890d094a 0x23e43a5825919ea 0x142c0db82410c1a 0x2043e2423b852a) (w 0x1b4c11d87788483 0xa54306863108a6 0x1462523c61d0a16 0xe62129c2530f66)) (q (w 0x1ba436b827f01fe 0x146417989748f67 0x94c3d9875309ca 0x17fc1c28449160a) (w 0x229c44c854310d6 0x6dc28582950c1a 0x291c1f4861d0b06 0x1b5c11d425388a6)))) (q (q (q (w 0x187412987790f0a 0x64047423b88a6 0x1c2434586950096 0x35c34f82f50e02) (w 0x1b5c01d897d0432 0x23e14a850b036e 0xbd40f38aef0e01 0xec252808f01fe)) (q (w 0x33d448b84e5147e 0x1d2c36b8259121a 0x18343bc878511f2 0x114c0db850b052a) (w 0x25d448d88a2811f 0x227443540ff87ae 0x223207fc0ff05f6 0x18c407f88950a8a))) (q (q (w 0x19f404784290102 0xa540eb860d0476 0x23e2c184530a16 0xf8c49589ff1219) (w 0x142c14a860d01b2 0x29fc17a40ff836e 0x35c252897d0432 0x245c2728a3f0076)) (q (w 0x1a7c12c890d19ea 0x1de43c288f90e96 0x6dc28582950c1a 0x3fc04783eb0da6) (w 0x3fc0478d6308a6 0x142c14a860d08a6 0x3fe1c28cbc811f 0x1d2c66c867f1179))))) (q (q (q (q (w 0x22a10ccabb0ef2 0x1a2c26a86a5031a 0x6605b801905ae 0x170444c83631905) (w 0x220c2ca872b0a5a 0x107c19c82c502b6 0x244422a842708e6 0x313c0db850b052a)) (q (w 0x1b4c04786831196 0x28fc15187830e76 0x23e414a850b0e96 0x8ee10c8abb0ef2) (w 0x10f41cb80190729 0x232c02483988033 0x6444c8809126e 0xc844ec88d30476))) (q (q (w 0x1b4c0478ae71082 0x183467a877b11ce 0x504068803b19b2 0x142c51f81b7121a) (w 0x174424d88f9052a 0x1de43a58917094a 0x6633f82191576 0xec201dc0cb01fd)) (q (w 0x17fc0658a1b13d2 0xf4431188d281ff 0x25aa0a0c38505e6 0x32c1d882d7032e) (w 0x1d344ac88bd0c06 0x142c306814109ca 0x19fc1eb808f036e 0x5061c286790032)))) (q (q (q (w 0x86613f82551081 0x6dc27287530dd2 0x79c00e896a8477 0x20e436b89590332) (w 0x95412b87530e9a 0xa54306827f121a 0x2a92129c1b70a16 0x1c0412986e50dba)) (q (w 0x8ec01f82c905ea 0xa54306814101a2 0x6433f83df0a16 0x50600c83e50f46) (w 0x23c0a0803b0f89 0x229c00c83e507ae 0x6600c83df0cfe 0x14b4473842f1499))) (q (q (w 0x1dec206836d0e1a 0xee1ed83790c62 0x183401d871507e1 0x229c17d850b052a) (w 0x187a01dc019011e 0xfc40f380cb0092 0x235c3a983db0dae 0x22f424e8cd9032e)) (q (w 0x6dc28582950076 0x232c4538019011e 0xdb429685c28077 0x8ee487884a8283) (w 0x16fc63b841f0221 0xdd41b980270932 0x2442088c2c50186 0x44419c82bd08de)))))) (q (q (q (q (q (w 0x19c423d83d702e6 0x9d436787790c62 0x44630082950c1a 0x11bc2d989270da5) (w 0x19c4454884b0476 0x18040b982c50672 0x28fc15189170936 0x44447c82950e96)) (q (w 0x142c0db808f0032 0x444455889e8223 0x187a088c03b1146 0xfc416280cb10e2) (w 0x11ec1eb83db0f76 0x1d2c3bc86310ce2 0x183414a850b04ea 0x8ee00c808f02e6))) (q (q (w 0x1eec0618a6f0ca5 0x19c445f40c386da 0xeec31840c38186 0x1e4447c877d121a) (w 0x1c3421780c30f16 0x336427285cb081a 0xec088823b122e 0x183414a850b036e)) (q (w 0x30e00c808f02e6 0xec06188ab1171 0x32f41c48cf68187 0x45a11dc0cb0a3e) (w 0x239c13f80d10aae 0x1de43bd85d311f2 0x22541ed863111ae 0x142c0db840d0476)))) (q (q (q (w 0x640b9860d052a 0x107c4c8423b811e 0x1c3438a80270626 0x94e0b9836d0a5a) (w 0xec088823b05f6 0x1034061808f0032 0x19f401dc019011e 0x44611f803a8187)) (q (w 0x21415a8249136d 0x7a41ed86d28477 0x46c06580491132 0x10340b98111022e) (w 0x23c00c80c3114e 0xb2614a850b036e 0x954024892904fd 0x3ec0608841023a))) (q (q (w 0x8ec20682c901a2 0x183413a88d302e6 0x6dc285829503ae 0x30c2d28019011e) (w 0xee088803b0cee 0x30e08d80a70239 0x2102088ca7b1195 0x176466182a31652)) (q (w 0x23c14a81110672 0x11b466c874d12b2 0x442164c0190076 0xfe4164802706da) (w 0x2e1c00c81730076 0x23c66c87530dae 0x20e2164c295036e 0x284c151852d1652))))) (q (q (q (q (w 0x26a423283390bb2 0xfe41b6870d004e 0x125c088439982e6 0xa5431782c90732) (w 0xb2601d8019011e 0x1a8c33b81231085 0x1c0419c868b0222 0xbd406880e90162)) (q (w 0x6c024811b023a 0xfc1db823703d2 0xeee1e9884083d3 0x1a3c354823d0035) (w 0x7c200dc7330e6a 0x7fc00d845f0cba 0xa7409281230242 0xb1415183bb03da))) (q (q (w 0x1744252803f03d2 0x245c27285d30b96 0x1b743bc879d19ea 0x23e437186ef0d2e) (w 0x5cc16486e10dca 0x6dc28582950c1a 0x6401d83f9076e 0x19f441e401b811e)) (q (w 0x1a24492837506e6 0x5cc01384930682 0x6c235808f07f2 0x78a01fc0190076) (w 0xa74329820f041a 0x1b94377878d0d2e 0x9540db89cf0dc2 0x16cc51641e98c8e)))) (q (q (q (w 0x24942ec866d0c9e 0x124c21781e90546 0x11ac1fc8173004e 0x344179845883db) (w 0x7c6311894f0796 0x142c14a81ed007d 0x6401d801b011e 0xf340748954807f)) (q (w 0x1b9436e84e505e6 0x9c0db850b0c1a 0x188c333823302d6 0xfe400d846b124a) (w 0x5ae00c808f0076 0x292201fc03f1081 0x7c42f6892502d6 0xa54306803f04aa))) (q (q (w 0x23c1fc81b70a16 0x6401d801b08d6 0x8fc11e80788033 0xee0d089868037) (w 0xec201fc5810031 0x81c0c54079859e 0x2da2047c4b30376 0x5ae4e188cb0cea)) (q (w 0xac45fa89e51475 0x7c60b588c90222 0x81e0b5867f1191 0x97c465882503e2) (w 0x444464420d904a 0x66c165420f82d6 0x1cfc3a289b10326 0x194c3c587910e96))))))) (q (q (q (q (q (q (w 0xb26221849d0ad6 0x1d43368231136d 0x126c36643cd88d6 0x282434d8559099e) (w 0x228c1ed837919de 0x14d462f8375079a 0x2c4221816b1192 0x22e430081a504e6)) (q (w 0x18343e381ad0592 0x83412a816b1192 0xb2644a883d0c8e 0x1744b182970fd9) (w 0x69413981f50162 0x1760b588c90c02 0x22e4503849d1719 0x2324306837900ba))) (q (q (w 0x228a02ec44302d6 0xdd415e805d0a8e 0x19c01c405d912a 0x159409c864d0ac2) (w 0x1a7c36188e70766 0x1de43c2877b11f2 0xfa405d82970102 0x1fb410b815b0676)) (q (w 0x17644db82c518c2 0x8343068075124a 0x110c41e816b1192 0x2ec1aa4039912a) (w 0x11bc470890880eb 0x5cc2ec81b91036 0xe445180750fda 0x5ac46482c900ba)))) (q (q (q (w 0x20f4323820d04aa 0xe644a88cb0886 0xd5c1b2834b091d 0x29c42f585db18c2) (w 0x1c5a02ec46b07ea 0x26614b8bcb0132 0x176424988e11035 0x85e0b9882f06ea)) (q (w 0x30c10b846f01f5 0x5cc0318887081a 0x17445180990fda 0x232c32380390b46) (w 0x9d444a816b1192 0xe641e820d04aa 0xe402ec67f1195 0x232a01cc16b1192))) (q (q (w 0x7545484207840e 0x1fb210bc3750566 0x228c12180990bb2 0x5410b89251536) (w 0x191c131826119d2 0x17a42f782071196 0x22540b588c90072 0x20f4106825504ea)) (q (w 0x5cc43a4039841e 0x33a44c58014841b 0xe410680c1018e 0xfd44bf420d840e) (w 0x83e451837705f2 0x188451889c91412 0x191c2218671119a 0xe441e88b91196))))) (q (q (q (q (w 0x225405d83e9040e 0x5ac464820d0fda 0x110c5a28652840f 0x156416b88cb0c8e) (w 0x25bc28e84a909a6 0x2ec1038601034a 0x75c10687ed07d2 0x5ac4648895107a)) (q (w 0x69428f40398072 0xe442a8d14840f 0xffc103420d834a 0xba2103c039041a) (w 0x2284131801507fe 0x83601c86030742 0x1d144d88a1f0221 0x111c4e086530f22))) (q (q (w 0xffc48583b1085e 0x20f4323816b1192 0x232c1038a311172 0x9cc0c683a11142) (w 0x83601c8603041a 0x123c1a8846715f9 0x7d40fb8311061a 0x90c0dd808f00da)) (q (w 0x228a10bca5f00fe 0x29c43be85a31ada 0x194c63087910e22 0x85c2178449074a) (w 0xa5c33888cd07fe 0x32c135826d0fda 0x15d410680cd1a2a 0x232c32382071462)))) (q (q (q (w 0x5ac464860d0c06 0x209201cc039107a 0x209412f803903e2 0x5ac464805d0072) (w 0x156428d84cc8073 0x1e341ce82d7001a 0x2ec1f4877b11ce 0x5ae30084a90886)) (q (w 0x134c0f8c3470aed 0x21fc3d489d10baa 0x18040b5808109fe 0xe440582990952) (w 0x29ec310860d04ea 0x28c4006416b912a 0x2043bd88e70f1a 0xfa4391816b12be))) (q (q (w 0x183401c880b0532 0x3644a84430176 0x1c5c532820f072d 0x19fc53d8621001a) (w 0x22541f480bb0886 0xbe45b28a70801b 0x5ae310846b07ea 0x1dcc32d81430555)) (q (w 0x174c12a84e305ea 0x81e11086f30e02 0x35c1f9823d00e5 0x1a2c110820704fe) (w 0x63c0db8259032a 0x138c06c82f480e7 0x1c040398c7f04f2 0x9640ca818f0d16)))))) (q (q (q (q (q (w 0x95c1034073836e 0x12c03d832704fe 0x1cc0f3808b043e 0x1d2c391801907d2) (w 0x1de447c87850dae 0x18340db850b0102 0x1f1c00680738532 0x225401c880b10b2)) (q (w 0x6d410e8222801b 0x6cc3a5821f0472 0x15842b788170ba2 0xecc5a680b5072e) (w 0x2ec219883d0886 0x1a7c36186d711ce 0x2043bc87850ef6 0x21643e3850b0c12))) (q (q (w 0xe4405829907d2 0x13a4336407b912a 0x11ac58786011306 0x156451882d70562) (w 0xe74451867f14f6 0xfa42218bcb0766 0x2d63bd808b91ce 0x19ac30087d518c1)) (q (w 0x2f5422a895f0ab2 0x182c1bc83bf12c6 0x110c0b1816b1146 0x22c39286b9020a) (w 0x265c068883d0c8e 0xfa405a84290562 0x97c01c880b0532 0x209403d80bb0bc6)))) (q (q (q (w 0x2c02006c895001a 0x34465407b809a 0xe5c2e88aca801b 0x2b8a045c8e712b2) (w 0x103429e40b581c6 0x2d6c4ea82d70e4a 0x22e44af8a31032e 0x35e30580391016)) (q (w 0x1dc013872515ad 0x545a880b1021e 0x35c3008a6719ee 0x27441e84430c8e) (w 0x344305837904a2 0x35dc45185d9044e 0x35e41588b0f132e 0x5cc11d825f0c4a))) (q (q (w 0x89c54640778072 0x9ac6468225002a 0x46c2ec80c104da 0x9ec06882a3022e) (w 0x954206817304fe 0x1f843294015907a 0x1b84473878d072a 0xde42218647002a)) (q (w 0x5ac32f88a3107a 0x257c01e84a90c02 0x183431884ff0a16 0x8ec03b8825052a) (w 0x232c01c880b14f6 0x28dc0c08afc807b 0x6dc31087d10faa 0x8ec405840d002a))))) (q (q (q (q (w 0x156447c86010072 0x183401c880b052a 0x80c69b40158fda 0xe541bd85d1035e) (w 0x9cc2f984d505ae 0x5400b80c70352 0x15bc03b882504aa 0x194c53d85590ac2)) (q (w 0x180441e84430c8e 0xe440588590f8e 0x563f6878d11ce 0x1c7c1ba859d1921) (w 0xb7445189070a7a 0x13040b5840d05ae 0x28c40cb8cc315ea 0x1dc11d88250c1a))) (q (q (w 0x22e40b988590f8e 0x44401c880b12be 0x1de439188cb002a 0xf43bd895911ce) (w 0x20f200ac7ed00ba 0x29e401c880b03da 0xe440582950a16 0x5c0b58110802f)) (q (w 0xf6c4518083104a 0x232c02e801507ae 0x3644a800d0fda 0x110c35f85311171) (w 0x103c31e86ad0c36 0x233432180391016 0x2f9437040159192 0x36446689a5002f)))) (q (q (q (w 0xa4c2fe83f71146 0x1fb441f80391016 0x344648895002a 0x2094205892c802b) (w 0x3446485fd002a 0x542058b84802b 0x149200ac00d1192 0xf601c880b0d7e)) (q (w 0x23242fe85311241 0xf445c4077801a 0x17f44908c4700ee 0x5421d800d1192) (w 0x233201ec8951196 0x232c00a803d0cea 0x31e47a8cde80ef 0x35e1a3834b0755))) (q (q (w 0x17c4055803305a5 0xa4c06c885a8067 0x194c1bb8bc0821f 0x2eec12a86470d8a) (w 0x1e344ac849d0ac6 0x5ae48083ae8223 0x2f616e80bd13d9 0x6061be80b7072d)) (q (w 0x63e30682971a89 0x202a000c0010dd5 0x12fc16241958072 0x19d45c288cc835f) (w 0x233401e84050d02 0xea201ec6750d02 0x20c20d9c00f04ce 0x139c0fd41e787f6)))))))) (q (q (q (q (q (q (q (w 0x7ee41d88be83db 0x81e2fe85a715a5 0x20a41498b15114d 0x1ada103c939040e) (w 0x1fc40f382070a6e 0x8bc40741e79ae6 0xc9a0f3c4d103ce 0x23f43a088f90cae)) (q (w 0x134433a81e6840f 0x8360188a6883cf 0x2f520f3c53703ce 0x1a54192420f8ab2) (w 0x8762ff8762842f 0x2c7417d85730fa9 0x33042a1821d1372 0xdb42ff852d05ce))) (q (q (w 0x37c09a421d87fe 0x22fc2718ab1036a 0xc54285852d05e6 0xfd41b687fb063a) (w 0x1242e385d105ae 0x4141cb839d1152 0x110c5328aff0216 0x1d2c1f482990176)) (q (w 0x1e14361869f0ef2 0x234c214877b11ce 0xd440881e711a2 0xf8c16f40df9136) (w 0xb5c37d87cd1152 0x65c59d84c10d32 0xe4c14c88650a22 0x88610e80de843f)))) (q (q (q (w 0x10bc2228437043d 0x88445f856b0ca6 0x1a7c06f86030c8e 0x1dec3c689590f0a) (w 0x79c46888d30852 0x37e42180351022 0x35410fc0b30209 0x37c0f3893e81ab)) (q (w 0x8861fa89a881bf 0xce41b68bcb1152 0x2044214877b11ce 0x234c0f388d1006a) (w 0xeca111c21d1136 0x1dec0a085590176 0x234c01a88110852 0x234410e889b07d2))) (q (q (w 0x2cfa10ec22303ce 0x1dec473815b1796 0x234c01a88110852 0x88e0f388d101be) (w 0x56c11188db1135 0x15ac4ea422381be 0x8e6288822f832e 0x22fa11dc1e711a2)) (q (w 0x2044214877b0472 0x2344469821d006a 0x58c111842f03ce 0x186402c40df81be) (w 0x6c40c88aa680b3 0x26a419c41918ef2 0x8e603e89068447 0x18c47786b10995))))) (q (q (q (q (w 0x544228427b8a52 0x6a60d4824482a3 0x12e40cd81930d0d 0x1fc47242458976) (w 0xb261c489e88557 0xb7e2ff8b510762 0x101c065897901fd 0x2e0a07fc2e70bfe)) (q (w 0x14ec6b2432584c2 0x14342c88194864f 0x2d439743558a06 0x1804533817319c6) (w 0x266a05ac0df0fe6 0x156445f80b50a5a 0x191c22186530476 0x1e3453d867f1086))) (q (q (w 0x2d646987890ef6 0x233211dc5fd07ed 0x234446981e70d02 0xc4205863886af) (w 0xd5c468837b8bfa 0x1e24221882286af 0x65c1ab85110ad6 0x22fc46980351022)) (q (w 0xffc39e88b086fb 0x19fc661842f0743 0x1dec4ac89d514f6 0x226c469856b0f12) (w 0x22fc288819706fa 0xdf61ab80351022 0xea6469867f06ad 0xdf21e6c0ff06f9)))) (q (q (q (w 0x6a1e8c3a910da 0x640f481e3054e 0x15841e8850b036e 0xf3444d84430ca6) (w 0x1e1436b87d3031a 0x27643bd878d0c8e 0xea40b98605052a 0x20443c4877911f2)) (q (w 0x234c4218a7b006a 0xac08a41e386ae 0x156413f84d501a2 0x110c1e88653036e) (w 0x1dec3c6877911f2 0x234c1d486050f12 0xd5c01a8811052a 0x9cc130872f0be6))) (q (q (w 0x4561be860119be 0x45444d84030a3d 0x191c1d4817303c6 0xdf44218a7b04aa) (w 0x22a208ac35711a6 0x226c1e88a650732 0x29ec08a80b10196 0x1de447c84b7052a)) (q (w 0x1dec1be83a911ce 0xd5c01a88110f12 0x38c01d411591a6 0x100c0de82df16a2) (w 0x20ac05a889b0196 0xd5c01a8811022a 0xd61d4837d0c02 0xd43f980df14f5)))))) (q (q (q (q (q (w 0x9ea01ac35711a6 0x170201dc3fd0c4e 0xbac4a840b5891a 0x38e0f3803c81bf) (w 0x32c30f830d0305 0x45631e87c51206 0x60e24c8c6d004d 0x6f620880e30229)) (q (w 0x22620f1c993101d 0x19ec465427b837a 0x9ec204811503ce 0x1da08ac035037a) (w 0xe4c03b41bd83ce 0x22e4298863e84f7 0x6340f2435783ce 0x19cc1ab437d8092))) (q (q (w 0xd431f8531117a 0x20a447e81e286af 0x24b430d85810ce6 0x159c33d840f10ae) (w 0xd7407541e38bfa 0xd5c0f1803481d7 0x78c13d811483c7 0x21a401a411583ce)) (q (w 0x2c421e8cee83c7 0x4542088b8484f7 0x79c01e880e86af 0x16408a403d901a) (w 0x1c6c5e587d700b3 0x110c32386530f22 0xf411d883f1006 0x17f40ca880f0ad2)))) (q (q (q (w 0x65201ec80d03ce 0xda40a8435d8cfa 0x9c249803706e6 0xde311846b07f2) (w 0xdd416285b31095 0x1034013415186e6 0x544162833908de 0x494090821682a3)) (q (w 0xa7414f865303fe 0x49632386f10f22 0x49438d8727120d 0xa8c15a83750112) (w 0x183422187a50ff2 0x54440183db04aa 0x2aa44c087f5006e 0x203c3fb803d0726))) (q (q (w 0x54619c85d8806f 0x3ae12f862b01d5 0xdc10bc6710069 0x1f5c407803d1276) (w 0xde407803d0cfe 0x85c33f854506b9 0x95404c43759006 0x266c0e88b0f0fea)) (q (w 0x504460852d048e 0x19fc10e86010c8e 0x2abc2ac88070ce2 0xfa41ba8bd51392) (w 0x203c3fb8647006e 0x32f201bc03d0c5e 0x203a01ec38507de 0xdc40083ff0cfe))))) (q (q (q (q (w 0x140c42587608133 0x223a10ec4ff06aa 0x32c49d811d0f76 0x127412243558fae) (w 0x236c0ad873d01aa 0x1e34329842f088a 0x1e143bd869f12b2 0xf8c2b5860b0c62)) (q (w 0x236c4b083aa81ab 0x28dc4e08ae50892 0x1fd415886250df2 0xd5407e80d5052e) (w 0x200c38a8807043a 0x19c433f80350a8a 0xdc40086030f4a 0x2643fb880f0c8e))) (q (q (w 0x356227836c8133 0x87607f89fd1235 0x266407809906b9 0x203c1de86730069) (w 0x79c0ca80371002 0x65201bc099101a 0x2ef204cc80d03ce 0xa12122c5030c12)) (q (w 0xa1614e829f03fe 0x12ea1aac0bb0c99 0xb1a1aec49f0abe 0x2ce2163c2d905ba) (w 0x295a1bac967091a 0x142c40343998176 0x117420e43a98a06 0x110405f82c71346)))) (q (q (q (w 0x19244738959072a 0x6c42eb42c786f2 0x3e21d5c25b0406 0xef60a48b7f0eee) (w 0xf3610182050ff9 0x20e444f8a0f1041 0xf4e1548d4687a3 0x25b21f9c3e91165)) (q (w 0x3dc46a43fb88ca 0x33743ba4409801e 0x271a207c48f06ca 0xed2208c5ff0892) (w 0x474365802b0bc2 0xd0a029c0c900a6 0x28bc12940c98a22 0x180456e840d10fa))) (q (q (w 0x94e1b6886f0952 0x1264032897115bd 0xbe41fa817b0636 0x2b420bdc36d0e7a) (w 0x943b9872d0dd2 0x34fc6a087051052 0x12a401a845508d2 0x229c06486010a16)) (q (w 0x196413c43438532 0x9406c88f90e46 0x1c1467788290e2e 0x10bc21084230176) (w 0x2c1414c8343092a 0x94c10b87f1114e 0x1cf41b6886f02f6 0x13fc0eb865f15ba))))))) (q (q (q (q (q (q (w 0x180428584a9006a 0x144c00683f10192 0x222a1a1c0350cf2 0x313c46543b58c4e) (w 0xfc433c854287e3 0x85c01a84a9108a 0x142c28980c90686 0x13fc31d40c989fe)) (q (w 0x186c6118940842f 0x79c08a82170eda 0x19d42a1421783ae 0x211464f88cf006a) (w 0x141428488bb1192 0x1794064821709fe 0xfc641b832e8687 0x1bb436d82a91599))) (q (q (w 0x194c3c58797107e 0x284c11b856b032e 0x233c21784470c86 0xffc39e836d11b6) (w 0x10a63e5885d006a 0x22ec28788c913ee 0xd0c683882707e2 0x32410b803509fe)) (q (w 0x12a432f8b4e8687 0xfc416485f687e3 0xd0c3a184a90bfe 0x324464850f1176) (w 0x6a43c742c9842e 0x15344f385ff10ce 0x1d0c53082c90bda 0x232428788bb0bfe)))) (q (q (q (w 0x20da164c2170192 0x10ee10b83f18192 0x31a220c0ff1175 0x302c36540c78c06) (w 0x116653b86ca88a7 0x1b2c03e836f0305 0xffc4cf805314ee 0x10ec064821702e6)) (q (w 0x30c17c80fa80a7 0xdbc02f831b0236 0x143c220445d80fa 0x110610b80c91192) (w 0x10a619784291175 0x13fc02988270882 0x14e21d80c9042e 0x3482214c429104d))) (q (q (w 0x232428788bb13fa 0x13fc0eb84290883 0x324029843b07fe 0x55448e4429842e) (w 0x1cf40c18027055e 0xd0c21482c9008e 0x1102164c43b07fe 0xffc02982c906da)) (q (w 0x85c27f81d70876 0x6844b940538192 0x19d438a42c9895a 0xb244678d1d007a) (w 0x10a64fd83168687 0x142445d83431191 0x13fc10b80530a0a 0x29da029c0c9006a))))) (q (q (q (q (w 0x329210bc5f31572 0xf74107434386e2 0x5cc16187ef0282 0x10345e587ee841f) (w 0x11a43c880270e36 0xdb42ac8c9f0ca6 0x3b466d443b8886 0x6bc19c843b18c6)) (q (w 0x190c31588a5041e 0x3b61b68035119e 0x20fc32989bd19ad 0x5cc21787ef0526) (w 0x327c2328027091e 0x26a419c81410ab2 0x3b4413848b07ea 0x13fc0eb83f106da))) (q (q (w 0x233c3218053112e 0xd406485091192 0x23e466b883e81db 0x194c413878b0526) (w 0x15c426c82310c66 0x5042e084430ab2 0x5b44b387ef0672 0xd4467864302e6)) (q (w 0x119401341af86da 0x10340c1420f87ea 0x22945e5843b0fde 0x194c3c8871b041e) (w 0xd43218559193e 0x2a7a1f8c44306da 0xa4438b882711f2 0x55c41f80bb073a)))) (q (q (q (w 0x12543f783d702aa 0xb5c470870d0932 0x98c19c82470782 0x2e8c26784cd11e6) (w 0x110c1f88cdb0282 0x12dc682803503ae 0x225c0d7836d119e 0x232446780ed0cea)) (q (w 0x142401a805309fe 0x14c28481bd0192 0x6be02981bc81db 0xd40d7867b0a4d) (w 0x32b20d7c0ed0bf2 0xbbc4c184d30b5a 0x12a447682f905d6 0x154c57483b48523))) (q (q (w 0xe345cb85f701de 0x25ec148875914ee 0x178c25482f911da 0x7342cc84f48523) (w 0x32405742ef8bc6 0x108c43c43b5835e 0xdb4437886701de 0x28d21f8c4a915ba)) (q (w 0x442c582ef192a 0x12a456e85e3193e 0x17dc4fb83f085df 0x99c1da82ef071e) (w 0x3b42f184a9006a 0xbbe0d780c909fe 0xfc21c7c4a90e09 0x178c4fb838f0bde)))))) (q (q (q (q (q (w 0x162c3e08986876b 0x327c51785d51306 0xbf433a887887e3 0x334c26942fd919e) (w 0xed4210842705fa 0xbf62548add07e2 0x16b43ac8cad13ad 0xbf4279897b1286)) (q (w 0x6bc2f184a9006a 0xbbc27f80c901da 0xed6546875885fb 0x1fc00384530811) (w 0x18ca1f8c2ad010a 0x13bc2a485a1055a 0x12a42f182fd153a 0x1d62204c4ff01da))) (q (q (w 0x12a420487bd0cbe 0x32417784ff01da 0x154c40a4409835e 0x1ef41f885a1066e) (w 0x260c10b898712f6 0x102414885e30baa 0x14c27f82ef05fa 0x180407680c9035e)) (q (w 0x233c33a817a842f 0xd40eb88c7000e 0x1c945f288ce8523 0x22941ee80d91466) (w 0x225c27f87ef0522 0x85c413861100a6 0x1bdc17b8035035e 0x12dc2d285150eaa)))) (q (q (q (w 0x94a148c0ed0192 0x21a177c3b713ee 0x18a40748c8d198a 0x292c68f88670716) (w 0xbe447688c50462 0xbbc45287af1266 0xd427f81d70522 0x85c07684a9096e)) (q (w 0x32405781af0192 0x334c1da40af835e 0xdcc2e140e9969e 0x7ea076c3a7057a) (w 0x14c0de85270a1e 0x75c05781e71282 0x157c62841af8bfa 0x233c4e488a4837b))) (q (q (w 0x1414029889711d2 0x6bc45d850f0daa 0x20fc32481d7015e 0xd44fb80350192) (w 0x8520fdc0c9035e 0x1b6c429809303c2 0x1e2c3cb88f90dda 0xaa40cb856b082a)) (q (w 0x233c22187cb10ba 0x225c01a80af1176 0x940648053035e 0x1eb41a483168127) (w 0xdc40b7805f049e 0x24c413825f0d96 0x20fc282805309fe 0x143c36a81fb0fde))))) (q (q (q (q (w 0x6bc0eb80af1176 0x59c1e340938192 0x2a8c05881ff0406 0x1b0c36d81170422) (w 0x1e5c09d8155046e 0x15ac20a81831426 0x1c3443e8027032e 0x19d439e836d081a)) (q (w 0x110c41f809305f2 0x217401a84ff119e 0x141402988970f96 0x2bc45d850f0daa) (w 0x6bc0fd87ef03ae 0x80c25340538192 0x9541bc8069040a 0x229410a82110c2e))) (q (q (w 0x35dc358818d104e 0x32c43ac82730142 0x2d3c31087cb10ba 0x20fc68284a90cbe) (w 0x24e45d80ff112e 0x32ac19b88150f51 0x266c26982e50aee 0x1e5c36d80930342)) (q (w 0x191c22186530f16 0x20fc44b823f0ad2 0x14c31084ff01fe 0x22ec254865f169e) (w 0x24e464850f1a0a 0x180456e8cab0309 0x2822050c0530962 0x15ac42580b1199a)))) (q (q (q (w 0x1904655827318f2 0x28445d81850bb6 0x9841c9844306f2 0x23b445289f902fe) (w 0x24c2c884ff0962 0x180c06940a180a6 0x27e40bf80a1112e 0x24c27f84b104c2)) (q (w 0xd1c14640a180a6 0x614327865110ce 0x3264d98052815f 0x1b2c433820918f1) (w 0x17ac2f7864f13f2 0x13ec0648591030a 0x75c02980a1015e 0x21a057c09309fe))) (q (q (w 0x32631087ab152a 0x17bc4fc89bf0411 0x16442e080c90bd6 0xc142c885c1049e) (w 0x14c04984ff03ae 0x2632050c0af0142 0x14c04980a1159e 0x185c12a86c88127)) (q (w 0x17c0b8811c8143 0x1414049405f881a 0x81412e8ad48127 0x2be26e86ff0d1e) (w 0x2bd435781db0421 0x65c250820304b6 0x34e2f78a188193 0xd444f8d791041))))))))) (q (q (q (q (q (q (q (q (w 0x60e303860b0c1a 0x10420c2c46b0069 0x26e4517845b0be2 0xb9c1b6852d1982) (w 0x6be2ff854307fe 0x76e2ff832d08b5 0x10341b6817310ed 0x2ec0b1813883c3)) (q (w 0x242c223871c83f7 0xda45ae42178c06 0x4e403489a2851b 0x79c42c4139826a) (w 0x79c3f6429190ba 0x11b41e742ef8fde 0xd2079c62b01e6 0x79c3e342f788ce))) (q (q (w 0x100c0a942fd8f96 0xf8c06c827682a7 0xd26194878e84ef 0x4521dac5350f35) (w 0x18044cc411597b2 0x10263008a6687e3 0x1f22213c2651481 0x79c64f443b8bda)) (q (w 0x114e2968d1e8883 0x242a22dc95b0eb5 0x9344ef445f8c06 0x11a6297864488cf) (w 0x244a235c51710dd 0x1034041446d881a 0x14e3a780528107 0x282a239c24b0f4d)))) (q (q (q (w 0x12a432f447b834a 0xce2ef80328917 0xc92126c24d064d 0x180c1a443258c02) (w 0xd262ee887a864f 0x1daa12dc25b0e15 0x17a4021448d8532 0x125e28d84de8087)) (q (w 0x80224fc2b10ee1 0x128c0ee4201881a 0x6f632581bc83bb 0x7ea023c04711d1) (w 0xc01641fb887a 0xf761ee8bd4805b 0x63a00dc21b0035 0x185c13b418f87c6))) (q (q (w 0x9de203882c8437 0xa3a08cc56b0231 0x17443ee428f95d6 0xd6e65a835a8943) (w 0x2462088c5010221 0x189401a44a387de 0x129e3118034894b 0xd2259c64f0069)) (q (w 0x188401a44b98ca2 0x132e3328034897f 0xd2268c6610069 0x163401a44d98b22) (w 0x138e2ca803489bf 0xd2272c6630069 0x167401a42b18562 0x11d623a803489cf))))) (q (q (q (q (w 0xd2238c4710069 0xadc01a42b98572 0xace1598034856f 0xd215ac2b50069) (w 0x165c01a44e98b36 0x11be23780348a2b 0xd228cc66d0069 0x19ac01a451d8cd2)) (q (w 0xd633380348a3f 0x168223cc65508f1 0x195429c45258caa 0xaee32a82ba8a5f) (w 0x349a29bc4d90b75 0xa3402245398b9e 0x1c62022c5cf0a76 0x173c0228061051a))) (q (q (w 0x11629d836d010e 0x2a2a29ec46f010d 0x10bc117454586f2 0x155e22389568a8f) (w 0x13642b1c5211099 0x129c0c284a28b07 0x16362908d648947 0xc6a0c3c4b1030d)) (q (w 0x382189c313181a 0x9ca070c011024e 0x9843018187074a 0xd9c1a585ba824f) (w 0x13cc25c84b3145e 0x82415a84b10a3a 0x98626c84bf0672 0x12cc258ca2f09e5)))) (q (q (q (w 0x164625f85eb0972 0x292c0e781270895 0xd4159841f0902 0x29cc2e085910a3a) (w 0x12fc26c852104c2 0x35606a85c0824f 0x1d0c254830513a1 0x17042de8579043a)) (q (w 0xdb422680d5066e 0x190c1ee40d58b82 0x73e46788a505de 0x87643386711609) (w 0x233c41f81e91019 0x79c2d281ce84c3 0xf4c5cf8cee860b 0x20a442088a70176))) (q (q (w 0xf4e18286710fe2 0xa5c3eb444b8ab2 0x31bc3ec444d852a 0xa6464c4595889a) (w 0xda2cbcae510ce 0x148418e45998532 0x9cc014831d86da 0xe7c1d2895b0746)) (q (w 0x1afc014c7050f82 0x180c3ed839f8c8e 0x1f643eb87e904be 0x10bc22685990fe2) (w 0x97c1cf883e8b37 0xbbc3018293104e 0x166c46788bb101a 0x15c40f3842f0b4a)))))) (q (q (q (q (q (w 0x11442a585490a9a 0xe7e0f3834b0b2e 0x165e25282b10a3d 0xaf41b9852f0b81) (w 0x165a2cdc3a7055a 0x1fbc22687d90ce2 0x108c20f81e70fe2 0x2d4162444d873e)) (q (w 0x2a040e883390462 0x12a4261859b0c66 0x18ac30083250bee 0x97c2cb83051ab6) (w 0x203444b8293104e 0x1084223844d0b32 0xe7c19b841f0846 0x114205ac55903ce))) (q (q (w 0x9c0ac8403084a 0x22ec35f8458873f 0x11bc2208c0f0c86 0x39c1cf841f08fe) (w 0x17640a8824f0b72 0x79c467834b085e 0x1afc4e2439f82e6 0x11fc22084791176)) (q (w 0x190c157842f083e 0x79c467839f0562 0x2dc000829a889b 0x1c6c1ca80211a56) (w 0x28243c587910dda 0x225c45283790ca6 0x9c1eb840307f2 0x190c1b9883f089a)))) (q (q (q (w 0xe7c15182b1074e 0x3f42ac842f104e 0x79c3e5885d119e 0x100c521400182e6) (w 0x5cc1a581e108a2 0x1afc02380fa83c3 0x27c445d80c702aa 0x107c23f844108a2)) (q (w 0x9d441f864703c2 0xd2c21781730002 0x79c40688cf016a 0xc9451383328003) (w 0x10846ad81e30812 0xe3a14dc4a50846 0x5640a8438f8c02 0x44c5a8415982e6))) (q (q (w 0xdcc04f84c7004e 0x5cc1d382bd0b36 0x39c0ac41138c02 0x1bc1c7811302a2) (w 0x10946ad829b0812 0xd2c22883370846 0x5661a5835f0227 0xdcc013808308f1)) (q (w 0x5cc15883a7055e 0x39c4f8429b8806 0x111c201829b02a2 0xa2a0acc17302b2) (w 0x17d40a8829b81ce 0x11e401343958bce 0xdcc2288403070a 0xe5415883a7055e))))) (q (q (q (q (w 0x5cc1a581590842 0x5544f8845082b3 0xe560b98027083e 0x17640a885b9081a) (w 0x55c100439f8696 0x103405a4425810a 0x11666b7861e889b 0x27c43018a6d0b82)) (q (w 0x2b1422885490196 0x11341b68027083e 0x109419c81730696 0x414a8159073e) (w 0x325a000c037016a 0x349a05ac4b90966 0x122410b41598496 0x10ec0ce81590b6a))) (q (q (w 0x114400085490496 0x15e20acc34b066e 0xd2c0ac8217834a 0x138c28c41598002) (w 0xb144db8483073f 0x5b445b44258562 0x424f824b058a 0x12fc258415982b2)) (q (w 0x17020f1c59103c6 0xdb4497443b86da 0xacc043444d8a76 0x1134000447f856a) (w 0x219c14b8c988913 0x802258c44710be 0xac16744c3883e 0x15e4300801f1692)))) (q (q (q (w 0x14bc0ae84ed09d6 0x85c0fb823103fa 0x152443385ab0b5e 0xc2c269401f83ce) (w 0x107c0138bdd0c02 0x53c258896708a2 0x15e40fe81f703ce 0x16b410b81f70462)) (q (w 0x12242d585490b5e 0x61a5800102b2 0xae40780191051 0x5661eb8be7004d) (w 0x73c2cd823109ad 0x75c21281130a5e 0x169412f838f0016 0x15e42d785ab0ab2))) (q (q (w 0x1f142108423083e 0xd2c2a48867088e 0x6b43d7411383ce 0xaa4429880d139e) (w 0x15242bc84b7003e 0x194c3c588f904aa 0x79c467864707ba 0x259c107401f8ab2)) (q (w 0xf74452801f09c6 0x191c2a488670b5a 0x15640f388cf107e 0x7c0f087ee803f) (w 0x108c20f8001085e 0x152443384470f8a 0x79c08988270696 0xac5c788de803f))))))) (q (q (q (q (q (q (w 0x130a089c0190a16 0xe4c2ec84510466 0xec20f0c34b0b5e 0x24009801105a6) (w 0x111c20180cb05da 0x15e430081e10f8a 0x15e20f0c5490696 0x85e2a4834b035e)) (q (w 0x33c19981a113a5 0x44c01b42cf8c02 0x18240ea815918f6 0x109427184d912ce) (w 0x15f40008559085e 0x15e42d685af0b56 0x44e00f85490696 0x8c463d82870055))) (q (q (w 0x5662be852f0466 0xe3c5a4862707a5 0x180433881590952 0x9cc053811303ab) (w 0x15e43008559085e 0x108421187c5003e 0x15240f0821708a2 0xbb6131800f0696)) (q (w 0x3c6078802b0c4d 0x112c4538a39071d 0x1fc440780bb01e2 0x15f42ac867103aa) (w 0x13444db40f18a92 0x13145a480f109c6 0x421782ed034a 0x1f1400f85790c02)))) (q (q (q (w 0x85c22884210846 0xd2c2a485af03c2 0xb3c003811281e3 0x78410b845101e2) (w 0x44e2a4834b0af2 0xb3c300852f0915 0x78410b845101e2 0x44c2a4834b0af2)) (q (w 0x3dc12f84d683ab 0x6433881591052 0x8c42c98c7b006e 0x44c0ea80850466) (w 0xd2c2bc857d01e2 0x7e0f0801f0a92 0x4c00882d300f1 0x100c06586030012))) (q (q (w 0x148c0934079888e 0x87425f81e309fa 0xb54517801f03ce 0x111c00980090022) (w 0x145c27940f18696 0xb5407885e30af2 0x2451780130022 0x26223801f0696)) (q (w 0x180c00f825f0051 0x46004854b0a9a 0x192014c20901a9 0xe8c18e80d584ee) (w 0xa456f8007030e 0x1cf422683ff004e 0xd2c29084f506da 0x15343018447003e))))) (q (q (q (q (w 0xa600880090a96 0x2b7c01380d50635 0x356223836d07fe 0x13c400381c912ce) (w 0x3c4104843a81e3 0x1d02078c011003e 0x130415483e31376 0x22f442088a700a6)) (q (w 0x304a089c7f1119e 0xbbc45d88a50a8e 0x40f385a50ce2 0x1052093c2550552) (w 0x214c45d86e10f1a 0x79c093802500a6 0x20fa012c001085e 0x79c08980250ce2))) (q (q (w 0x20a2012c0010ab2 0x79c01288270ce2 0x2034338880e804b 0xc740c682d7004a) (w 0x9dc16880650316 0xffc0138adf05d2 0x13dc179836d0e7a 0x111c00f81e701e2)) (q (w 0x242a7854b0ae2 0x189c2f385e90022 0x1322008c029097e 0x180c0ae8335019a) (w 0x942908010804b 0x4600480290bd2 0x3142b888f504e5 0x2400882630c06)))) (q (q (q (w 0x238a004c01f089a 0xe3c22540118696 0x94c10e84230842 0x15c425481e311da) (w 0x1f141a5842f03ce 0x238c290801f0012 0x1162004c0090696 0x284c1c286030196)) (q (w 0x107c23c833908a2 0x5cc2068027072a 0x984413402586da 0x14e614831e8053) (w 0x22f44208829110a 0x9cc0c680290ce2 0xc0404f83a70086 0x180c0f383b1061a))) (q (q (w 0xce416282a3035e 0x13fc1ff836d1352 0x301431581d28087 0x9ac19a85f70316) (w 0x1704021826d018a 0xdb44d48339058a 0xffc1748603089a 0x55c2db89b68087)) (q (w 0xbec23c80d5010a 0x15342a5854f0086 0x10bc241857900de 0x9400480010ab2) (w 0x111c1a5801f089a 0x10e1ff82e9035e 0x22ea04fc25f1451 0x3c632186710d7e)))))) (q (q (q (q (q (w 0xe1404f88531051 0xf8c3a088a711f2 0x22f4420857f19e2 0xdc07887f1119e) (w 0x79c11a8519035a 0x14c67840f18c06 0x22f440788411052 0x11fc1d380290ce2)) (q (w 0x152c2a780f10546 0x15640f385790a9a 0x259c0ba85b709fe 0xd2c217848302e6) (w 0x7c22680090002 0xe1423c4053835e 0x229a021c4470086 0x3c63f88829115a))) (q (q (w 0x7a43ed8aed1069 0x2e3c35f4113836e 0xaac07881131042 0x109423f81850052) (w 0xdc15181570086 0x16dc0298027058a 0x421781e709fe 0x7c226836d0012)) (q (w 0x352014c3ff035e 0x259c4d482fb10e6 0xdb42e082470672 0x63a021c3ff089a) (w 0x26ac13c405384aa 0x1d043a488f90dae 0x15fc0cb8cf1036e 0x1fc446788bd1052)))) (q (q (q (w 0x10a06ac55903ce 0xa600f80090052 0x42021c075114d 0xaf42e040118052) (w 0xdb400f80110a5a 0x229c2858af88023 0xc1433880370fe2 0x107c10782010a32)) (q (w 0x1704123896708a2 0x1134014852d0f8a 0xd2c2ac842f06da 0x6004801f0002) (w 0x26241839f12cd 0xa4008800111c5 0xafc00440018696 0x61425389148023))) (q (q (w 0x614253803481e3 0xde44a386308227 0xbc03741278c16 0x11fc15987ad187e) (w 0xbe206801106da 0x56625282b70a39 0x57628c846f0671 0xaa402a82db0509)) (q (w 0x2c142c58562830f 0x7260008449088e 0x158a0eac2230b7d 0x1244b241e18002) (w 0x2ec36b87f103d6 0x18c44b187850162 0x8dc1ed8511032e 0x11cc2e188a7101e))))) (q (q (q (q (w 0x181c1b68521008e 0x72444c81e109b2 0x233c25b8001085e 0x18ac45341c983ce) (w 0x6c43198841058e 0xac27082310466 0x21843e7857d0a5e 0x203c24e85030c12)) (q (w 0x233c47381810e96 0xd5442041e183ce 0x6c44a587fd0fe2 0x27345ff8829035a) (w 0x7842df82370672 0x1dec36b88e70302 0x15b416e87790f0a 0x15fc51e86310abe))) (q (q (w 0x140c30488610f9e 0x203c0cb81e7119e 0xce42be8a7283c3 0x20c4d48b050056) (w 0x1fc44538173041e 0x7841eb83e907b6 0x233c000842f08e6 0x7861b681c903ce)) (q (w 0x138c2df82290a31 0x1fc445381850402 0x79c46783e907b6 0xbcc51041e986da) (w 0x161c3f88345081a 0x1a2c69a875d0176 0x15b40d881b50ffa 0x15fc05f8b3b17fe)))) (q (q (q (w 0x14ec11b880f032e 0x1f3c2d285bb0b7e 0x1d2c1b6849d10c2 0x239c0c089590ef2) (w 0x182428186310ef6 0x7a40f388cf0392 0x6c6217800103c2 0x229a0daca4f0625)) (q (w 0x10341fa87f10732 0x16c4212802a8413 0xbcc10481b50a76 0x239c0d8857d068a) (w 0x18c43bc877b0e96 0x421781e103d2 0x233c2818609096e 0xe4c1b681c903ce))) (q (q (w 0xb120d8c39311c2 0x9c0158479055e 0x16fc1ba857d09be 0xf8c3188a21046e) (w 0x233c28186090002 0xffc1b6849d03ce 0x22642248447160a 0x229c40781970362)) (q (w 0x17620dac1c905f6 0x941ca8339005e 0xbec0da87f106da 0x226422483ff0392) (w 0xffc0ea402f8362 0x1664000836d036a 0x7560f388cf0fe2 0x16640e4802b0afa)))))))) (q (q (q (q (q (w 0x7860f388cf0fe2 0x154c2a88935013d 0x111c0f081d5160a 0x6d444c83850892) (w 0x233c3f885990362 0x1d1c01541b583ce 0xbc4d480830672 0x233c000836d081a)) (q (w 0xbe0e481b503ce 0x107c19c84790849 0x7942e48cee8393 0x8dc44c80b10092) (w 0x27c408b811b035a 0x55c0aa894b0bb2 0x20c01388a70392 0xa54414836d081a))) (q (q (w 0x65c0da8173005e 0x233c217880f0a22 0x11e4265402f83ce 0x401385bf083e) (w 0x46e00084728107 0x1d9a0daca511131 0x72630086ab0916 0x7e41818a7d0aed)) (q (w 0x6941da84d30baa 0x203c2d284a90c02 0x143445e84ff0a26 0x37c01d41d58a0e) (w 0x37e0df81c88077 0x17dc0e4c677097d 0x9cc2bb80330a9a 0x122c2ea876704c6)))) (q (q (q (w 0x169430081a5076a 0x143445e84a909fe 0x144c40781d5037e 0x7bc66440338a0e) (w 0x69c16941d58e86 0x8620f0c5df071a 0x7a6040877911f2 0x754314889901a2)) (q (w 0x78417c860d035a 0x1fc414b84a9037e 0x16240e288290076 0x7a201dc8bd0066) (w 0x6d43f882970c1a 0x229c06f87f101b2 0x6b40e288290076 0xee45e880f0066))) (q (q (w 0x28cc17981c909f1 0x36412087790e46 0x22643f38829052e 0xcc3f883e314a2) (w 0x14d429988a70c16 0xec49884a9101e 0x15a01dc80f117a 0x15e0038bc70386)) (q (w 0x11542178ba115f5 0x17c23684990162 0x94404e8379081a 0xb1411380d1027a) (w 0xac412f86330516 0x1fc44148173094a 0xa6414a86770d06 0x75c01985a50c62))))) (q (w 0x4f615882c481bf 0x9420dac4d90a39 0x6d428e82c509ce 0x72612782c48387) (w 0x232c0b28683119d 0x272c0b782b10392 0x2cb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,132507057758304),(1,12282306713),(4,8892326043510062956640),(5,136351723749416),(6,131955623403632),(8,1085489017036718176),(9,128657491853475),(10,1080980467190988896),(11,1400688209428127769),(12,544996034964021289),(13,38085258972453683811565574),(15,1085498917742420064),(17,732891937874158013240905506821),(18,8892326051206107488352),(19,999917878492004448),(20,1085497817156984928),(21,6715371515745517027431),(22,64683767060532438171230341),(23,8892326031412951818336),(24,16712130686),(25,68177842020457),(26,1126035162746568830),(27,1376296),(28,16107511920),(29,4575337527964133523496),(30,125908511531156),(31,4686017992406457573417),(32,115460643593078191449555006),(33,529875817979131301943438663705),(34,72845344580570883191267424),(35,1085492868951097440),(39,1188963496839159812),(40,1188972292932182020),(41,36573843357957120523165721),(42,6368991072266166685358398306828292),(43,574473395946965420363387805799),(44,136905573474400),(46,131949516423265),(47,84122572824672),(50,756688309946753156),(57,299612622483160863572188405766),(58,36573843380488864300195865),(59,16107864176),(60,8634071639125398855776),(61,89464347826474012052234257),(64,113643491687322916472946713),(65,40047476320397779867730360410511229024),(67,11678236816),(69,8458032231207030175588179803185172),(71,8670771451595771379875),(72,1107986124788408467),(73,74959046082809495120814121),(76,92367030714408),(79,9224471039423098273975),(80,127243943961394303509946423),(81,596758434119190718152421720160),(82,130869245464505973024653331),(84,9224371956933029175443),(87,3501383068919721830327377531497374607946596356),(90,1130528864486801508),(94,7221379649562506678158899602989061),(95,881516070503235680685217095685),(97,972865490711109768),(99,1026937824304373907),(100,1022646077916202697578009403427),(105,138001461469350),(106,328071584715999852662065038245600799686697),(107,9003078579843499704525),(111,930968390707657572950611763241),(112,70729687520766035332595859),(113,16711131233),(116,74961850190595973723488376),(117,14429905049),(118,8892393620596231430240),(119,9076897086833958805682),(120,968391031161602144),(121,7969961829223414095968),(122,819742003801809042),(123,963857191877664914),(124,963870386419859607),(125,963870386419851410),(127,15369674905),(134,7969961811080532664456),(135,2576083923406989910909086607769608),(136,567631533859524671619814598403187915841591),(137,1126030763155767392),(138,16711852185),(140,309516445619338737175083958308),(141,132505983590496),(143,945824577910340333719836385335),(146,8518921546351252023736386845802502),(147,299612924972969281048357142584),(156,47189744013586439819468686385867816966),(158,100617126412414),(159,20937876472523666272633333717880201241),(160,1085497267937738848),(162,1062181873367994655061034917910),(165,16711876734),(166,75566940622994007532011682),(167,1085464278562275481),(168,1085471974405382240),(169,990909029164458080),(172,1126030761008685182),(174,8892402604704801996896),(176,1085493419446018212),(178,6752197450998238462049),(179,29015916919841163460083718),(181,9003002018649834012820),(182,10805829728),(184,88520954880096),(185,10805780576),(186,10805715040),(187,725166411626971233),(189,596757225082668093040206069856),(190,7951590965366732203787685978251299),(192,1531274456747122707),(193,1026904835801145444),(194,122609975935072),(195,3501389879884580791183245643225492403089702918),(199,36573843357957120254689305),(200,13909308957867918041123),(202,16107044904),(207,125908376952995),(211,1099004218327769221),(212,1031441426414870677),(213,1031448573777354916),(215,132506520821856),(216,72845934651163872972152888),(217,74355948493302104469954663),(218,9224480054867011813478),(220,11879653534),(222,15237506059673751273531),(223,92919941062758),(225,619044375591115877861429330022),(226,100616656707686),(228,132503903142033),(229,100616522457190),(230,100617059360870),(231,614082942625280220549406883925),(232,783718705347706983),(233,819750800968704103),(236,693272719272588296476063596552),(237,8892375604550803562701),(238,15495814520451371950127),(239,1031441421180018790),(241,4888650044669473167813821923639392),(243,2040049),(246,70124412945220525681082471),(248,131957302051013),(249,7969885260330617077856),(253,1279075626191626252),(256,1085489567665168480),(259,7241134697918422441707517352681494),(262,16712007806),(269,8376934779233186636826913905360921),(271,84628054252200188107210771),(272,118211459932256),(278,84628054252212832893607956),(279,15385147564608570753065),(284,56831393235257454468591100340338352213),(285,16711868512),(288,113646849008262828349915161),(290,36573991003988746660413476),(292,131953274978463),(294,132507124441233),(297,72846340952473581688504416),(299,14499438109751106387972),(300,93696104703966974746763283),(301,15237465500885738397731),(308,84628054252205135909535761),(312,732891939054749630109824786437),(317,12544457072993937055829),(320,107599010140682712871411717),(322,52174673550995853869588918259100549126),(323,104465886920854),(326,8892375591354717569120),(327,56494745666941290762334324301154730004),(328,8053981251),(333,9076653868811560411289),(341,118761551241361),(344,12819292286),(345,12819226750),(346,12819095678),(347,105015642808446),(348,105015642677374),(349,860287596064129151),(352,136905774571633),(356,127558718496931),(357,7261360160768445546259188925120516),(358,132503903142046),(367,8449581680389629862036),(368,1459221259950268420),(369,7969952820926124130400),(372,118761551708293),(375,83570937692184),(376,500956458844291995273170048441107347800110),(378,21878194247),(379,122610244370528),(380,14430036070),(381,14362927207),(382,8053981191),(383,125352849383524),(386,72845676522861925866766421),(400,38387859348749458099068969),(401,5030646705635671413984887353311334),(402,1126035162142490787),(403,1067470223769706658),(404,117111747002517),(407,125908376404064),(408,3346897201759181679724271046565926),(410,129203489095812),(412,16174686366),(414,12544182333624451440660),(415,1044953874564694152),(417,132506990739601),(420,8375812721243422630051),(425,421969742433686649593598532539770254524420),(426,124834135071056535090585625),(427,2039961),(428,8892321554207039815776),(429,465525886129820184426455963177221630402564),(430,1603340298196131876),(431,122610379292876),(432,1031445275444158612),(434,14027432032),(436,132505178579040),(437,114912723607648),(438,16174948448),(439,14026940512),(441,132505178087520),(445,16711139424),(446,89466598694077209856253990),(449,14647120165776485146642),(456,981902380739747986),(464,1085488470770368608),(468,1026913082138239079),(469,2474746156628230927709196960170019),(470,990910679573102740),(473,15385147566806721536020),(474,125909249663145),(477,58),(478,604181237950477097808719700064),(480,783718705347731559),(483,47189459995473967980527260616219557894),(484,65289668897451092026204256),(486,222852179097177081184545456132),(488,767591741024679992805984501785),(494,4612235516961394171929),(502,119311441764448),(504,125906363687060),(505,963886876610732057),(506,14564384864),(507,136905573982304),(508,119311441272928),(509,990912328974860384),(511,14564368480),(512,136903762026592),(513,119311307055200),(516,125906363555973),(517,16711884896),(518,14563876960),(519,604185469523058310463819087956),(520,8449581680390569566304),(521,9150562459341049495649),(522,1711437685778587740),(523,57430728741762265953640598),(525,132507124932813),(526,124826092304153396034289690),(531,124807321936035),(532,8560248631284225605735),(533,1860043274912604195),(536,3791270979592454923379585587350416290236907524),(537,12544348970109601751060),(540,102762421346443917250895892),(544,1085497817693896824),(547,121510733455456),(548,121510330736736),(550,132507124441184),(551,121510666272865),(553,132506520756388),(555,2150175607069896720337866078683142),(557,990910679572824196),(558,574469466938011140421654986848),(559,990910679573217442),(560,968374537145360528),(561,12913288357382577635358),(562,122610245099616),(563,132506990223505),(564,1099010816002007209),(565,1085496718182187110),(566,122056059527264),(567,122606217838688),(568,122610245099646),(569,132506990223456),(570,122609976205438),(571,1004422578033639521),(572,1004422578033639551),(573,125905893925017),(575,12818972798),(576,122610379268192),(577,122610378874976),(578,122610110439520),(579,122609573568608),(581,134155787608166),(582,113643491687321268010688537),(583,999920078052524128),(584,381130873798182412903419017594761765920788),(585,999920078052130912),(586,999920077515260000),(587,8449577160294441730144),(588,990910679237263456),(591,132503970439337),(592,487303126885849981736859885181125485707268),(593,968391027940376672),(594,16577388670),(595,16577650814),(596,15369789542),(599,15772442726),(601,16846250110),(602,1053967672365301863),(604,16846119038),(606,9224480056518695903379),(607,16576921702),(613,131406606360702),(620,132507191197798),(622,1783450743219552262),(623,132507192090750),(625,132507191599230),(626,135804652871806),(627,131403384602726),(628,131407411535998),(631,131404995551334),(633,9076870068534930620518),(634,9076870068534930358374),(637,8892375597401964224657),(650,131407411134566),(651,132506789388390),(652,130856783429758),(653,15638241382),(654,1126035162746306686),(655,1126035161672564862),(656,16175145062),(657,132506788896870),(658,1080995317913337983),(659,136905573056608),(660,15637749862),(661,4949442798375600840768149733523604),(663,1076488965479981159),(665,1044959372793659494),(667,8892393620597371813990),(668,1085498366040023198),(670,1004398384079945824),(672,15237542090670196015154),(673,125908779966560),(674,12544222869869724082244),(675,15385579921717871812649),(683,9002997515050206527584),(685,7971868421699069449160649796501540),(686,1891573973084069947),(689,1085498367918522464),(690,93696104717478324525588505),(698,16108069092),(701,1053967672365326439),(703,36573991003988746660413481),(705,1085497261024919648),(706,1031445275242807392),(710,1085498363892342886),(712,9261337509270549151846),(713,132507191599206),(714,819747501359702073),(715,137453853139070),(716,92367097372697),(717,596757829656150286651995512928),(719,1080995317913337959),(723,1121524408642084889),(742,12544339963460102823956),(748,104465417052256),(753,16577388646),(765,136905708183648),(777,136353804116071),(781,16712130662),(783,959350843202666592),(787,16577650790),(790,125908511146086),(793,135252682399910),(794,16711852134),(806,124834135071056535090585620),(823,62870636635070971071570060),(835,25390246427773483714920452),(837,14499438098204019703812),(838,119988322720105807885680644),(839,14647012050793696116740),(840,129659803073003585993244677),(841,15089733908562725355524),(844,1783483732595408962),(845,3514709),(846,462800636147486130590527714933782005989380),(847,3547417),(850,1765436344710070278),(851,15237393443291700338707),(853,125905424031891),(857,124826092376219787239112746),(858,1085460429667442828),(861,2924825),(862,3514649),(863,4612235514213554683945),(864,84628386433234242466406425),(865,3547421),(867,1085498367248359526),(869,824256598612508774),(870,15790962431127678763058),(875,3547433),(876,74962293223230708235829350),(877,3547437),(879,19607897928538539447156311339269521416),(881,3449143),(886,3383611),(887,3416379),(890,1769972933713297474),(894,11990680904179520684036),(895,262470491963644309505084358662),(897,3252551),(899,117109331067033),(902,132505916350560),(903,51509978324425546537373823031492870148),(905,3481969),(909,3449173),(913,3383639),(916,14610105065593773359110),(923,1026909785281298532),(924,120960238952544),(925,3514721),(926,132501956509792),(927,15237560108916392214578),(930,3449189),(931,1085497266528452719),(933,3383655),(936,32039744327097051387052036),(939,968374537145401488),(940,1116981777828708472),(946,3023189),(947,89070240825468),(948,72846340911942288244785248),(951,74357719574409954863661158),(953,12617996332616766644249),(958,3449209),(959,8707894651364685938852),(963,1031443076219289769),(966,3416445),(967,9003078578194030895252),(972,3383679),(979,1085497264380911712),(984,6288113992057980560283909306638361),(986,999920078052008032),(988,39556538100518852147676734809331839536603643322404),(990,1071984266945257574),(993,89464680084048367610699781),(994,1736788),(998,9003002018100078477408),(1000,1099008066819752038),(1002,1099008066820087910),(1007,30529029805961730265759748),(1013,117108324352147),(1022,262470491963644302907209203716),(1023,756693258285949060),(1026,8892330561406831796320),(1028,1085497267938148565),(1036,107598567396306946577735716),(1039,20771236197689596407122685676897861638),(1047,122060287385696),(1049,7896161310239695249492),(1055,983098),(1059,1130524467246309524),(1063,972895729294139494),(1073,1463728159052103746),(1075,1117021365079736440),(1077,125908847091925),(1082,761196308224704608),(1084,72846340920951686522781792),(1088,4612109404626821242905),(1089,11678261401),(1091,761196308224720992),(1092,136905573965950),(1097,792726454291169289),(1104,117112149713044),(1111,968378384831946848),(1112,1085488470972170336),(1114,10478164997470484111379),(1115,1085468126852972702),(1121,4612149944720518766633),(1123,8449577159745693040742),(1132,132506520461465),(1133,1085488470770843744),(1134,1044935730609332360),(1139,3416405),(1141,1085489570752233568),(1142,1071984269831364710),(1144,136905708437606),(1146,125355601207443),(1147,1085485719978532966),(1148,3383607),(1149,2941285),(1150,4058770141607484645417),(1151,3088695),(1154,16711491686),(1167,886420382720331309042683936869),(1169,963870936511217766),(1176,125905424138393),(1177,119307280253014),(1178,16442687572),(1182,1117024657507065976),(1184,1080989266169634919),(1186,8892330561403274535008),(1188,2454463747326441790830877889462292),(1189,100616455315609),(1190,12544330959009425686548),(1193,12544177830023884120084),(1196,3416421),(1198,100617059377302),(1199,1080989263015518249),(1200,7859263339387531042968),(1201,36573843380488864300204052),(1202,84122572750944),(1203,11678261344),(1204,1022571721747150178252203802646),(1207,9003074083387744747622),(1208,995415928669397094),(1211,16711876791),(1218,83571004678168),(1220,1044931881915932808),(1223,74960411403094023478378598),(1225,16711491737),(1226,9261373532570816012438),(1229,129757943210147),(1230,118210252169363),(1232,8560149534498828394632),(1233,262466260354309245034119086084),(1235,999920077515374688),(1236,972895730971959392),(1238,103367511432038939215175702),(1239,104464947347614),(1240,13134626775416653520932),(1242,16712007776),(1243,104465417224288),(1244,9003096604688644874436),(1248,128657491927237),(1249,16711491680),(1252,4612235513113103474713),(1253,100615582777446),(1255,93695551328666912121307177),(1256,609136625364764877852272533606),(1260,93696104717478324525719593),(1261,855784546461098086),(1262,1107989974220087459),(1264,136347965653105),(1265,1067478471247413351),(1268,125908242702482),(1269,106393699810843989130215456),(1271,8191349783005704224864),(1272,972894628239057046),(1273,267426182051991750787713015844),(1274,999917878290677856),(1275,136347965653089),(1280,93694961032856553415655449),(1281,9076761955202013356184),(1282,89467041551042968243478536),(1284,309521886043754414385807376404),(1286,132503433453670),(1288,102763306790159455309414420),(1290,8560262136585549848729),(1291,37782916828106975730884644),(1294,1112510068736827588),(1297,89467041267289802433413128),(1298,124826203092707527279206455),(1299,9076622335366153789543),(1301,1117024657372807265),(1302,1080995317913362535),(1303,128657491853511),(1304,131956697178221),(1306,1107986125325230224),(1310,299617156619224849215849431076),(1313,1085489570483798112),(1314,999913477223743581),(1319,1044956624082018502),(1321,117659958976631),(1322,824246703007883400),(1323,12544200349122673451028),(1324,12544673261168878067794),(1325,9003096604688644874404),(1326,7969714103204348854419),(1329,131949784948848),(1333,41211017356697515880281249965847543904),(1338,136347495350312),(1339,1116993324915392632),(1344,968378385771675807),(1345,963853891261898837),(1346,1769974583719051330),(1347,14456693229382109350876470473903882244),(1348,2039910),(1350,8449410519962276364451),(1352,761199607497760901),(1353,1112518865702125732),(1355,98416089661564),(1356,125909316288644),(1360,1032473428561955796012945842181),(1361,1351139264590807057),(1366,4605438757239141006398939833099897351342276646),(1368,13208332683067693391913),(1369,124804368728166),(1370,13503584177088541573183),(1374,1099005867797004421),(1375,93696178630558707532357657),(1376,89467041551042968243478564),(1379,963857191877664917),(1380,74356833937019841417511061),(1381,13134568226422340206633),(1388,136347495833697),(1390,1099010815599329485),(1402,13134568226422339739683),(1403,56829486763040181729826283276793995346),(1405,12618117933655130808342),(1406,1080992568060772464),(1407,84628054252205135909519377),(1410,128657491853436),(1416,9003074083389556687011),(1417,886463599936530901493638414374),(1419,89464347826481709439066147),(1426,53839737680053527868115015603807658009),(1435,126035018231857714397929491),(1437,1603340298196131881),(1440,14056833363716612964420),(1444,9224480056518695936147),(1446,10478164997470417002516),(1447,136351455412344),(1448,134152700854420),(1456,13134644787616005505065),(1458,9261373532570816012486),(1462,4169428086949073575977),(1466,84628054252205136379322373),(1467,1130522268021661844),(1470,136903694188598),(1491,1042378157802076468892043608100),(1495,103367511432038939215175750),(1496,534854781217969167059612000392),(1497,819742003801809045),(1498,9002984002601856040981),(1500,972865490711134353),(1503,9003002018649834405909),(1509,1531292598621872153),(1518,1031449121452834983),(1529,1085495064887869604),(1534,299614134341569300789526421540),(1535,2454463747326441660207795185958948),(1538,8338788606713825362083),(1543,972865490711134341),(1555,1031438677166071941),(1558,13134824936549372452965),(1564,131407545991345),(1575,1085497817693896828),(1577,73753035317166962457616517),(1583,127554691563665),(1594,102763306790159455309299732),(1596,1085498367650930864),(1597,132506520461478),(1606,95668116070537),(1611,1053967671761666148),(1612,1053962173263577112),(1623,1116985627394588792),(1624,1116981778298609784),(1625,16442687608),(1627,134152365309973),(1630,1031443076219551892),(1633,1603350193733673001),(1638,1117009262330716247),(1641,1117018612743422072),(1645,9150648037630714986616),(1648,26307510343),(1655,12544330956260780974100),(1656,1603340847884836905),(1657,1116983427096051752),(1659,1080989815724458096),(1660,92919806705788),(1662,65288746551235259491606676),(1665,89070710726780),(1672,855784546259722390),(1678,1117009816449097848),(1680,70126147119328881896915096),(1681,118210252169369),(1687,12618577296968697438233),(1690,12544200351321898524692),(1693,36573843403006862437056537),(1700,484618917527829562866940207142944716955670),(1701,131957302051037),(1709,15906668763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2395781 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147a0eac3d705d1 0x42ba41e1830a 0x7be23781b883d3 0x1244387868d0e51) (w 0x65c4ec825b00f6 0x1b5c34f877911f2 0x98c54b407b8f0a 0xba41a4845a83f3)) (q (w 0x7e2104c38507de 0x83e30085f3157a 0x136423f85910369 0x129428e4217897e) (w 0xdc42df42198562 0x88e259851e843b 0x1702114c173004d 0xea411ac36d09b2))) (q (q (w 0x3232130c1d709fe 0x2460488a55039a 0x2d213bc2b70511 0x38c45e4279900a) (w 0x79c16088b8855f 0x20e432383dc856f 0x17ec44883f7113e 0x17f402c87e9056e)) (q (w 0xabc45e81e71462 0xade33e88b8855f 0xb06157867f1175 0x142c13084d902b9) (w 0xce415b415d92be 0xb1e15788bb08de 0xb1c28c84d9056d 0x22ec0e68967027a)))) (q (q (q (w 0x12941588633055e 0x9cc22480ce859f 0x7441e08495000e 0x167c1b489670366) (w 0x176c25980b50462 0x18cc12f85970a32 0x224205ac4a50562 0x2b4242848308be)) (q (w 0x3dc09e8afb001e 0x61423782c7113e 0x1de439180b508aa 0x57416786090c62) (w 0xabc45d81d70532 0xa2c06882c101fa 0x2b6252825f0562 0x259c09e824b056d))) (q (q (w 0x18cc05688070382 0xabc45d82b1094a 0xabc45d86710582 0x19c415840ad9042) (w 0x26da05ac2af1176 0x1cdc15b81c70672 0x97c05a8289133a 0xe1407981d50c56)) (q (w 0xb0441083e91122 0x2b41f1889f07ae 0xeb2056c2af1176 0x11205ac3ff0652) (w 0xf74271889f0442 0xa3405a889105fe 0x15640f48d5b192e 0x113429d84730a92))))) (q (q (q (q (w 0x191c15788bb06da 0x11fa022c24b1072 0x7dc11889b70a5e 0x15244c4819d00c2) (w 0x113429d8473008a 0x1362022c24b0582 0xabc45d844d05fe 0x201c15b82c1008a)) (q (w 0x14da022c2af1176 0x224433888db03d2 0x1cf4290889f07ba 0x191c15788bb008e) (w 0x23fc13f40b586da 0x18341f180d90c62 0x9e408940f3852e 0xffc079889f030a))) (q (q (w 0x1cc338857d1122 0x2d41d48019036e 0x75c12a88510f7e 0x20e415788bb056e) (w 0x9fc0db8582816b 0x20e412a827507a2 0x5720cec89f01b2 0x18c433882850546)) (q (w 0x1bbc35e877904d2 0x67437086e711f2 0x1efc44f83e301b2 0xa5c306864710a2) (w 0x22ec41c82b704aa 0xce43a3415d855e 0xfd402389a90032 0x15842b7815d06da)))) (q (q (q (w 0x11415b80b50ab2 0xabc45d82c1015a 0x15f400c84d8808b 0x2d60c28518815b) (w 0x57624a80010b7d 0x5420cec24f0b19 0x4920d9c51908de 0x18c4448877d0886)) (q (w 0x424c83d70806 0x93c1b982610b7e 0x6cc151847f0112 0x954056867f02e6) (w 0x22ec0c188510f7e 0x1143f48839055e 0x39c33f81508307 0x97c15884a50516))) (q (q (w 0x1143f482af1176 0x22ec33f85d883ab 0x92c02287e9055e 0x7544108183100e) (w 0xdcc20683c88443 0x92c110847f0582 0x7544108183100e 0x12520c1c0450fd2)) (q (w 0xd3c1a685bf0996 0xf241fc802d00de 0xdcc14a88070cde 0x11fc15a8821049e) (w 0x5cc15788bb0562 0x97c252829a805b 0x136440380191042 0x6cc0a8824b0afa)))))) (q (q (q (q (q (w 0xb415788bb0bb2 0xabc45d81830cfe 0x22ec33880450fd2 0x101c155402d855e) (w 0x20e0418498808b 0xabc45d802d056d 0x60e14b86c0805b 0x165a016c02d1179)) (q (w 0x11fc28f41d585ee 0x152c2a488ec8443 0x9a601885fa84c3 0x17bc2598a2d13b5) (w 0x806237820084f3 0x1da2146c9950a3d 0xdb429085630002 0xaae000848e8537))) (q (q (w 0x99c2cb818501ed 0x7044ae828901a6 0xc252816d12ce 0x31e410b42678562) (w 0x162157c5210b1a 0x2bd41ad40598bfa 0xade3058511048a 0xb063c287b90ef5)) (q (w 0x21410042c7846e 0x1c404682f08403 0x13e350875d009e 0x1a2c21a80b71a69) (w 0x2bd400e804f0ab6 0x1c4c0f58b3b0982 0x1e0436b88e712b2 0x18c42bf87850ef6)))) (q (q (q (w 0x65c288860b07b6 0x24c016401d8ace 0x1c62248078809f 0x25da03cc52109e9) (w 0x24e46488250802 0x70625281c104ed 0x1e9a0f5c2b91501 0x251213bc36d0556)) (q (w 0x2ec4443417182e2 0x194a155c063081a 0x35c2bc42b99682 0xb462598866859f) (w 0x2324169c4d90535 0xb6e147877285ab 0x59c34780b7078d 0x96c1538729054a))) (q (q (w 0x72c658805e82cf 0x209c12f86330d96 0xb6414282a302ce 0x2a8c05f835d0982) (w 0x1b0c36d871b0e8a 0x1e5c3c884bf0dda 0x191c32986bf0f16 0x15ac0278a17107e)) (q (w 0x217401687ef032e 0x2d9202fc4430f96 0x11fc558851f05f2 0xfd4384882f05ea) (w 0x143c1408af50d26 0x61425387cb10ba 0x11fc0044167914a 0xdb44178027091e))))) (q (q (q (q (w 0x1d140b388c907ea 0x1e440c2874b0d4e 0xf7432988a50f16 0x20fc32388970886) (w 0x20bc3ab40098ad6 0x22940e6818507ea 0x20fc32389c90d7e 0x1294158825f0c66)) (q (w 0x110c02f8009104e 0xdec40688cf112e 0xef42494009805a 0x2202fc1850946) (w 0x1454089416784d2 0x112422388670966 0x2292089c3ed00be 0x96e06880d90946))) (q (q (w 0x151c26082d702a5 0x54e2b5819712b2 0x11fc07d818502e1 0x8fc16288c9056a) (w 0x211a140c173046e 0x32c20184b300e2 0x12fc23f81c280e3 0x1c402281b70387)) (q (w 0x54c368828103ca 0x31c027811d0092 0x65c13a89f10196 0x100c0b9802d101a) (w 0x89c67e41538fde 0xb1431989f10196 0x54c41384a50562 0x243f781730806)))) (q (q (q (w 0x2afa0a9c167119e 0x48c05242818546 0x9541a980b30702 0x1b5c55187c3107e) (w 0x1d043a488f90db6 0x1262059c6170526 0x5d41b786e10a8e 0xffc149847f0502)) (q (w 0x219c1b782e28247 0x11bc17b8967010e 0x147428f84e70a2a 0x29aa140c3ff097e) (w 0xa042f684b90966 0x2cc26082d70246 0x15ac0cb885d0a1e 0x180c08988a504b6))) (q (q (w 0xb541ff80fd04ea 0x1a12059c02d07fe 0x9fc13882570f3e 0x1d043a488f90dae) (w 0x2db466181b70a0a 0xa4c12d80b30c2a 0xb43e5885d101a 0x44e1f6852a8167)) (q (w 0x92423784d90a31 0xb1447a811301ee 0x73468e896716a2 0xa2c31986030396) (w 0x44e12f82b1094a 0x2942e387511625 0x4c4381868f04ba 0x85434c80690266))))))) (q (q (q (q (q (q (w 0x29636d823f0aba 0x84c12e80690d1d 0x1e7c37a82050232 0x1b6c05286850f42) (w 0x10dc222874b0856 0x1afc3a087490e8a 0x44c24e8cc30a0a 0x20fc0d680d10c8e)) (q (w 0xac412f86330516 0x3f40598827094a 0x233c0cb856b02a6 0x59c406885d0f96) (w 0x1ce2004c02d0012 0x61404140a586de 0x2bf2059c37302e2 0x112422380190a2a))) (q (q (w 0x44e28c84930afa 0x5cc15a80b308fd 0x46622483588167 0x1472091c4b31609) (w 0x4c625f84b30a2a 0x273c265829b0019 0x285c370840d08da 0x1f14221822f0cfa)) (q (w 0xa8c23f81970ad6 0x2ca099c2950a22 0x4ca059c2b50672 0xb4004847f008a) (w 0x54e2bf82ae8267 0x16fc0f4849907ae 0x1fb4056833906e6 0x11fc0ba81330cfa)))) (q (q (q (w 0x2414a856b056a 0x80419c4133805a 0x5cc162867d001a 0x11bc0c280fa82cf) (w 0x9d408980c713e2 0x6ca063c40302e6 0x19f406380fb815a 0x2a0a063c00902ce)) (q (w 0x1fb431880ad016a 0x110c117867d0ef6 0x2d628882950c1a 0x59e28c846f0599) (w 0x6d464c85ed01ad 0xeea06bc4bf0262 0x1d2c55883b9144a 0x127466182450e82))) (q (q (w 0x121424385bf01ae 0xce43f2860302ce 0x1464237818505ee 0x1f8c33e87ed015a) (w 0x65c09980c7016a 0x15ac004860d052a 0x2c1205ac037005a 0x1ce4249836505ee)) (q (w 0x229a063c173081a 0x1f3c00e846d030a 0x1fc4004829510c2 0xb405a880f047e) (w 0x35c022889881af 0x35e05a847f0fe2 0x232c099c02f0e19 0x2d43f8802d01ae))))) (q (q (q (q (w 0x11440c289ee81af 0x103406388a712e2 0x21843e78899003a 0x4c411f87f102e6) (w 0x203c14a802d16da 0x7606b8009016a 0x7403880450385 0xb4407829516da)) (q (w 0x2d43f881730012 0x7407d88ca803b 0x2d440787f101ae 0x994145401d8012) (w 0x116073894b03a2 0x1034059867d1049 0x1c6004801d0562 0x6cc23785b30451))) (q (q (w 0x209420685d902a2 0x34065861e8167 0x39c0438151012a 0x97c319828b044e) (w 0x19f405984a5058a 0x5cc00e800900e2 0x11bc2d9849480e3 0x22c2059c1510366)) (q (w 0x291435f40b587ae 0x11bc28c84d90b66 0x1f8a06bc2c50672 0x1afc242844308be) (w 0x7340e385190bda 0x259c00884e302b2 0x18cc3ed864701ae 0x1294158867d0fda)))) (q (q (q (w 0xb403887d70fb2 0x1c92008c01d0012 0x22641ed8afb0116 0x47421780b10196) (w 0x9c22a85110932 0x21c04e8095081a 0xa2c11388a701a2 0x92412f86331a46)) (q (w 0x129440785a50ace 0x1c61588173058a 0x1c4465802f0165 0x20a40b982b1058a) (w 0xb400e80110fe2 0xf5c41740118012 0x228c1b68082803b 0x2092038c3d707c6))) (q (q (w 0x15f427184e70032 0x341ff81128107 0xd041b68afc8117 0x2761fa882e812b) (w 0xabc4128a011145 0x18c45fe877911f2 0x14442b580710afe 0xa8c33e8299032e)) (q (w 0x132c23f8175056a 0x1c6158818514a6 0x20f441280531145 0x14440c280710672) (w 0xad415882a30cfa 0xfb42a387b480a7 0x18c4451877b001a 0x2ff4412860d031e)))))) (q (q (q (q (q (w 0x65c288856b0532 0x136419c815c80e3 0x742bf807106e6 0xad423f817500a6) (w 0xa642b582a30562 0x25646a440538cfa 0x18c43bc877b0e46 0x209445183e301b2)) (q (w 0x1c652982990a22 0x96420c83830e51 0x8f447c8a25139e 0x6dc4f986bf0e82) (w 0x954323849d1986 0xfa441a87b70536 0x65c2b583d707c6 0x15ac05681530532))) (q (q (w 0x136415740b38532 0x2cc40e83e30afe 0x61452980710672 0xa642b5845508de) (w 0x2092038c02d0cfa 0x146404189670116 0xb433e805300e2 0x15fc1eb8a428117)) (q (w 0x20c4b3808b09b2 0xa642b580710a32 0x1c601680530cfa 0x2d842e8825f15ed) (w 0x1de43bd872312b2 0x228c1f1860b0c62 0xb3a041c2990a22 0x8642df89610966)))) (q (q (q (w 0x2d44b384e30c06 0x191c16986bf085e 0xf8c1f9883506da 0x20c237833907ae) (w 0x19f42528455030a 0x3f4016805300e2 0x8d2045c0090022 0xce4045857f0a42)) (q (w 0x115423781850106 0x14c33e82990ad6 0x4403884a5005a 0x2b0416240838012) (w 0x1e144b386330dae 0x182c2bf863109ce 0xa640cb851107c6 0x1124207408b894a))) (q (q (w 0xf5c1f488950167 0x13bc07840d795fa 0x35c2bf800d0c66 0xa642b5808b1146) (w 0x14c28c84a50cfa 0x165c25984b90bb6 0xf5c04a80268117 0x13644b3857f016a)) (q (w 0x12e4259808b09c6 0x1c404185190b2e 0x2414c867d00a6 0x14e016856b0022) (w 0x1c627f85030469 0x2262029c053006d 0x66405e80d10946 0x239c4ac870f04fa))))) (q (q (q (q (w 0x1de43bd88a711f2 0x7412a8631031e 0xa8c23f88410112 0x183414c851110c2) (w 0x20e1eb840e803b 0xdfc5658a8519c1 0xf0c1df81b70ba2 0x1de439180d90436)) (q (w 0xf8c318877b12b2 0x22e288860b0532 0x1f0c40c85d1056d 0x1de439181970ace) (w 0x1dec4ac87850dae 0x144414c83e30c62 0x116c44c40958c16 0x3dc24289ad000a))) (q (q (w 0x26dc16281c701a2 0xce412f86330516 0xac404a88cb005e 0x1c8c0458829094a) (w 0xf8c30586310ef2 0x11542378185114e 0xb4288886101fa 0x24029880f0532)) (q (w 0x10c44c40058022 0x12541ff83f5085e 0x12e4582836513ea 0x4c4273851f12ce) (w 0x14642be802b097e 0x203c2888829003a 0x20c2248898803b 0x18ca021cb0507d2)))) (q (q (q (w 0x229c3058bff035a 0x139c4b389f507ea 0x144411f8567048a 0x129440781970532) (w 0x10c58282b10a32 0x165c2ed84b90966 0x14c002802d003a 0x269a041c0090022)) (q (w 0x232c01784e306d2 0x12e42598b050106 0x7415885970a32 0x240088053000a) (w 0x270c3f74005805a 0xac413389ae8013 0x240ba82aa8023 0x614237801108fe))) (q (q (w 0x52c3f74009800a 0x244d78173090a 0x2292004c46f000a 0x111414240119386) (w 0x27243e2401d840a 0x2acc3b7405384d2 0x10bc09240839522 0x347437188a1075e)) (q (w 0x20c0d681bf0506 0x9543e5885d0112 0x32bc30181d714ea 0x6b437082828107) (w 0x20c01c81f50222 0x32bc1ff824d00c2 0x272444b86030fd6 0x36430b82550256)))))))) (q (q (q (q (q (q (q (w 0x191c008805314ea 0x11fc27284cb107e 0xbdc01681d70546 0x61407c80050372) (w 0x4600480fd08de 0x4a029c4e30899 0x2d3c22d8351011e 0x7dc02d830d00da)) (q (w 0x228422f406d83ea 0x15d403681bb1a3a 0x225c3f58caf00a6 0x20fc095864707ba) (w 0x121c0a588a50ad6 0x259c0ba8483090a 0xb407c8011058a 0x11bc0dc82f7030a))) (q (q (w 0x2600480fd000a 0x6e400482670279 0x1fba004c00508de 0x1400489c308da) (w 0x404348401188fe 0xb64345839d0336 0xf1c14286a5025a 0x2d34101820503fe)) (q (w 0x1a9c361829d053e 0x1e2c3cb87950dda 0x110c09286530e36 0x15ac12a86470176) (w 0x225c1f6882e80db 0x29d43e5885d00da 0x22441f81d71386 0x49400e829c8107)))) (q (q (q (w 0x191c37086e30dde 0x225c1ff882e803b 0x4404188a51392 0xa8c23f883f0c8e) (w 0x1401680091386 0x219c20689f48023 0x12fc098851f0972 0x194c3c58a25093a)) (q (w 0x191c30b83790886 0x20c38388968107 0x15ac45788a5107e 0x270c53a87ef02e6) (w 0x140eb802d0012 0x92c13b40838022 0xfb4224805e811f 0xe4616827280bf))) (q (q (w 0x23c4d48bb305f2 0xd943a283cf0796 0x110c329879107ea 0x219c2b5805f112e) (w 0x17b432084b90966 0x129c28f85ef0bb6 0xb400489c30016 0x3f4008800503ae)) (q (w 0x14042d440958106 0x219c3c981310e26 0x10bc22383630ca6 0x27d42498027046e) (w 0x2d628c857d058a 0x155c05481290859 0x2a625c8447070e 0x13a405480b310cd))))) (q (q (q (q (w 0xe405a816d12ce 0x225c30183ff011e 0x15ac41f86471392 0x14640418095114a) (w 0xb400489c30022 0x113401c4009800a 0x1400484cb0cfa 0x2633e80088023)) (q (w 0xdcc24a81e908e5 0x5d400880090072 0x26da008c00508fe 0x2401c824b00a6) (w 0x233a004c011000a 0x1c401c40119386 0x20e25381e080e3 0x1fc2038c50d00e1))) (q (q (w 0xa8c453818f0556 0x20a4420825502ea 0x4415a81b900e2 0x61404e408f88fe) (w 0x14004847f011e 0x1d942d4408f805a 0x2c4217836319de 0x21d444c8493004e)) (q (w 0x229c2be8707081a 0x22bc28685670a32 0x92c0dc803908de 0x440b982c5046e) (w 0x24d41bb8bbe812b 0x26b41df81051132 0x1de43c287230d3e 0x56c24184850c62)))) (q (q (q (w 0x11bc0dc82c500e2 0x27600883e308aa 0x10bc03a83ff1131 0x16a41b18027092a) (w 0x159c31887810e26 0x8dc12580390a1a 0x14642be83e3058a 0x183414b80d9013a)) (q (w 0x224c08440758022 0x1e14122869f031a 0x1c401c86310ace 0xb0c27384e30462) (w 0x146403a815b12ce 0x18341f180d9013a 0x27d203ac011052e 0x66c250409d87ea))) (q (q (w 0x9143a5873f0326 0xe431885670ef2 0x139c2718071093a 0x226404e89670586) (w 0x2c14021833b00be 0x176c32084b90966 0x129c0c2851f0a32 0x210412a8075114e)) (q (w 0x23c04a87f1052e 0x21843e788290c1a 0xb400280090022 0x146413c85968013) (w 0x4f412581b908de 0x1400482b104ce 0x12744a084ba800b 0x7bc09e4009805a)))))) (q (q (q (q (q (w 0x79c41240118b2e 0x13643634043904e 0x1c625f81b480bf 0xe2c23882f907a9) (w 0x26840f64075897e 0x118c046847c811f 0x146350873100a2 0x236109812f0541)) (q (w 0x92c29d808f0589 0xcd425384bc812b 0x356c2bc84770966 0x14644f181a304de) (w 0x5a427185bd18f2 0x53c04781ed1312 0xc125853b012a 0x2b62047c00500c6))) (q (q (w 0x23c0ca80051326 0x23c0ca868303ae 0x21a047c00503ae 0x129444181c9008a) (w 0xce410e40458562 0x11204ac2b508fe 0x10fc461409d89c6 0x203441f88cf0153)) (q (w 0x23c1ab8005005a 0x2d604780368167 0x95425383851559 0x19fc1dd87c5114e) (w 0x1d041eb83e507be 0x140c24e8cf1048a 0x2f60db8295032e 0x57c15380dd0289)))) (q (q (q (w 0x18c45ff87830036 0x2c1200dc29507be 0xce425985bf06ce 0x129c23884750a3a) (w 0x210428c801b114e 0x15ac2af80950f9e 0x6dc05680bd0ab2 0x65c30485030032)) (q (w 0x20a405488128037 0x21425c8476812b 0x11404e851d0a32 0x11625282b101d6) (w 0x2d402e801b012a 0x23c002802d0166 0x6c34180b28037 0x2a441f401b800a))) (q (q (w 0x19c0ee80ae80bb 0xb641aa81390b9a 0x58c21e81fb0176 0x1b0c3bc86ed0efa) (w 0x23e3bd88e70f0a 0x42c16e8a8500a1 0x1b0405d894d06aa 0x10c2028c163087a)) (q (w 0x27621e80bb0302 0x2fca054c8891191 0x2be2bd84b50312 0xcb419b844f0411) (w 0x129c5a785f7015e 0xf84452853b05d2 0x180c0f3800507ae 0xc245da810a8167))))) (q (q (q (q (w 0x138c0f68049061e 0x2d629d85bd0b86 0x5e405881bd0271 0x2f6193878f0afa) (w 0x11fc1b189eb0a31 0x92c29d824d0b82 0x1acc15286fe81af 0x35c1e6806d0afa)) (q (w 0x10e45a682dd00ce 0x2ec2198c7503f6 0x169417e829107ce 0x1cec3c8871b0f16) (w 0x1e5c36188b50f2a 0x58c2b586470ca6 0x2c40814067887e 0x229467980d904e6))) (q (q (w 0x5240a384a70fd6 0x11fc04385f7058a 0x12402d8061169e 0x138c26f81ed015e) (w 0x29d4005853b01ae 0xdc125816303ce 0x1a7c0598603000a 0x28941bb87950e76)) (q (w 0x194c3cb86150f16 0x225c21f856b0c8e 0x233c01b8a7500ce 0x127400d85a505de) (w 0x1860f3802d000a 0xd9c63c80bd0b85 0x219c19d86030a76 0x225c03084b90966)))) (q (q (q (w 0x2894361837700ce 0x191c329878b0f2e 0x15ac17e8291093a 0x58c53a8615005a) (w 0x10fc00d85a505de 0x233c00280370496 0x233c02e883f03ce 0x176002802d03ce)) (q (w 0x232403b85fd0151 0x169c20287c480c3 0x32cc01886370c72 0x18434087f1119e) (w 0xc6002801b00ba 0x1a41228193011d 0x2ec0fd8051073a 0x1e14361869f087a))) (q (q (w 0x1e0c39d877b11ce 0x18c43bc88f90aca 0xa5c30483eb0a06 0x42c0fc8cb680a3) (w 0x14ec0fe804900b6 0x58c122818d00bb 0x1e1434f824b0cfe 0x182428182970c62)) (q (w 0xe2467c406187d6 0x1842ac805d016a 0x1a7c02889350f8a 0x9d414b86310f0a) (w 0x92c43087cf02c6 0x26141f5867f101e 0x247a028c6090a06 0x6342be89b111f6))))))) (q (q (q (q (q (q (w 0x182428188b70a72 0x21c04d84670ab2 0xa2c0e082c50292 0x1294158825f0c66) (w 0x144420405d8496 0x19fc407805d1052 0x176341819480a3 0xb400d800500a2)) (q (w 0x95403d40518062 0x34410f868680c3 0x1294158825f0516 0x10ac04e8061012a) (w 0x1de40cb8a3d0a06 0x239c2bf855f0ada 0x1e1434f8b750ef6 0x58c1f58609091a))) (q (q (w 0x1fc443088410532 0xc4028867f0f9e 0x6e002802d0036 0x6c26c824b055d) (w 0x85c5bb80708063 0x101c19c824f056a 0x14626c8521055e 0x11dc13784bd19e5)) (q (w 0xd4257807d03fa 0x16442bc8217012e 0x16f463c85c11ab6 0x79c26c85230496) (w 0xdc00d84bf000a 0x1a0448288ce80c3 0x1401b8061032a 0xc402e40618036)))) (q (q (q (w 0xc601b8061000a 0x17646781e71195 0xbcc1ec8457175d 0xa8427988a503fe) (w 0xb644d1852100be 0x13640f384bf017e 0x1bb41178725142e 0x1b6c551871b0f16)) (q (w 0x130457a8b3b0f2e 0x2b2c2e2849b032e 0x191c32987910e8a 0x14202fc56b087e) (w 0x17c44b80518196 0x140f3804f107e 0x17e01680310036 0x17c464811500ed))) (q (q (w 0x17e17e829100ba 0xb7416c82050139 0x1d145d382110192 0x1e4411b86db0e36) (w 0x194c157878b0f2e 0x15ac0cb843d07ce 0x18626c883f0c8e 0xc9c0588179103d)) (q (w 0xd9c2f685bb0f1e 0x93c15a8217036a 0xb427f82af0672 0x136401884bf000a) (w 0x1f7a033c6030036 0x4dc0a1806b083a 0x7fc26e8121053e 0x174405c808d0d1e))))) (q (q (q (q (w 0x2a8c0648acb103e 0x1b0c36d8745116a 0x1e2c3cb87910dda 0x10fc0b18653142e) (w 0x191c030889700ce 0x6c00281e7107e 0xbf41488031032e 0x1742b5805f05de)) (q (w 0x18d403b405f805a 0x17e00d805f1192 0x18c429082c7055d 0x65c25f800507ca) (w 0x6c26c802d0a22 0x18601882950c1a 0x20a403080511131 0x14600d800502ca))) (q (q (w 0xd0c2dd8367042d 0x1862ac84d90a42 0x229a028c01b00a2 0x123428c860b08ea) (w 0x8dc19c82c1056a 0x144425f8521055e 0xb40cb829909b2 0x6c02887f1000a)) (q (w 0x232c00d80610062 0x1402f867f00be 0x12fc47888ce8063 0x143408cb30036) (w 0x1401886830062 0x6e15889dc800b 0xc63bd88e704f5 0x147a028c4e30b79)))) (q (q (q (w 0x17e25384b908e2 0x2292030c4b905a1 0x61c01640679a5e 0x19d4002406d800a) (w 0x1c6002867900ba 0x4cc03dc11b0e19 0x23e03887f1005a 0xfd42be8041091d)) (q (w 0x1e641b6844d0362 0x2040c78779114e 0x181c14b82550552 0xb428180050c92) (w 0x40c35d89b08083 0x22dc0688049031a 0x2144ae88dd02b6 0x127c2ac89b7058a))) (q (q (w 0x2ec1f484730a76 0xb402088290496 0x1c4047805d1082 0x12540ab82ba8083) (w 0x2834162801f0b26 0xdb439e844d08e6 0x14020801f8496 0x1f3423c404180e2)) (q (w 0x236c24789c102da 0xa41ff8d5b0a92 0x141b6844d08e6 0x24d444c802980e2) (w 0x2cdc3fe40418082 0x2104324819106aa 0x1f3c24e82450ada 0x239c3bc819710c2)))))) (q (q (q (q (q (w 0x256459d83e91542 0x1430380810ef6 0xb4288808f0b32 0x256020880f00ba) (w 0x97c2f180ed0515 0xadc41480d10ab2 0x11541bc808b15f6 0x11c2908879114e)) (q (w 0x65c017886106da 0x2a844ac87790e46 0x1430380810ef6 0x10440785110b32) (w 0x1741f4802d00e2 0x352045c095011e 0x642be85bf0cae 0x144407e800504ea))) (q (q (w 0x34c04f4019805a 0x344421381c701ee 0xab44b0845f001e 0x259c19c80191052) (w 0xdb41ff88db02da 0x1664407802d005e 0x23c07e805d0082 0x1c40458899126a)) (q (w 0xbc04588990742 0x232c01680710082 0x66038807a801f 0x103429084fb1395) (w 0x130416b806d0086 0x1b6c3a28aa31676 0x1e2c3cb87910dda 0x110c20a86bf142e)))) (q (q (q (w 0xa4400286430ad6 0xb40cb883f05fa 0x79c0078037009e 0x1c3200cc0710032) (w 0x225c2018119004a 0x143f781730032 0x14338807103ce 0x19c40024019801e)) (q (w 0x47c41f4025801e 0x9dc22684550afa 0xce43cc809914ea 0x26a43c5860f0d7e) (w 0x73c329804707ea 0x190c016856b0886 0x3f40f38005001e 0xbe038836d0032))) (q (q (w 0xbd404f8ab10085 0x1bd42df87010a9a 0x27041a4853f0b1e 0xe143e6846508be) (w 0x123c3018291076e 0x10a020c36d07fe 0x15f411988fd1a22 0x155c2df8d1d158e)) (q (w 0xce402084791ab6 0x123c3a5816d12ce 0x10dc222874111b6 0x15ac35f8cc3085e) (w 0x3f40028643005a 0xdc1ff836d0032 0xbc44b86030052 0x66007807103ce))))) (q (q (q (q (w 0xa6c08c84470db1 0xffc00c873d0742 0x1c40f3802f112e 0x6600780050ce2) (w 0x36414982070011 0xbbc45180930c36 0x232402c823b0bf6 0x5401c80050ad6)) (q (w 0x6540cb800f00e2 0x26012802d0032 0x98429982310a49 0x2784002400f91da) (w 0x19ec00440198012 0x270c4074025800a 0x2df2014c019004a 0x23f400c80250816))) (q (q (w 0xb401485670b02 0x149a014c0050012 0x6401280290bfa 0x6600480050ce6) (w 0x62012c05b0631 0x1600280090cee 0x2a1a004cc5f08c1 0x3340b5401981b6)) (q (w 0x5f2014c60308b6 0x258c21987fd0dea 0x7342c98078805b 0x23dc491402f8bc6) (w 0x10e25b80048083 0x76c26c819d042d 0x11e00284a90a2e 0x13e002867f065d)))) (q (q (q (w 0x1660028675065d 0x11c4648681065d 0x13e002804f00b2 0xcba02cc1df0009) (w 0x16402388cb0d06 0x11e02788cf000a 0x752027c0ff0009 0x17fc00240598972)) (q (w 0x1b6298800480b7 0x12038c5350009 0xb94002407985ce 0x22e300800480f7) (w 0x12047c1a50009 0x12b400240938956 0x25e26a8004812b 0x1204cc4cf0009))) (q (q (w 0x15cc002409b899a 0x2a602182e0813b 0x12057c2eb0009 0x68400240b38a5a) (w 0x2e62698004816b 0x1205ec5710009 0x1dfc00240bf9262 0x32e54980048193)) (q (w 0x1a72069c7b10009 0x10c59240d58086 0x36e56e800481af 0x1206ecc530009) (w 0x313c00240e7984e 0x3de63d800481db 0x1207cc86b0009 0x334c00240fb9336))))))))) (q (q (q (q (q (q (q (q (w 0x3fe52d800481fb 0x12080ccdb0009 0x1e1c00241039a42 0x44e58880048223) (w 0x1208ac41b0009 0x27a4002411987e2 0x4763ea80048237 0x1208fca8d0009)) (q (w 0xd8400241218c5a 0x4a64638004824b 0x12095c51b0009 0x33dc002412d8fa2) (w 0x4ce2548004825f 0x1209bc96f0009 0x58400241398352 0x51640480048287))) (q (q (w 0x120a3c4090009 0x69c00241499372 0x53e35580048297 0x120a8c4690009) (w 0x6ac002415388d6 0x57624b800482b3 0x120afc5430009 0x67c002416188f6)) (q (w 0x59e245800482cb 0x120b5ccbd0009 0xed4002416d8b0a 0x5060a0800482e3) (w 0x120bcc4410009 0xf4002417d864a 0x61e16f8004807b 0x120c4c2c90009)))) (q (q (q (w 0x3a4002418f84a6 0x5ee0bd800481d3 0x120c8c1af0009 0x114c00241938822) (w 0xee021803a832b 0x12021c20f0009 0x236400241979532 0x66e5ee80048333)) (q (w 0x11a002c0570009 0x1bbc02a40479512 0x15e0c6809680ab 0x18bc071867b00b9) (w 0x38e53b832280bb 0x4ac17c89d10259 0x3a096c6270266 0x4da007c1330256))) (q (q (w 0x85a09bc08b011e 0x13641578115049e 0x1a0c006419d8256 0x67e33c8047033a) (w 0x7c405c41a193ee 0x23b409680b50a2a 0x4ac04581330252 0x6840ce8a2a825b)) (q (w 0x5ea0cfc19f119e 0x4c2094c129000e 0x31c05281a188fe 0x4a60958128818f) (w 0xdb408a815303c5 0x68e09984d90a42 0x75c00f803b0019 0xee0cf8671008e))))) (q (q (q (q (w 0x6962908129031d 0x1b84026804b00a9 0x1f3c15480d3021e 0x11c44c80bb10c2) (w 0x20a409488a71082 0x20a44078295101e 0x1fc4023889907d2 0x15633b800c809b)) (q (w 0x1540d28047009a 0x67c01d8671008e 0x317c0d085768077 0x23c05c83470346) (w 0x4dc04585290266 0x34e33e800c809b 0x67c01d81a3008e 0x3544ec8840821f))) (q (q (w 0x1f0c05d8aff045a 0x1a7c36b88e7162e 0x1de43c2877b11f2 0xcc3e783e90102) (w 0x3411f860d1132 0x203c14a80470346 0x26a06ac829009a 0x49c09882d71a96)) (q (w 0x229c217847f07b6 0x103409680c708ba 0xcc04581330256 0x11c44c81a3001a) (w 0x20a4026880f052a 0x43c06a87f102e6 0x24f201dc19f0076 0xec467819f003e)))) (q (q (q (w 0x31e01d89e0803f 0x4a445280171401 0x225c0cf80c71192 0x1fbc14988cf008e) (w 0xaa412a801f101a 0x5e01d8827107e 0x233c0cf81a51279 0x5e01d8017003e)) (q (w 0x145423f836b10cd 0xd940988866803f 0xec052873908fe 0x1252052c017033e) (w 0xec01a851f003e 0x7e00b819f097e 0x12e417b846d0441 0x4fc03a88a4806b))) (q (q (w 0xa8c15a883f01ea 0x12e417b8b490a3e 0x12fc02388970266 0x1fbc149808b119e) (w 0x5c026880d104e 0x182026c03b033e 0xec00f849506ca 0x146200fc017033e)) (q (w 0x5d44b3847f09ce 0x7e00b819f003e 0x11540c288811149 0x11441a5811c80eb) (w 0x134045801f018f 0x5c46787ef00ea 0xec0238897104e 0x12fc01a401f833e)))))) (q (q (q (q (q (w 0x5e00f819f002e 0x22c02380c70149 0x2b2200bc017003e 0x178c0e281190242) (w 0x213c3b3401f84be 0xee09083f50396 0xd0c00080ef11d5 0x36c0a98a35160a)) (q (w 0x1dc39e836d005e 0x178c02381330cee 0x248c3b3812b04be 0x19e404581670076) (w 0x19f400a402f8ce2 0x11c33f81a30077 0xcc2026c017005e 0x8fc4538b510c16))) (q (q (w 0x344ce80a70066 0x22c0b3819d0ece 0x72c0d6828b008e 0x97c2f182b10512) (w 0x1fc440783e90532 0x7c017804d1132 0x82a00fc017008e 0x72c3de818b0aaa)) (q (w 0x4ac0488767016a 0x1fc0a385e30266 0x97c365816f00fa 0xac40e480d2805f) (w 0x1b2c0b7802f0ce2 0x5c00f825f008e 0x108c2ac80a2803f 0x219c18287591692)))) (q (q (q (w 0x36c0a9817b0082 0x178c09988c906da 0x2c0eb8047112e 0x5c00f812b033e) (w 0x402005c08b02ce 0x22941fa800f109e 0x2c2d2856907ba 0x67c02388970fde)) (q (w 0x233c32180170256 0x63c49e400b803e 0x67c467800b02ba 0x2e00b801f0256) (w 0x3e2b483dd1149 0x263c46487ef133a 0x191c15881a301c6 0x225c2f1883f0016))) (q (q (w 0x7c4678017008e 0x2a240458167033e 0x17ac2ed80da8017 0x7e37e80a8802f) (w 0xbe19c8051010d 0xa32019c14b0ecd 0x229449984a708ea 0x1f3c03988288083)) (q (w 0x136005804790c2 0x126424a83f500cd 0x5c030405186da 0x1ce047815880cf) (w 0xd2c22783371a95 0x347407e81430226 0xba406281970cfe 0xe1407c803d07de))))) (q (q (q (q (w 0x219a03ac08b00f2 0x11fc02f8151032a 0x19fc340867500ee 0x22c038808f18be) (w 0x22400e407d80ea 0x954151847f139e 0x19c28f401d8016 0x5e41a1802f08ea)) (q (w 0x2cc41f801d00be 0x1a0433a8077094e 0x1fbc413880d0526 0x1f433f87cb10ba) (w 0x4e4089401d80ea 0x108c22783290696 0xba40628197013e 0xe1407c803d07de))) (q (q (w 0x22033c08b00f2 0x2612f8071011e 0x1d611381770589 0x33c00381d100fe) (w 0x18cc4ce80fd16a2 0x19fc33a82b103d6 0x2c12f862b0116 0x1e00e80670012)) (q (w 0x2c1200ec3ef0221 0x1dc02f8151032a 0x7433c868308fe 0x1c4047804318be) (w 0x129c0be401d8116 0x232c227803f0846 0x2d408981430696 0x3144148767032e)))) (q (q (q (w 0x3e401e8067019a 0x2c0458079070a 0x2264023880e807b 0x19e4158403f8016) (w 0xfc12f862b0516 0x1e1434f810501a2 0xf444c82410176 0x7440782990a16)) (q (w 0x1fc430483eb02c6 0x1e0058007119e 0x17942f585f30299 0x23c045816500e6) (w 0xf616b80b8803b 0xf7424d85590131 0x95432387170e7e 0x29d441f8bcb06f2))) (q (q (w 0x19fc3f78897114a 0x75c038808f003a 0x2c04580070c26 0x17942d68144807f) (w 0x11fc22a851f0a32 0xd9c1b8847d00c2 0x424024842906c6 0x9fc37386bd0e76)) (q (w 0x2324059883f04aa 0x6dc06c86750d02 0x58c03c843f0526 0x1d2023c00b07c2) (w 0x6240e8807f010a 0xa24033c00b0166 0x19d446484a50562 0x11c413825f0d02))))))) (q (q (q (q (q (q (w 0x19fc3f7880d114a 0x2c01f80070c26 0x268c2b083dc808f 0x1ac41f86470856) (w 0x1b0c0fd813500d2 0x2ec5e587170e42 0x225c40688a502c6 0x19fc3e5885d0fde)) (q (w 0x1c21f803f008e 0x2bc012403f8016 0x129451a8a030ece 0x60c41486790382) (w 0x10f452b87210d3e 0x7405888990826 0x23c0218c5f04e6 0x233c04582fb00e2))) (q (q (w 0xfc3f88007114e 0x95407940258016 0x20a40db8841008f 0x2c40788a70a16) (w 0x19c34188ca80d3 0x19e425282b10512 0x34ec44c806904be 0x9440782990a16)) (q (w 0xfc46787f1114e 0x582003c00b000e 0x961fe8063021a 0x1040bc8343005d) (w 0xfe1db80b300be 0xff401f82bf022d 0xa8c02f81788083 0x34407282830202)))) (q (q (q (w 0x19e00580b30c2a 0xfc23f82bf1771 0xdc0db83fd00ce 0x2c41f8255004a) (w 0x3040728040807f 0x1e3432985590202 0x1dc059803f0dc2 0x13c21f86750d02)) (q (w 0x19fc003883f0c8e 0xfc0758826807f 0x147201fc0070cfe 0x273c151805f0246) (w 0x1de403b88f9022a 0xc843188683094e 0x21042be829504aa 0xac41483e50a16))) (q (q (w 0x940758899006e 0xfc4678609009e 0xae2012c00b000e 0x90c2ac819b007a) (w 0x53c05f81610202 0x225c0458071011e 0xf641f8647009e 0xbc2dd84df01c1)) (q (w 0xd0c13180c1060e 0x36c05981010136 0x5a452e403f8116 0xd0c01f80c1005e) (w 0xa0a017c0b30202 0x23439481ff0032 0x1b6c0c6868f1546 0x2e447c86ed0856))))) (q (q (q (q (w 0x8405b878b0f2e 0xae4504865305ae 0x21743e5802f0ab2 0x13c44b83790116) (w 0x6dc41f82550c8e 0x7a00cc00b0166 0x634010856f0756 0x15140c08a110ca6)) (q (w 0x32c434d878b04e6 0x17cc04a86cd144a 0x1a0403b80190936 0x209c12a803d101a) (w 0x22c42e87cb087e 0x225c33a8379199a 0x229441f8647009e 0x19fc00380250c26))) (q (q (w 0x11451540198016 0x19fc33a80190006 0xe200cc00b000e 0x233c40781990d06) (w 0x2ad200fc019000e 0x15044e7868f0ebe 0x2dc3bc88f90856 0x49c4b186310042)) (q (w 0xac12a82950d06 0x21843e788290cf2 0x229c1bc843d07be 0x2c28581d71082) (w 0x37c0188b508043 0x18cc03b876702fe 0x12941588045144e 0x75c01081470cf2)))) (q (q (q (w 0x22c0278899003e 0x6446788a707be 0x2c00380250c26 0x1b402e820c800f) (w 0x11fc1114007800e 0x614253882f145e 0xe140c9815f01e2 0x19c449e401987fe)) (q (w 0x1c0c88019003f 0x9600e80368043 0x7e0038191003d 0x86428e82b303a5) (w 0x2c2a785490316 0xc543ff84988057 0xbc1b28012805f 0x46c06681130056))) (q (q (w 0x17c42fa85ed0712 0x5b450e81250052 0xffc0af807900b6 0x11c41e4013803a) (w 0x1e40c38825036e 0x298c32940298016 0x31409780c90ab2 0x18c43bd878d0052)) (q (w 0x2bf41f182990126 0x1e446487ed1146 0x7408184ff0c26 0x9ca014c00b05f6) (w 0x5ac2fa83890236 0x120418a402b80b6 0x3014032802f8a32 0x152407481d300fe)))))) (q (q (q (q (q (w 0x5f406484a50a9e 0xe9468e8b4f01fa 0x24c01580cd018a 0xa433e806110ce) (w 0x7c009842f0892 0x8417d801d004a 0x1e40af819107fe 0x50200fc00b000e)) (q (w 0x2a0c41940218672 0x28bc00b800c804b 0x20c2f684b30796 0x129c417847f00be) (w 0x5e00383f5030a 0x1bc24a86b50a79 0x11cc0738967013a 0xa6003836d00a6))) (q (q (w 0x3dc22682310a5d 0xc6005808b02a2 0x864d480010041 0x170c00083fb02f1) (w 0xdb41fa89a90672 0x105c413403d8166 0x23ac028815502ae 0xcb419b80ff08a2)) (q (w 0xce413189670a5e 0x4042dd8723048e 0x2f2c2ac87170282 0xc401e88a5039e) (w 0x1c03b836d0166 0x19c444b87ef0116 0x209a01fc00b003e 0x19cc01f40418526)))) (q (q (q (w 0x11cc0008028807f 0xbec01b8029800e 0xde0058077002e 0x50401682370045) (w 0x15642b785610ba2 0xecc0c0839d072e 0x1edc3a586d711ce 0x1de43c2877b1092)) (q (w 0xdc285808112c6 0x18243e284430176 0x5c012800700ee 0x288c2e040238016) (w 0x2c28580ad036e 0xf041188114805b 0x1645a886331932 0xb43ec82b1094a))) (q (q (w 0x1b5c0a483170092 0x49c3c280b105ae 0x1f5c285863112c6 0x110c04580230fca) (w 0x1c1b686090f8a 0xbec01480250166 0x8e0058077002e 0x50407d824703a1)) (q (w 0x3262012c00b0166 0x18cc012809d017a 0x165415884a500b2 0xbec01480230b32) (w 0x2c0038077002e 0x12c12b40238cfa 0x6dc06c81d904fe 0x5e4012402d8016))))) (q (q (q (q (w 0xac425280590c66 0x209c149802c806f 0x1a7c342879f006e 0x203438b872111f2) (w 0xbec45280291796 0x1f2c03b803d0c26 0x8c3f780bb10ba 0x7c003803f0f8a)) (q (w 0x6dc4b4402d8016 0x142432988270f16 0x8c440685690c66 0xf3c2cf817101a2) (w 0x17b425980610afa 0x20c28c86470bd6 0x129c417847f107e 0x1f1422183f5030a))) (q (q (w 0x7c01f8023000e 0xde005802d0b4a 0x8c440686330081 0x12cc030859f02e2) (w 0x11fc04185190bd6 0x6142538037105e 0x8c3f7800707ea 0xb42d2801f007e)) (q (w 0x20fc323800f0016 0x1f1401187ef005a 0x82007c01f007e 0x1034006870d06da) (w 0xd7c114400d800e 0x1c341b680b3149e 0xbea00fc007081a 0x1c464801f007a)))) (q (q (q (w 0x1c450a40218016 0x27d401a84508047 0x10340c284a70926 0x7a016c00702e6) (w 0x13c03b800d05f6 0x82006c6730016 0x3c027800d0ce6 0xbec00f803a801b)) (q (w 0x2c003804f005a 0x21d452c80228043 0xc440614023881a 0x32c013809b01fa) (w 0xcdc01a82f70aee 0x22c0b9840d0656 0x8417d801f000e 0x3c006804f005a))) (q (q (w 0x30407440278016 0xf140688117181e 0x11541288227044a 0x11fc26d8493058a) (w 0xd941b785a908a2 0x1e2c391840d06c6 0x8fc28487930e26 0x1e4438d8023101a)) (q (w 0x15a441f86470ca6 0x1f1422188a506f2 0x54309802102e6 0x13c01682fb003e) (w 0x2c003800f001a 0xd2c02b81e4806b 0x1ce418a84510092 0x22c2068027006a)))))))) (q (q (q (q (w 0x8fc28487970dae 0x1c6c011880d036e 0x1e441bc80a10936 0x1f1422186470ca6) (w 0xbec00f80150ad2 0xb4010883f114a 0x340078173009e 0x9ca013c00b000e)) (q (w 0x2d3c058896506fa 0x9c16b80af0736 0x1e5c36b808b036e 0x8c406823f0a12) (w 0x191c32987910e36 0x22941bc8569107e 0x840b987c50886 0xb417d801f002a))) (q (q (w 0x1c007800d009e 0x1ec03040278016 0x323404385f703e6 0x92411381970722) (w 0x16409e8633144e 0x97c0a382b1094a 0x1c6c0118027104e 0x191c1bc86530f22)) (q (w 0x15a4010883f114a 0xbec221801f002a 0x13c006802d0f8a 0x3c20681730116) (w 0x232a006c00b000e 0x233c00381910cee 0x19dc01c400f801a 0x3446780070062)))) (w 0x2b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,132507057758304),(1,12282306713),(2,70124412913683782075195495),(3,97),(4,14429905065),(5,102),(6,2031741),(7,16644743295),(8,9224196288506055606368),(9,8117526768014685356128),(10,16644382847),(11,968390476573909104),(12,118211795206240),(13,1107986124989816958),(14,1745065),(15,132505379848345),(18,1085497263844024416),(20,132504440086654),(21,14497259668),(22,118211728318590),(23,4827760720455761751634105332645984),(25,9003029014405652299900),(33,15570722940),(38,6715173355710228799513),(39,1745049),(42,131955623452793),(44,120408805195872),(54,2040041),(56,1908905),(59,16107864176),(60,1745093),(67,11678236816),(69,245),(71,1384613),(73,1925347),(75,1099008066618687652),(76,1099008067021586596),(89,1974505),(90,1351843),(107,6572233603521273688340375928119321),(110,9003056043150711890053),(111,930968390707657572950611763241),(118,132507057733756),(143,801734203301724323),(164,1099010816002031812),(167,11342651539),(175,14698586208),(176,11812544665),(185,10805780576),(194,122609975935072),(203,15234908292),(224,824256600089108606),(233,819750800968704103),(252,12013568124),(284,56831393235257454468591100340338352213),(288,113646849008262828349915161),(307,824251651346907232),(323,104465886920854),(327,56494745666941290762334324301154730004),(341,64684246725421799683858528),(344,12819292286),(345,12819226750),(357,7261360160768445546259188925120516),(365,31243388796151727228964185787021157419203038486548),(381,14362927207),(412,16174686366),(414,12544182333624451440660),(415,1044953874564694152),(438,16174948448),(506,14564384864),(509,990912328974860384),(511,14564368480),(518,14563876960),(533,1860043274912604195),(548,121510330736736),(567,122606217838688),(575,12818972798),(594,16577388670),(595,16577650814),(601,16846250110),(652,130856783429758),(686,1891573973084069947),(690,93696104717478324525588505),(717,596757829656150286651995512928),(793,135252682399910),(806,124834135071056535090585620),(847,3547417),(875,3547433),(879,19607897928538539447156311339269521416),(913,3383639),(933,3383655),(947,89070240825468),(958,3449209),(993,89464680084048367610699781),(1073,1463728159052103746),(1082,761196308224704608),(1139,3416405),(1148,3383607),(1188,2454463747326441790830877889462292),(1193,12544177830023884120084),(1236,972895730971959392),(1242,16712007776),(1282,89467041551042968243478536),(1306,1107986125325230224),(1405,12618117933655130808342),(1410,128657491853436),(1564,131407545991345),(1583,127554691563665),(1665,89070710726780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2395781 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x170c00083fb01d9 0xdb41fa89a90672 0x281416240018166 0x42c068815b050e) (w 0xc5c2cd8049020e 0x229c4a982d70292 0xdb4059800105f6 0x2c05d808b000e)) (q (w 0x1a7c36b88e700aa 0x13412087850ef6 0x54407850b0532 0x1824007889907d2) (w 0x2c00687f1119e 0xacc024802e801f 0x47c12a81d30dbe 0x15240db80d91082))) (q (q (w 0x129404b88290a9e 0x7e43b385f7016a 0x2c406680c5074a 0x2c1404984b30056) (w 0x4c1f182990892 0x7417d88a7101e 0x1e40af83ff0032 0x343f888cf0c12)) (q (w 0x2c003800f0116 0x18cc07680248027 0x13415884a500b2 0x5c17d8029101e) (w 0x3c3f888cf00ee 0x340098899000e 0x129c1e740158016 0xb6a00bc3f5030a)))) (q (q (q (w 0x29c00b88a706f2 0x3742b280cf0156 0x1fc444c80bb1052 0xa3c57d401780e2) (w 0x21c06883790276 0x240e0828b114e 0x239c2ae8017094a 0x1dec3be88f90e46)) (q (w 0x182400382410ef2 0x4c44c83e90176 0x233c00a85070fe2 0x2104021808b04e6) (w 0x23c62f847f001a 0x26005800f00e2 0x4451a85eb0065 0x1294133801b0382))) (q (q (w 0x317c00482971052 0x1c038808f0086 0x22c00687f1119e 0x218c06b4009801e) (w 0x15741658949067a 0x6b43e1864d0856 0x1d2c36b88e71082 0x1dec3be8633047e)) (q (w 0xac425287790f0a 0x203c14c804d01be 0xfa400a85070012 0x3c00988990176) (w 0x182443087cf0fe2 0x26005800d119e 0x1c00f800105f5 0x60058009001a))))) (q (q (q (w 0x34467804f00aa 0x30e428c400f8012 0xcfc15e846f0132 0x21d400282ab032e) (w 0x23c0a7806302c2 0x5cc206800300e2 0xb417d808b000e 0x2c004800f009e)) (q (w 0x9b4135811e8007 0x2bec06881171a06 0x89c112851908aa 0x11fc16282510456) (w 0x1dec39188e70472 0xc40780df0ef2 0x4453807707b6 0x3c0278899005a))) (q (w 0x1824004840d02e6 0x2c003800d119e 0x403689b48003 0xe) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h14 h22 h58 h64 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1027 22),Z2261,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u71 Z327 71),Z4126,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1366,Z2463,(R u64 Z3278 64)⟩,⟨Z564,(R u100 Z1847 100),Z2648,Z3644⟩,⟨(R u65 Z843 65),(R u57 Z2080 57),Z2811,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1149 7),(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,(R Z1472 u30 30),(R u57 Z2497 57),Z3352⟩,⟨(R u14 Z602 14),(R u37 Z1879 37),(R u100 Z2679 100),Z3715⟩,⟨(R u90 Z899 90),Z2145,Z2856,Z3889⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4063 u93 93) u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1201,(R u14 Z2347 14),Z3105⟩,⟨⟨(R u90 Z469 90),Z4158,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u96 Z1640 96),(R Z2567 u58 58),Z3452⟩,⟨(R u7 Z722 7),(R u101 Z1933 101),(R u37 Z2712 37),Z3775⟩,⟨Z948,Z2194,(R Z2910 u128 128),Z3928⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4099 u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 (R u90 Z1270 90) 121),Z2406,Z3255⟩,⟨Z520,(R Z1735 u36 36),Z2616,Z3574⟩,⟨(R u14 Z769 14),(R u101 (R u71 Z2000 71) 101),(R u22 Z2762 22),Z3823⟩,⟨Z988,Z2230,(R u121 Z2934 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1070 u69 69) u86 86) u93 93),Z2265,(R u57 Z3001 57)⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R Z1389 u92 92),Z2472,Z3318⟩,⟨Z571,(R u100 Z1857 100),Z2654,Z3651⟩,⟨(R u65 Z853 65),(R u121 Z2100 121),Z2832,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4048 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1163 71),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1566,(R u121 Z2516 121),Z3386⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u101 Z1890 101),(R u100 Z2683 100),Z3721⟩,⟨(R u90 Z910 90),Z2161,Z2882,Z3906⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u96 Z1225 96),Z2366,(R u57 Z3118 57)⟩,⟨⟨Z481,Z4162,Z481,Z481⟩,(R u37 (R u1 Z1672 1) 37),Z2583,Z3477⟩,⟨(R u71 Z736 71),(R u101 Z1938 101),(R u101 Z2729 101),Z3783⟩,⟨Z956,Z2214,(R u57 Z2922 57),Z3932⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4114,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u94 (R u90 Z1319 90) 94),Z2412,(R Z3259 u128 128)⟩,⟨Z526,(R u100 Z1753 100),Z2627,Z3579⟩,⟨(R u96 Z790 96),Z2051,(R u22 Z2768 22),Z3830⟩,⟨Z995,Z2239,(R u121 Z2938 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u22 Z1098 22) u30 30),(R u100 Z2269 100),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z363 71),Z4134,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1393,Z2483,Z3325⟩,⟨Z577,(R u100 Z1863 100),Z2662,Z3670⟩,⟨Z868,Z2112,Z2837,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4055 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1174 71),Z2330,(R Z3076 u58 58)⟩,⟨⟨Z440,Z4150,Z440,Z440⟩,(R u96 Z1586 96),(R u121 Z2529 121),Z3403⟩,⟨(R u14 Z661 14),(R u101 Z1896 101),(R u100 Z2687 100),Z3752⟩,⟨Z921,Z2167,Z2892,Z3919⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4091,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1231 u86 86),(R (R Z2380 u78 78) u126 126),(R u121 Z3143 121)⟩,⟨⟨Z493,Z4166,Z493,Z493⟩,(R u101 (R u65 Z1698 65) 101),Z2590,Z3509⟩,⟨(R u71 Z746 71),Z1957,(R u101 Z2738 101),Z3791⟩,⟨Z966,Z2220,(R u57 Z2926 57),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u94 (R u90 Z1333 90) 94),Z2420,(R u64 Z3265 64)⟩,⟨Z535,Z1763,Z2640,Z3593⟩,⟨Z802,(R u100 Z2056 100),Z2780,Z3839⟩,⟨Z1000,Z2252,(R u121 Z2942 121),(R Z3958 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1137 7),(R u37 Z2281 37),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z368 71),(R Z4138 u126 126),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1414,(R Z2487 u128 128),Z3336⟩,⟨(R Z596 u92 92),(R u100 Z1868 100),Z2675,Z3708⟩,⟨Z880,(R Z2141 u58 58),Z2845,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u22 Z1183 22),Z2340,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u14 Z451 14),Z4154,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1598,(R Z2562 u58 58),Z3433⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 (R Z1904 u69 69) 101),Z2691,Z3760⟩,⟨Z935,Z2172,Z2901,Z3924⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4095,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u57 Z1251 57),Z2388,(R u64 Z3221 64)⟩,⟨Z503,Z1729,Z2594,Z3527⟩,⟨Z754,(R u37 (R u7 Z1974 7) 37),Z2753,Z3801⟩,⟨Z974,Z2224,(R u121 Z2930 121),Z3943⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1362,Z2434,(R u64 Z3270 64)⟩,⟨Z544,(R u100 Z1799 100),Z2644,Z3632⟩,⟨Z811,(R u57 Z2067 57),(R (R Z2804 u86 86) u126 126),Z3858⟩,⟨(R Z1020 u92 92),Z2256,(R u121 Z2974 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1028 22),Z2262,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R u71 Z328 71),Z4127,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1367,Z2465,(R u64 Z3281 64)⟩,⟨Z568,(R u100 Z1848 100),Z2649,Z3645⟩,⟨(R u65 Z845 65),Z2086,Z2813,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1151,(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1553,(R u57 Z2499 57),Z3382⟩,⟨(R u14 Z605 14),(R u37 Z1880 37),Z2680,Z3716⟩,⟨(R u90 Z904 90),Z2148,Z2858,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4064 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 Z1213 96),(R u14 Z2348 14),(R u57 Z3106 57)⟩,⟨⟨Z470,Z4159,Z470,Z470⟩,(R u96 (R u94 Z1646 94) 96),Z2568,Z3458⟩,⟨(R u7 Z725 7),(R u101 Z1934 101),(R u37 Z2714 37),Z3776⟩,⟨Z950,Z2195,(R Z2911 u128 128),Z3929⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4100 u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 (R u90 Z1271 90) 121),Z2408,Z3256⟩,⟨Z522,(R u100 Z1749 100),Z2618,Z3575⟩,⟨(R u14 Z771 14),Z2011,Z2764,Z3824⟩,⟨Z992,Z2233,(R u121 Z2935 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1073 u69 69) u86 86) u93 93),(R u100 Z2266 100),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z340 7),Z4131,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1390 u92 92),Z2474,Z3319⟩,⟨Z572,(R u100 Z1859 100),Z2656,Z3661⟩,⟨Z859,(R u121 Z2102 121),Z2833,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1165 71),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z422 65),Z4147,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1577 u32 32),(R u121 Z2519 121),Z3388⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 Z1891 101),Z2684,Z3722⟩,⟨(R Z913 u86 86),Z2164,Z2886,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,(R u96 Z1226 96),(R Z2376 u126 126),(R u57 Z3123 57)⟩,⟨⟨(R u90 Z482 90),(R Z4163 u126 126),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2586,Z3483⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),(R u101 Z2732 101),Z3784⟩,⟨Z958,Z2217,(R u57 Z2923 57),Z3933⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4115,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u94 (R u90 Z1320 90) 94),Z2414,(R Z3260 u128 128)⟩,⟨Z529,(R u100 Z1754 100),Z2633,Z3586⟩,⟨Z791,Z2052,(R u22 Z2771 22),Z3833⟩,⟨Z996,Z2242,(R u121 Z2939 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4034 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u22 Z1101 22) u30 30),Z2272,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z365 71),Z4135,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1402,(R Z2484 u128 128),Z3327⟩,⟨Z587,(R u100 Z1865 100),Z2665,Z3701⟩,⟨(R u22 Z871 22),Z2117,Z2839,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4056 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1175 71),Z2335,Z3086⟩,⟨⟨(R u14 Z441 14),(R Z4151 u126 126),(R u14 Z441 14),(R u14 Z441 14)⟩,(R u96 Z1588 96),(R u121 Z2532 121),Z3410⟩,⟨(R u14 Z670 14),(R u101 Z1898 101),Z2688,Z3753⟩,⟨Z922,Z2168,Z2895,Z3920⟩⟩,⟨⟨⟨Z178,Z4092,Z178,Z178⟩,Z1235,(R (R Z2381 u78 78) u126 126),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z496,(R Z4167 u126 126),Z496,Z496⟩,(R u101 (R u65 Z1703 65) 101),Z2591,Z3512⟩,⟨(R u71 Z748 71),Z1958,(R u101 Z2740 101),Z3792⟩,⟨Z968,Z2221,(R u57 Z2927 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u90 Z1338 90) u92 92),Z2424,(R u64 Z3266 64)⟩,⟨Z538,Z1765,Z2641,Z3608⟩,⟨(R u96 Z803 96),Z2057,Z2791,Z3840⟩,⟨Z1002,Z2253,(R u121 Z2943 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1139 7),(R u37 Z2291 37),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z369 71),Z4139,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1417 u26 26) u32 32),Z2488,Z3337⟩,⟨(R Z597 u92 92),(R u100 Z1869 100),(R u100 Z2676 100),Z3710⟩,⟨(R u22 Z883 22),(R Z2142 u58 58),Z2847,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1189,Z2341,(R Z3102 u92 92)⟩,⟨⟨(R u14 Z453 14),Z4155,(R u14 Z453 14),(R u14 Z453 14)⟩,(R Z1605 u93 93),(R Z2563 u58 58),Z3436⟩,⟨Z705,Z1905,(R u100 Z2692 100),Z3762⟩,⟨Z944,Z2179,(R Z2906 u128 128),Z3925⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4096,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1253 57),Z2389,Z3231⟩,⟨Z509,Z1731,Z2606,Z3534⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),Z2754,Z3805⟩,⟨Z977,Z2226,(R u121 Z2931 121),(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4123,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1363,Z2435,(R u64 Z3272 64)⟩,⟨Z545,Z1817,Z2645,Z3635⟩,⟨(R u1 Z830 1),(R u57 Z2070 57),(R (R Z2805 u86 86) u126 126),Z3859⟩,⟨(R Z1021 u92 92),(R u100 Z2257 100),(R u121 Z2975 121),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u22 Z1032 22),(R u100 Z2263 100),Z2999⟩,⟨⟨(R u71 Z330 71),(R Z4128 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,Z2468,(R u64 (R Z3289 u32 32) 64)⟩,⟨Z569,(R u100 Z1849 100),Z2651,Z3647⟩,⟨(R u65 Z847 65),(R u121 Z2093 121),Z2819,Z3864⟩⟩,⟨⟨⟨Z61,Z4046,Z61,Z61⟩,(R u71 Z1158 71),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨⟨Z410,Z4144,Z410,Z410⟩,Z1564,(R u57 Z2503 57),Z3384⟩,⟨(R u14 Z609 14),(R u37 (R Z1888 u5 5) 37),(R u100 Z2681 100),Z3718⟩,⟨(R u90 Z905 90),Z2150,Z2859,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4083,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1215,(R u14 Z2349 14),(R u57 Z3111 57)⟩,⟨⟨(R u90 Z476 90),(R Z4160 u126 126),(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2574,Z3465⟩,⟨Z728,(R u101 Z1936 101),(R u37 Z2719 37),Z3778⟩,⟨Z952,Z2196,(R u57 Z2920 57),Z3930⟩⟩,⟨⟨⟨Z188,Z4101,Z188,Z188⟩,(R u121 Z1276 121),Z2409,Z3257⟩,⟨Z523,(R u100 Z1750 100),Z2619,Z3577⟩,⟨Z776,(R u100 Z2048 100),Z2765,Z3827⟩,⟨Z993,Z2235,(R u121 Z2936 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1080 22),(R u100 Z2267 100),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z341 7),Z4132,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1391 u92 92),Z2476,Z3321⟩,⟨Z573,(R u100 Z1860 100),Z2658,Z3663⟩,⟨Z864,(R u121 Z2106 121),Z2834,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1169 71),Z2325,Z3050⟩,⟨⟨(R u65 Z428 65),Z4148,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u96 Z1584 96),(R u121 Z2523 121),Z3390⟩,⟨(R u14 Z654 14),(R u101 Z1892 101),(R u100 Z2685 100),Z3724⟩,⟨Z917,Z2165,Z2888,Z3914⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,Z1227,(R (R Z2378 u78 78) u126 126),(R u57 Z3124 57)⟩,⟨⟨(R u90 Z486 90),Z4164,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u37 (R u1 Z1678 1) 37),Z2588,Z3486⟩,⟨(R u71 Z740 71),(R u101 Z1940 101),(R u101 Z2734 101),Z3786⟩,⟨Z961,Z2218,(R u57 Z2924 57),Z3934⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z4116,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u94 (R u90 Z1331 90) 94),Z2415,(R Z3261 u128 128)⟩,⟨Z531,Z1755,Z2638,Z3589⟩,⟨(R u96 Z794 96),(R u100 Z2054 100),(R u22 Z2772 22),Z3835⟩,⟨Z997,Z2250,(R u121 Z2940 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u22 Z1102 22) u30 30),Z2276,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z366 71),Z4136,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1403,(R Z2485 u128 128),Z3328⟩,⟨(R Z593 u92 92),(R u100 Z1866 100),(R Z2668 u36 36),Z3706⟩,⟨(R u22 Z876 22),(R Z2138 u58 58),Z2841,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4057 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1177,(R u14 Z2336 14),(R Z3099 u128 128)⟩,⟨⟨Z444,Z4152,Z444,Z444⟩,(R u96 Z1589 96),Z2537,Z3427⟩,⟨(R (R u14 Z675 14) u30 30),(R u101 Z1899 101),(R u100 Z2689 100),Z3754⟩,⟨Z924,Z2169,Z2897,Z3922⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,(R u57 Z1248 57),Z2382,Z3211⟩,⟨Z497,(R u101 (R u65 Z1704 65) 101),Z2592,Z3514⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101),Z3793⟩,⟨Z969,Z2222,(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1341,Z2427,(R u64 Z3267 64)⟩,⟨Z540,(R Z1787 u36 36),Z2642,Z3613⟩,⟨(R u96 Z804 96),Z2061,(R (R Z2801 u86 86) u126 126),Z3841⟩,⟨(R Z1017 u92 92),(R u100 Z2254 100),(R u121 Z2944 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1146 7),Z2299,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1469 u30 30),(R u57 Z2490 57),Z3338⟩,⟨(R Z598 u92 92),(R u100 Z1870 100),Z2677,Z3712⟩,⟨(R u90 Z892 90),(R Z2143 u58 58),Z2850,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4061 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1194 22),(R u14 Z2342 14),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z455,(R Z4156 u126 126),Z455,Z455⟩,(R u96 (R u94 Z1634 94) 96),(R Z2565 u58 58),Z3437⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),(R u100 Z2693 100),Z3763⟩,⟨Z945,Z2191,(R Z2907 u128 128),Z3926⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,(R u57 Z1254 57),Z2394,Z3237⟩,⟨Z512,Z1732,Z2610,Z3536⟩,⟨(R u14 Z759 14),(R u101 (R u71 Z1997 71) 101),(R u22 Z2757 22),Z3820⟩,⟨Z979,Z2227,(R u121 Z2932 121),Z3947⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4124,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1364,Z2457,(R u64 Z3275 64)⟩,⟨Z546,(R u100 Z1845 100),Z2646,Z3641⟩,⟨Z833,(R u57 Z2074 57),Z2806,Z3860⟩,⟨(R Z1022 u92 92),(R u100 Z2258 100),(R u121 (R u90 Z2976 90) 121),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1062,(R u100 Z2264 100),(R u57 Z3000 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4129 u126 126),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1388 u92 92),Z2470,Z3317⟩,⟨Z570,(R u100 Z1855 100),Z2652,Z3649⟩,⟨(R u65 Z851 65),(R u121 Z2096 121),Z2830,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1161 71),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z415 65),(R Z4145 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1565,Z2511,Z3385⟩,⟨Z638,(R u101 Z1889 101),Z2682,Z3719⟩,⟨Z906,Z2156,(R u64 Z2873 64),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1217 96),Z2356,(R u57 Z3112 57)⟩,⟨⟨(R u90 Z480 90),Z4161,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2580,Z3472⟩,⟨(R u71 Z733 71),(R u101 Z1937 101),Z2722,Z3780⟩,⟨Z954,Z2203,(R u57 Z2921 57),Z3931⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4102,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u121 Z1277 121),Z2411,(R Z3258 u128 128)⟩,⟨Z525,(R u100 Z1752 100),Z2626,Z3578⟩,⟨(R Z783 u32 32),(R u100 Z2049 100),(R u22 Z2766 22),Z3829⟩,⟨Z994,Z2236,(R u121 Z2937 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3997 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1083 22),Z2268,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z342 7),Z4133,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1392 u92 92),(R Z2482 u128 128),Z3322⟩,⟨Z576,(R u100 Z1862 100),Z2660,Z3665⟩,⟨(R u22 Z865 22),(R u121 Z2109 121),Z2836,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4054 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1172 71),Z2329,Z3052⟩,⟨⟨Z436,Z4149,Z436,Z436⟩,(R u96 Z1585 96),(R u121 Z2525 121),Z3401⟩,⟨(R u14 Z657 14),(R u101 Z1895 101),Z2686,Z3733⟩,⟨Z919,Z2166,Z2889,Z3918⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4090,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u96 Z1228 96),(R (R Z2379 u78 78) u126 126),(R u121 Z3142 121)⟩,⟨⟨(R Z488 u78 78),(R Z4165 u126 126),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u101 (R u65 Z1692 65) 101),Z2589,Z3508⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),(R u101 Z2736 101),Z3789⟩,⟨Z964,Z2219,(R u57 Z2925 57),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4117,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u94 (R u90 Z1332 90) 94),Z2418,(R Z3262 u128 128)⟩,⟨Z532,Z1758,Z2639,Z3591⟩,⟨(R u96 Z801 96),(R u100 Z2055 100),(R u22 Z2773 22),Z3837⟩,⟨Z999,(R u100 Z2251 100),(R u121 Z2941 121),Z3957⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,Z1129,(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z367 71),Z4137,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1404,(R Z2486 u128 128),Z3335⟩,⟨(R Z595 u92 92),(R u100 Z1867 100),Z2674,Z3707⟩,⟨(R u22 Z877 22),(R Z2140 u58 58),Z2843,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4058 u93 93),Z88,Z88⟩,Z1182,(R u14 Z2339 14),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u14 Z447 14),Z4153,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1597,Z2541,Z3432⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 Z1901 101),(R u100 Z2690 100),Z3756⟩,⟨Z926,Z2170,Z2898,Z3923⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,(R u57 Z1250 57),Z2383,(R u64 Z3220 64)⟩,⟨Z499,Z1712,Z2593,Z3515⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),Z2748,Z3795⟩,⟨Z970,Z2223,(R (R u57 Z2929 57) u58 58),Z3940⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1353,Z2430,(R u64 Z3269 64)⟩,⟨Z541,(R Z1788 u36 36),Z2643,Z3620⟩,⟨(R Z806 u78 78),Z2064,(R (R Z2803 u86 86) u126 126),Z3854⟩,⟨(R Z1018 u92 92),Z2255,(R u121 Z2945 121),(R Z3983 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1148 7),(R u101 Z2304 101),(R u121 Z3029 121)⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,(R Z1470 u30 30),(R u57 Z2493 57),Z3339⟩,⟨Z599,(R u37 Z1873 37),Z2678,Z3713⟩,⟨Z894,Z2144,Z2855,Z3888⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4062 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1195 22),(R u14 Z2345 14),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u14 Z458 14),Z4157,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u96 (R u94 Z1635 94) 96),(R Z2566 u58 58),Z3439⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),Z2700,Z3774⟩,⟨Z947,Z2193,(R Z2909 u128 128),Z3927⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4098,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u121 (R u90 Z1265 90) 121),Z2404,Z3251⟩,⟨Z519,(R Z1734 u36 36),Z2615,Z3572⟩,⟨(R u14 Z762 14),(R u101 (R u71 Z1999 71) 101),(R u22 Z2760 22),Z3821⟩,⟨Z980,Z2229,(R u121 Z2933 121),Z3949⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4125,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1365,Z2462,(R u64 Z3276 64)⟩,⟨Z555,(R u100 Z1846 100),Z2647,Z3642⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),Z2807,Z3861⟩,⟨(R u22 Z1025 22),(R u100 Z2260 100),(R u121 Z2980 121),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
