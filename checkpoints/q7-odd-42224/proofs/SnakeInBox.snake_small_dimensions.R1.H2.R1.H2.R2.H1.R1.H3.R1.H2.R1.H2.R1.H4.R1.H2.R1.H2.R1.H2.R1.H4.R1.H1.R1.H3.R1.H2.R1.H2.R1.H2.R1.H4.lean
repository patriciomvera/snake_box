import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 286725) (lf 62125695688745) (lf 8265145767599913156766) (lf 3506535)) (node (lf 82209907429036952849055752) (lf 103916399665325) (lf 139104396091621) (lf 105563317338136)) (node (lf 121506572230805) (lf 98531217821735768159698950) (lf 1843393) (lf 102266661453876)) (node (lf 1368103) (lf 14765695172) (lf 3424567) (lf 117661166649416))) (node (node (lf 73735) (lf 103366241058964) (lf 1925283) (lf 3391869)) (node (lf 99516339658901) (lf 35738356244535) (lf 62129856897071) (lf 100066027552796)) (node (lf 12819095707) (lf 114362699776136) (lf 3178761) (lf 12214362166)) (node (lf 26940786663461) (lf 53332287348809) (lf 3506497) (lf 16107044943))) (node (node (lf 79791760605864921497911300) (lf 1482905) (lf 57731273498665) (lf 11543830572)) (node (lf 84023517438318590189256710) (lf 140200551866543) (lf 13577312605488510795824) (lf 98967321215016)) (node (lf 8265006124671624773784) (lf 5167947789) (lf 3375385) (lf 116560715481146)) (node (lf 58827831861283) (lf 68725987057755) (lf 3260747) (lf 131955757547606))) (node (node (lf 1187975) (lf 35738222026797) (lf 1925291) (lf 15033171975)) (node (lf 720660063086346376) (lf 46734412161093) (lf 69826438225983) (lf 98967589650476)) (node (lf 55528088969251) (lf 1958095) (lf 3375401) (lf 126456722931776)) (node (lf 90673421238059478307602444) (lf 139103322218701) (lf 3277151) (lf 139654083887216)))) (node (node (node (lf 548899) (lf 62125695672361) (lf 53332689952801) (lf 3260783)) (node (lf 11879587985) (lf 139100906021037) (lf 132507057627309) (lf 13892780056)) (node (lf 8117414157133615939732) (lf 1035945575865442438) (lf 3195139) (lf 12080242740)) (node (lf 56628003282983) (lf 120960574849172) (lf 3359035) (lf 131954818023496))) (node (node (lf 1122439) (lf 170428463505430) (lf 13134568226422339960868) (lf 3383707)) (node (lf 98966516727957) (lf 69823350956087) (lf 69826438291503) (lf 109961632350236)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 3195149) (lf 117659958689846)) (node (lf 57727649128487) (lf 53332287332377) (lf 3227973) (lf 17046683727))) (node (node (lf 1155085) (lf 864791196094234776) (lf 62129454227529) (lf 12214919222)) (node (lf 963857191877664902) (lf 1581121) (lf 1024101) (lf 11274838056)) (node (lf 2617548835) (lf 14832738501) (lf 3490073) (lf 126456320278586)) (node (lf 102815948431523) (lf 68725987057741) (lf 3342673) (lf 126458870415456))) (node (node (lf 1302663) (lf 33539064438813) (lf 68727060930661) (lf 16107044871)) (node (lf 10404368998033204142098) (lf 97926090784102505085681668) (lf 1720444884026638398) (lf 11543273516)) (node (lf 55528357437477) (lf 62128917192781) (lf 3522857) (lf 13422362691)) (node (lf 8707709974640019669132) (lf 139103053717661) (lf 3408225) (lf 8707709974640019669132)))) (node (node (node (lf 2483101701) (lf 62125695639569) (lf 12986944727638820388896) (lf 3441009)) (node (lf 15944596496403) (lf 103915996946589) (lf 139104127393965) (lf 125354526933016)) (node (lf 1302559) (lf 99135164195684672269221896) (lf 3293443) (lf 123157382692916)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3195197) (lf 14228774996))) (node (node (lf 1122313) (lf 104465886920854) (lf 1612349146718330950) (lf 3506559)) (node (lf 17044108140563) (lf 69823216705591) (lf 1974385) (lf 117658213859356)) (node (lf 35736342732825) (lf 1794255) (lf 3260687) (lf 131953610063926)) (node (lf 10920940888539839889416) (lf 6376104027) (lf 3408201) (lf 125358553464916))) (node (node (lf 9887797121270329483268) (lf 1414164371814563866) (lf 13282160193960349040712) (lf 1105987)) (node (lf 18143619751945) (lf 1441187619047702576) (lf 827445) (lf 116559507521576)) (node (lf 11476967587) (lf 15906480269) (lf 3277083) (lf 12885450816)) (node (lf 129205167022243) (lf 123709890978005) (lf 3539285) (lf 126459138850916))) (node (node (lf 927837191354318982) (lf 35738221912093) (lf 62129722466349) (lf 17046683655)) (node (lf 1286173) (lf 125908377215173) (lf 2089201) (lf 117659287601196)) (node (lf 55528894341157) (lf 62128917192721) (lf 3309867) (lf 15301640259)) (node (lf 7449468971) (lf 53332690034775) (lf 3514795) (lf 7449468971)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 1925349) (lf 3252619)) (node (lf 29139004497941) (lf 9298023808194401697948) (lf 9298226494919463764140) (lf 139648178307096)) (node (lf 10805829787) (lf 114362699792580) (lf 3482023) (lf 138550545711156)) (node (lf 127005875298467) (lf 14430027926) (lf 3375425) (lf 15301640271))) (node (node (lf 22541666230281) (lf 1499305) (lf 16040911047) (lf 10469212167)) (node (lf 47830836387863) (lf 69823216672799) (lf 62129722695729) (lf 131951865233436)) (node (lf 35736342700049) (lf 5436448837) (lf 3457297) (lf 12482797626)) (node (lf 1400875) (lf 14967070875) (lf 3539273) (lf 139652204838996))) (node (node (lf 139271) (lf 103366643761306) (lf 1630363545496281130) (lf 14227767303)) (node (lf 10330573011789929414664) (lf 1441187618913386528) (lf 16980484285) (lf 126455112319016)) (node (lf 1400995) (lf 909391) (lf 3391779) (lf 116561118134336)) (node (lf 59926403915789) (lf 139103053766813) (lf 3490135) (lf 131956831289446))) (node (node (lf 2214731785) (lf 68723570745373) (lf 132507057873069) (lf 94568200896536)) (node (lf 51131384569877) (lf 1630279) (lf 2072801) (lf 131952938975276)) (node (lf 125905692598437) (lf 1744981) (lf 3309873) (lf 17046683715)) (node (lf 11745452199) (lf 69825498701855) (lf 3539301) (lf 11745452199))))) (node (node (node (node (lf 548869) (lf 62126769446959) (lf 9371954918371161129118) (lf 3539303)) (node (lf 11879456909) (lf 103916399665309) (lf 132507057823949) (lf 10201096216)) (node (lf 88521223348365) (lf 127008023060679) (lf 1144052859925168320) (lf 105565196386356)) (node (lf 30239321546787) (lf 120960574849172) (lf 3473719) (lf 123158724870216))) (node (node (lf 188423) (lf 1499191) (lf 128658297356450) (lf 3416479)) (node (lf 117108525703317) (lf 69823350956091) (lf 69826572574767) (lf 102265050841116)) (node (lf 14966579355) (lf 630851) (lf 3227913) (lf 109963377180726)) (node (lf 22542605918217) (lf 53332287348761) (lf 3522881) (lf 16107823216))) (node (node (lf 110512261177481) (lf 1581225) (lf 62129454243913) (lf 12080021511)) (node (lf 84023517546408279781031942) (lf 140200551866527) (lf 13577312605488242360368) (lf 100066832859176)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 3408153) (lf 117660227125306)) (node (lf 10994736874783114616866) (lf 53332555816989) (lf 3342667) (lf 138552827412566))) (node (node (lf 1302673) (lf 35738222026781) (lf 1941613) (lf 15033491552)) (node (lf 1269787) (lf 55530505183301) (lf 210015244632158) (lf 100067101294636)) (node (lf 55528357404707) (lf 1712209) (lf 3424553) (lf 131954281152576)) (node (lf 130303739125901) (lf 139103322218653) (lf 3318163) (lf 139654889193596)))) (node (node (node (lf 9518817198302440767492) (lf 62126769446957) (lf 12986944728738600517664) (lf 3285391)) (node (lf 1812111379) (lf 139100906021021) (lf 139104127590605) (lf 116558433779736)) (node (lf 8117414157133615939724) (lf 1646665) (lf 3227907) (lf 13893009460)) (node (lf 56628540153895) (lf 1540282755513507910) (lf 3391803) (lf 138551887888456))) (node (node (lf 1237127) (lf 170427993604118) (lf 130307497435301) (lf 3408255)) (node (lf 116558702772373) (lf 69823350956079) (lf 110620845065368920025317422) (lf 10469629980)) (node (lf 35736342749209) (lf 1695949) (lf 3162383) (lf 123157516910646)) (node (lf 26940786647049) (lf 48933972287513) (lf 3227975) (lf 17047347326))) (node (node (lf 24740957921293) (lf 1531963) (lf 62129454227497) (lf 12483354682)) (node (lf 1253401) (lf 35738356260913) (lf 1024085) (lf 109962437656616)) (node (lf 2885984291) (lf 15906480325) (lf 3522841) (lf 131953878499386)) (node (lf 129204227498147) (lf 53332555702301) (lf 3375445) (lf 131956428636256))) (node (node (lf 1433735) (lf 35738221977645) (lf 62129722662957) (lf 16107233392)) (node (lf 102815008792731) (lf 97926681079912863791333380) (lf 17114587327) (lf 109962706092076)) (node (lf 29139809902597) (lf 62128917192777) (lf 3162411) (lf 14227767363)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 3440993) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 15101305041) (lf 3457393)) (node (lf 29138736029715) (lf 139100905971885) (lf 9298240007368016167116) (lf 126454038577176)) (node (lf 4228112411) (lf 99135754527523827993837576) (lf 3326211) (lf 125356405981236)) (node (lf 88859811084653856798556166) (lf 14899929286) (lf 3244349) (lf 14362992726))) (node (node (lf 22541666164741) (lf 12282405017) (lf 1612349146718330918) (lf 3539327)) (node (lf 30238247673875) (lf 69823216705583) (lf 62129856946257) (lf 123155772080156)) (node (lf 53328528777241) (lf 1925327) (lf 3293455) (lf 138550679928886)) (node (lf 10920940892388331929608) (lf 6376087579) (lf 3424585) (lf 126458065109076))) (node (node (lf 95118293082253) (lf 104466222637226) (lf 7449976939) (lf 13422362631)) (node (lf 48930482233353) (lf 1441187619047702560) (lf 696373) (lf 117659019165736)) (node (lf 1351843) (lf 663631) (lf 3326235) (lf 109964048269376)) (node (lf 1053937981860438178) (lf 139103322218715) (lf 3359063) (lf 131956697071716))) (node (node (lf 1187857) (lf 68723839311917) (lf 68726792429613) (lf 17046757502)) (node (lf 33537319477269) (lf 125908377247941) (lf 2089185) (lf 123156845821996)) (node (lf 99517413499043) (lf 101553310987325458780586000) (lf 3391789) (lf 15435874371)) (node (lf 7449468967) (lf 69825498701915) (lf 3539297) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 33538661720085) (lf 1876131) (lf 3449251)) (node (lf 46731190542357) (lf 9298023808194401632412) (lf 1957999) (lf 92369446043676)) (node (lf 12819112095) (lf 936859236700815496) (lf 3522821) (lf 139650057355316)) (node (lf 6715398561535624495238) (lf 122060220711062) (lf 3408193) (lf 15302516836))) (node (node (lf 40133852274697) (lf 1499289) (lf 15503777959) (lf 10470088732)) (node (lf 47832447000599) (lf 106115691405495) (lf 62129722499121) (lf 138548935098396)) (node (lf 53328528744465) (lf 6241787981) (lf 3490065) (lf 109963645616186)) (node (lf 32438747504683) (lf 122060556427418) (lf 3162443) (lf 123159664394326))) (node (node (lf 253969) (lf 104466155389082) (lf 1941739) (lf 14228185172)) (node (lf 10330573015638421454856) (lf 565315) (lf 16980353213) (lf 131952670539816)) (node (lf 1351717) (lf 1712335) (lf 3424547) (lf 117660629778496)) (node (lf 90671650296583557193433100) (lf 123709890928845) (lf 3539287) (lf 138553901154406))) (node (node (lf 3288473609) (lf 95509714830349899919687708) (lf 139104127639781) (lf 98966247473176)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 2072769) (lf 138550008840236)) (node (lf 125906229469349) (lf 51132995510293) (lf 3391797) (lf 13422420040)) (node (lf 16040452267) (lf 105784551419033653416149022) (lf 3359079) (lf 16040452267))))) (node (node (node (node (lf 286739) (lf 35737416605737) (lf 1843297) (lf 3211625)) (node (lf 10805715081) (lf 139100906021045) (lf 132507057823917) (lf 109961363914776)) (node (lf 121506572181645) (lf 963883583378350214) (lf 3162371) (lf 12080144436)) (node (lf 56627600613411) (lf 14765695124) (lf 3506487) (lf 125357748158536))) (node (node (lf 319495) (lf 34638307581975) (lf 1876069) (lf 3539325)) (node (lf 117110136316053) (lf 35738356211759) (lf 69826438324327) (lf 105563585773596)) (node (lf 14966579351) (lf 745549) (lf 3326217) (lf 13893025846)) (node (lf 57727112241189) (lf 48934106505241) (lf 3547567) (lf 16912449615))) (node (node (lf 110512261243017) (lf 1581209) (lf 62129454243881) (lf 12080701492)) (node (lf 118209782210711) (lf 9371810785588751483038) (lf 13577312604388730732592) (lf 102265856147496)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 3424537) (lf 123157785346106)) (node (lf 10994736881380318601250) (lf 53332555767885) (lf 3178833) (lf 139652339056726))) (node (node (lf 1433745) (lf 68723839311931) (lf 62129722712165) (lf 15301927012)) (node (lf 32437673631771) (lf 55531042054213) (lf 210015244632126) (lf 102266124582956)) (node (lf 29140078370853) (lf 53331750395977) (lf 3457321) (lf 138551351017536)) (node (lf 6936768500368374268044) (lf 139103053717709) (lf 3342687) (lf 6936768500368374268044)))) (node (node (node (lf 1335431) (lf 35737416572945) (lf 12986944728738600452128) (lf 3309935)) (node (lf 1812127763) (lf 106115557138605) (lf 139104127590573) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 44535120437257) (lf 3252619) (lf 116560312827956)) (node (lf 30239724199971) (lf 1540282755513507862) (lf 3506491) (lf 139651399532616))) (node (node (lf 1368199) (lf 1396149973036613654) (lf 129757741613220) (lf 3441023)) (node (lf 116560313385109) (lf 69823350956063) (lf 8855513644349823500462) (lf 13892812828)) (node (lf 53328528793625) (lf 1794253) (lf 3211535) (lf 125356540198966)) (node (lf 10920688686960707141640) (lf 53332287234073) (lf 3342663) (lf 117661971955796))) (node (node (lf 24740957888517) (lf 1414164371881812010) (lf 57731139051561) (lf 12885426183)) (node (lf 18143619768341) (lf 35738356260897) (lf 1024053) (lf 11274936360)) (node (lf 2886000675) (lf 13758931085) (lf 3195163) (lf 138550948364346)) (node (lf 129205167038635) (lf 68725987057693) (lf 3391829) (lf 138553498501216))) (node (node (lf 1695903) (lf 35738221977629) (lf 68727060930637) (lf 16912449543)) (node (lf 120409073885339) (lf 117111747322053) (lf 140203706269886) (lf 13892943916)) (node (lf 55528894308389) (lf 53331750363153) (lf 3195179) (lf 14362001475)) (node (lf 3288719399) (lf 9298167940976811278492) (lf 3473761) (lf 3288719399)))) (node (node (node (lf 4630618117) (lf 91882494582086001678942224) (lf 1013431976714698912) (lf 3482023)) (node (lf 46730922074131) (lf 139100905971869) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 6375596059) (lf 99135754527527676485877768) (lf 3350935) (lf 126455917625396)) (node (lf 88859811120685952352403462) (lf 122060220711062) (lf 3277117) (lf 15033172047))) (node (node (lf 40133852209157) (lf 1499317) (lf 1612345848116068390) (lf 10200743943)) (node (lf 47830433718291) (lf 69823216705567) (lf 62129856946225) (lf 125354795368476)) (node (lf 53328528777233) (lf 1925339) (lf 3326223) (lf 139650191573046)) (node (lf 10920940892388331913224) (lf 14967087323) (lf 3457353) (lf 131955623329876))) (node (node (lf 112711552966797) (lf 104466222637210) (lf 7315742763) (lf 13422878792)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 2072701) (lf 123156577386536)) (node (lf 11476983971) (lf 647239) (lf 3391773) (lf 12885549120)) (node (lf 1417261) (lf 139103053766869) (lf 3424599) (lf 138553766936676))) (node (node (lf 3288473613) (lf 68723839311901) (lf 59930162339885) (lf 85772107743256)) (node (lf 33537319477261) (lf 125358017413317) (lf 2089153) (lf 125355869110316)) (node (lf 125905692565667) (lf 101553901283135817486237712) (lf 3522861) (lf 16107044931)) (node (lf 11879702699) (lf 69825498701911) (lf 3391845) (lf 11879702699)))) (node (node (node (lf 78582687194285503361908741) (lf 1387141674136010772) (lf 1925351) (lf 3187075)) (node (lf 29138736029701) (lf 9298023808193998979228) (lf 69826572574827) (lf 94568469331996)) (node (lf 14966595743) (lf 110514207752328) (lf 3547567) (lf 102266795671606)) (node (lf 8486285992611741450374) (lf 53332287348821) (lf 3440961) (lf 15435874383))) (node (node (lf 40134926016521) (lf 1581237) (lf 130857387475110) (lf 11274616839)) (node (lf 47832446984211) (lf 105015911309471) (lf 13577312605488510992464) (lf 139648446742556)) (node (lf 53330676293657) (lf 7315529805) (lf 3211543) (lf 12482895930)) (node (lf 32438613270563) (lf 1810525) (lf 3195211) (lf 125358687682646))) (node (node (lf 385041) (lf 1548349) (lf 15906726059) (lf 14362001415)) (node (lf 10330573015638421438472) (lf 581699) (lf 139104060407996) (lf 138549740404776)) (node (lf 24741763391523) (lf 1695943) (lf 3227943) (lf 123158187999296)) (node (lf 90673421238059478307651620) (lf 139103322218709) (lf 3277149) (lf 139653412798566))) (node (node (lf 5435957257) (lf 95509714816837451367415836) (lf 130307900350637) (lf 100065759117336)) (node (lf 85837127663781805736230924) (lf 98530627489893313900199942) (lf 1974497) (lf 139649520484396)) (node (lf 125906229502117) (lf 6241820693) (lf 3359031) (lf 13893173320)) (node (lf 1450033) (lf 123710025195735) (lf 3424615) (lf 1450033))))) (node (node (node (node (lf 548883) (lf 26941055115281) (lf 53332690051153) (lf 3391851)) (node (lf 14026940553) (lf 103916399599773) (lf 139104396091565) (lf 10201194520)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 3187075) (lf 109963242962996)) (node (lf 30239724216359) (lf 14295793812) (lf 3522871) (lf 126457259802696))) (node (node (lf 581639) (lf 170428463505446) (lf 59930162274341) (lf 3359103)) (node (lf 117110136348821) (lf 35738356211743) (lf 69826438324271) (lf 10469531676)) (node (lf 1318945) (lf 876611) (lf 3178765) (lf 116560447045686)) (node (lf 26940786663433) (lf 53332287332425) (lf 3178821) (lf 16913129596))) (node (node (lf 756688309946753158) (lf 1384601) (lf 57731273269289) (lf 12214255623)) (node (lf 819742003801809030) (lf 9371810785588483047582) (lf 1085498367919390896) (lf 105564391079976)) (node (lf 1335331) (lf 15906513101) (lf 3473689) (lf 125356808634426)) (node (lf 102816082665643) (lf 53332555767837) (lf 3211601) (lf 125359358771296))) (node (node (lf 1695889) (lf 68723570860085) (lf 68727060930667) (lf 15436144742)) (node (lf 32437539397651) (lf 46734143692805) (lf 210015244501054) (lf 105564659515436)) (node (lf 24741763391493) (lf 62127843418185) (lf 3506473) (lf 139650862661696)) (node (lf 8707709976289488486564) (lf 121510330736797) (lf 3375457) (lf 8707709976289488486564)))) (node (node (node (lf 1327238) (lf 62126769446953) (lf 12986944728738332016672) (lf 3375473)) (node (lf 1220629) (lf 139101174472885) (lf 130307497500845) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 99135754527527676485877828) (lf 3285391) (lf 117659824472116)) (node (lf 56628540137507) (lf 1540279456911376406) (lf 3522875) (lf 14227767375))) (node (node (lf 1630343) (lf 12819292311) (lf 1892455) (lf 3473791)) (node (lf 1237015) (lf 34638576148511) (lf 9372026984762365821102) (lf 116558702215196)) (node (lf 53330676293663) (lf 1925325) (lf 3244303) (lf 126456051843126)) (node (lf 10920940892388331929636) (lf 1794139) (lf 3375433) (lf 123159530176596))) (node (node (lf 9887797112474236461060) (lf 1414164371881811994) (lf 62129453998121) (lf 12886007872)) (node (lf 18143619768329) (lf 11806208975238779502624) (lf 827477) (lf 13892911144)) (node (lf 1306066984232058915) (lf 15906611405) (lf 3244315) (lf 139650460008506)) (node (lf 129205167055019) (lf 105181121517887267174711324) (lf 3424597) (lf 139653010145376))) (node (node (lf 1695919) (lf 68723839311925) (lf 68727060930605) (lf 16912539772)) (node (lf 119857371906203) (lf 125907840344261) (lf 2089213) (lf 116559775957036)) (node (lf 55528088969221) (lf 62127843385361) (lf 3260715) (lf 15033172035)) (node (lf 7449485359) (lf 1826911) (lf 3490145) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 8855301943827497287824) (lf 1892581) (lf 3539313)) (node (lf 15944596496389) (lf 139100905906333) (lf 9298240007368015970476) (lf 138548666662936)) (node (lf 6375596055) (lf 99135754527527676485861384) (lf 3449251) (lf 131953475846196)) (node (lf 127004935774371) (lf 14899929238) (lf 3350935) (lf 15034081376))) (node (node (lf 40134925950981) (lf 1581239) (lf 13208364209916567142438) (lf 10201653272)) (node (lf 30238650343447) (lf 69823216672815) (lf 62129856716849) (lf 126454307012636)) (node (lf 53330676293661) (lf 128657491869900) (lf 3408145) (lf 105565599039546)) (node (lf 792726454291169416) (lf 14832853147) (lf 3490121) (lf 138552693194836))) (node (node (lf 112160656195725) (lf 855787295844155546) (lf 7449960491) (lf 1695879)) (node (lf 10330573015638421454868) (lf 1441187619047604256) (lf 1711436585126035516) (lf 125355600674856)) (node (lf 1368227) (lf 778319) (lf 3440925) (lf 13893107776)) (node (lf 33538393350181) (lf 121510733455517) (lf 3473751) (lf 139653278580836))) (node (node (lf 5435957261) (lf 68723570810909) (lf 132507057873125) (lf 92369177608216)) (node (lf 51129237020685) (lf 125358554316997) (lf 2072817) (lf 126455380754476)) (node (lf 125906229436579) (lf 8855446076609906966672) (lf 3178801) (lf 16912449603)) (node (lf 12819243183) (lf 53332690001951) (lf 3424613) (lf 12819243183)))) (node (node (node (lf 1105927) (lf 12685058197) (lf 1892515) (lf 3219847)) (node (lf 46730922074117) (lf 1564735) (lf 69826572574823) (lf 98966515908636)) (node (lf 10671579287) (lf 114362699792520) (lf 3383707) (lf 105565330604086)) (node (lf 1384489) (lf 48934106603545) (lf 3473729) (lf 15436734566))) (node (node (lf 40134926082057) (lf 1482921) (lf 62129454243941) (lf 11275395112)) (node (lf 47832447049751) (lf 140200551866551) (lf 13577312605488510992432) (lf 94569274638376)) (node (lf 53330676293649) (lf 5436448781) (lf 3277079) (lf 13893058618)) (node (lf 58827831877675) (lf 53332555817045) (lf 3244363) (lf 126458199326806))) (node (node (lf 9961593105864873607174) (lf 35738222026805) (lf 16040943787) (lf 14362402902)) (node (lf 10268893333) (lf 1613893) (lf 2089087) (lf 139649252048936)) (node (lf 29139809902627) (lf 1827023) (lf 3260711) (lf 125357211287616)) (node (lf 90673421184014633310388236) (lf 123709890928797) (lf 3211615) (lf 138554572243056))) (node (node (lf 5436219409) (lf 95509714830349899516968988) (lf 139104127639725) (lf 102264782405656)) (node (lf 88521223397525) (lf 98531217785703672605851654) (lf 1974465) (lf 100067638165556)) (node (lf 1026915284316102818) (lf 12544200349672429617172) (lf 3408183) (lf 116561655005256)) (node (lf 35737416622121) (lf 140202699612375) (lf 3457383) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a060c02301810d161ad8344808f00a4023437786b60dda064c02b0191031e01580c6833b00b40ce44ad86c212b20cdc02d0335100e1af8402895f0d84257440186be1002463c101118d22de1af88b6905b00ac416494f81760e32298c53100bd2536071810a8a1314240054629811e04222c7c2e5062516262d2858e83ef18a42c44089811207da4a5c46303d111f6247847d066d142e074800b0a16153a4a4c3ef072500160748005038517ee31485fb086101c639f8070928f0be41cc494587de250e24d84ec9283121449fc179085910de0c5849f086d24f624f843287370c0c1cd45078a0e169a298c60b0a6124ee20b8748868b0d141bb493982da1bd249bc7450e9e0fd43a14935815e08aa499c28712630734129492f882e1b5a496c36106ba10f2495c667001d24a620b875e924f05c40b286d6924b00b4017843c88e711cc23787d2924700ac0074921882e1cb248fc36b0989247620b87c89237105c3df40718c9601c248cc0af122f0fbc1cb491587e20e2a282c61d0a0a002a2d4c6190b51148e30c85228bab011419045178816145c2ea49138afa036a2e1c7f905a50ca62e18328922323ec40382d2921f0a04110490d82da112c0da490b81b6234c16c490989a61c6a483c8010fad24161b68314920717ac20842cf85420b3c480c80711f523f618f843d006223f247fc0b701661ff247ec181036523ee05d822891f30bec21a48d9875a23922a5c3ad11b1151630d85448a3b14742a5452d8a5a017a3f8c2fb0861147e28f80bb0fe115962ce8581119d146628c856491ef017c2e2861d0a5523d63ff81b48ac7186c2b148f382fa0882478c09b11b123be40b841091db13e43e748eb836a0b5c3ffc7ff0ac523a61b5813d062e0b5c473c7ff0b6523961b5841091c7098c47145bf8b7e0ca2471c13105a523862b286150a8d237e1d4813d01ad23761d382e506fd236609988d891b70eac46cc03f01b9235e0b381b48b830984168450f8652143c2e048d5815e21e22a4c5f10a91234e3ff854491a3113c1b58314919f062c11348cd8046009411548cb8882062c0d748c98316111c0d845d38c52174a463c3b701dd0ff61fe8392918b105c35a48c385520b42460c63b100122fe31d88bd883e003a2ddc3030725141e28385bb0651064624f83f509d1063e0c8818f0ff922ee10983710989051612a83b909d9050624f84450fdd018e0a08063028922e603d807905ad22de09183b90805173e30d85ce916b0ac411448778392094a15ec0eb057a0952177c2ef10ed22ce23184dc8b7b16f419448b1814e2232457c28104a922b6130874c91571f3413986f285830b04161807091530ac43b348a783920962452c0a31119228e154874e91430e6432f489f87ea139a070c0a301c1227626986d0913709ac12f86e49087210c2fd4899872e1a3244bc4cd0d7522560e481e691270a2c12a489189a613343db488f84d609bc37d488d87d20e12445c421066d222614f8254910f21ec38684cf0e25221620b86d891070a4c440c17304411556311855490ff217c16c487d89a61a2a177c871063a0c7c177837690f7134426987b090f30c0c1cc487785ee0c7c18e82ed06ed015e0f281e706a2015a43ac02d001d07de0fb811b00e121ce327880090e30d6c1ae831e90df13ec3d345f58c4617d21a1c64510010bde18f831d06860bda28bc5170bd521b626886d690d7105c3494869882e1c52433c4d10d2114f629e854d8c3e1532432c59b0ae7188c2b9466b8cd6003a431c4d10d812186322800e90bf08742bd859a90bb1904007456d8a7a187c2b6485b8c6e2002407c80f0aa921661498857891a137242ac6c709f61b72429c65b0f2201c2428c64f001d17de30d85f6909f192c007456f8aa2182c2b7484d8e0613ec38c455f8c16157a40cc81905a1212e31382d490930a8440448479062179a422c34905e9210e314860e908308a406b857d8afa18a42a0483f80be0ca4296861f0b7920f619a83ec90770b7c1c3483985a6201c114483787be0e121eec3dd0709205e2d085ef8be217ba310c6210c4617a2401c65510061e2c2648816906b12fc27188239062183a40cc4e50c4f206431345a38b46208c27345fd8c3617f22c3c51d0b0d20ce071824e906318a4313482f8bfa186c316482184a60564007480390061c1c27b84ef09f213ec120823f046a1e243c687830ea61a143658723041e0aa409e882105ad20b608f80c6905703b41dd48298a3e174c1c6482787ea102a412c13105b1200e26888029047147431948218b32147c2be86270452139c05780bb07de0e5c3c0481f8c5a160630d8580903b18b430d85d49037105c3c348198c52166240bc8010f09205602f80410a5618742904813814e088229ac5ad0a2b017c28a853490230f441ed8336901f188c2cd480d8c461882405c6290bf52026102818b059e089c403c599100b18a42be48038f0a1954400c41b001d1ffe30d859c8ffb002c02f85090c3e14b2286c00b0a17143428547fb89a21e123fcc51d0b451fde05782288b9b188c2e647f5811e08823f9c00b0652142c30c85be8a27002c28a85128fe315f4114457b8c4615ea2bbc05f042a14ac30e85768fdf062c21947ed87b20fac19b47eb817e0fdc1c643cb86d20f2c20847e987860fc420547e785e20e023f2c20b05a1) (ReplayFast.packedGroup 6 0x16cc47d88cf116a139c35886b7015e0fbc43c83950d520be401f88d08cb70a8404d813111c616642ce88050a8a23ec46788db0cb6198e3e187db0f16259c1d486630f99259e46a80d68cb7026c09882a111c616742a288db0b32201447d88cf0b4217bc2cd85cd09f213bc4b3896f07521eec3e4865b0f9d25be04d80dd01ae00cc01c896f078e10441bf835305b6195a4b7c76f0f2a195a4b3c13101361e043c183a9078e237c48c840a92cb1d0434587b70d5e0a8447185990b3a201441885b311f6233c3d687b309ee1ed427c84ef0f5e1ee445a84e7015e0fbc43c83950efe0be44aac03f075a234242ac18712c906f6126824f09ce06f41d9850a84d3153c074404d84d201344b3885512aa1ccc27d871e92ab25541d4896d0eca14043e6496d89f613e43ae496b89f61b9a4b3c69712c713ec340495592aa256c4268963047a1d924b1c4fb09f213bc3a887550d4a1d9c3ae809b078e04cc4aec96712ba258c05d875a92cf0ac40188969100a259c45a49698b96179c1bf841106430b7c1b1832092cf00e401988050caf089c32b8965830623fa4b1c2b112ba03740578541100a233c43c876092c3133c3ea495f899e1d7a4aec0d90afa22d24aac9550d4a13ec35d495b8e6e13ec3a649558136255c3c587650a0213fc3e689550fbd25662c2855b071d255e04d84fb09f213dc3a9875d0ec625561e381330a960dac481c5451205209e26285630c2106361aa853506010136134818d009a1b8c39986c30cfa1a8441383a909f21caa413c20502620b642d085ef0b3a151404d80d712aa13e4277872b0e6a0f1c4134955815e1ca427c872b078e245c2054739899e1cb2026c18d009a1ce433a86bb07521cf627c86b28e731cf433b86dd07521ce2462c20b09891cf639e86fb0cf20ea427c86f28e7b081439e86970cfe0a841688599100a233c34984f90d1e0e9c1ce86850d1a13bc32d86988e7b0ea40dd863b8e9a13e43a241bb840a04c416c8599100a0ea41d582a1109206ec1d4839f0c761f0c3e687db0cc713cc32d87e28c770e7c1d48229015e13e43dd88790f9106ee3c584f90f0506364aa869d04c21a8a026c663009a1a7435186750d361aec10282a105a2166440288fb119e1ac435b84ef0cb61af2026c30b0c761afc36286cd0d9219dc36e82a111c6026c09885990b36167440281f70aaa151406b80dd016e231402681bb102a0634113404d809a1cf2462c04b0e7b03f41e3873989f21b5231dc63b0cf21a5c33f86830c6a1a1c10282a105a216642d0880503ee20c42f7865709f213dc347869509de0f1c09b83cb0d321044205824d07f20fcc272837108ae20fa31dc09b0262053c37282a111c616642ce88050a8a23ec46780d70de2235437b414f829e0a84154874d0a6713bc3a7414f8262026c10282d90b3a151406e80390066035c2cd859903ee053c3bb87a50e9a14cc0dd414f813604c410282d90b3a151406b80dd007200cc2cc8805029e18ec0c182268c771cf439c865711fd053e098809b040a0b642ce854501ba00e401980d70b4217bc2cd85cd0b32201432b863b030605740de814e8c7702dc05988c509f218ea462c09b078e10441bf835305b623fa331c6630d3a1a8c33a869b0d521aec1028261054200fc16885990b3a20142b188cf0d6e13dc35c844f036a05a446246638cc6255613182710dc9198e33186bf0d8a1b3436486cb0cee0a84471809b026216642ce81f70a8a035c06e8035007606ec0a385e2837723fc0dd824c8cc72554331869692ab026c098895192a20a84372873b040a00fc16c895391a603724a8c2d30b32166c2ce88050a8a035c06e8033007e00e43b4877b0dd61cec32b88ff0a67060c0ae81bd0a65198e33c867f0d0a081415082d10b4217bc27c868f078e13dc09b841106d61a52134c7410e1a09a4393465f80960db4295465b91aa22d2134c6ef0da21abc134868b0c1608f43ac82a10262202420f87b28caf061c11346558d9a1b243fe463b8ede1e5433087fc8c6f080c233883e8c470edc12c461f8d3605b435a461d8392182a30dc663001d1866337800e8c2b18dc00746138c92003a305c65b001d182632f800e8c0f18ec00745ff8cca003a2f8c673001d178e31f800e8bb3195400745bd8cae0cda2dbc02f001d0c261ae8308860b0d74182430786ba0c1a2cbc657001d0c061aa830085ff0d5417f42fd86aa0bf2180c2dd06010bfe16e82fe85fb0b7417e45538b2e154a292c5970a49017e2f1805e8017178c00545b58c1618222aec6190ab916ae30c85aa8b4b187c2de45098c3e14222c8c61f0b2114a630f85288a37187428d456b8c3a15aa00ec5a5003915a62d285688aeb16942ba414f8c36053a2d9c61b0b65116631184588a67188c299458b8c46162a295c5f10a55156e2f885d88ab317c42db452f8c2a14ba29dc6150c2514e630a85fe8a6f18542da44598c0e11620a7c55b029d14ce2ac814e810314dc040452f8a720202295c53b0101017e299805e8a3714ac02f45118a5e017a00ec51b0039002e288800a91ff008c47f48f1874e23c2424c261109120560108814929f0e7c4a74195804a06520c9c02503250dd61a9837485d70b6c17544ab86b212aa1fdc35707f50ba616d82e8808300840204301804e0c0217fc02705fd0bf601382fc86e70d4c1b940c38046)) (q (ReplayFast.packedGroup 6 0x6f402d854a800300043db40d3883e1862068c03f041e113c47440cd89ca09440f8845700be183425540c191ce0c5a000c2a10d2e000435d81310136238c2cc859d100a151447d88cf11b6198a000c29103aa0a8434b87a7000223ec46787c30fb603043f184f309e21f343ef813d0752083c16b859d0b4215142d985ef0b6a1e2c1818967011e043c029804705dd030615088cf0fb623ec3e187a50eee19b445a8227015e061c43c878b017a1f3427e87df041e113c06083ab007e02dc15080cc817b0a8445a80af027a02f4060c2d70b3220c448b84e6817b0eac01f82a1044e061c45a80b7119e23ec10681a90a96063404f85b0809b14dc2a3400185421a5c402859900021f8c27984f10f9a25443ef40018b0218b440285990b0a156c2c185370a3215fc2e6858b05421a5c3d287770cda139427383ef009a1f3427e84150fbe0d8c10784a3093e127416b812b0272146c02f85310a2a169c2b885e10b5a00041fd8329073e02ec1c782ff007e113c1708316809b160431682a109ce139440285990b0a15242bf858b01e21a5c3d2866d027a0ea41fc83f305ae08340ff805f0a6215c42a8808b04a2115c0e181470c3100de02680e7006e1d0433f84f909de13dc3a2874f0e9604f4154820f0c5100de068868b054200dc2c0862d09ee1a54277869909ca127c349841f0c2900de27b8695041e13bc34c84f90d1e1a1c31a86830542075446788b5044e1a4c05781870306034c31986310c5e1fe42c485590ab614ec16b813f025e017c29885150a2215c429f85ad018202f41ce83f50a1a0e2c17f844f06d600dc1738316818302bc34680c110f202343428251089e0dac0e184550989034e277869909f21a3c27383ef07ea2262068c4f709de13e414b81d5072a0a842bf85830b0a20142c0858b0b9a146429b85490ab61664316858f01a21f3c4a887e081a30a8407884e509ce0d64068813d07520fe41f982d7041a07fc107866900be14c42b885510116094422b81c3028e19aa045c0e9011602cc06b40d186b20a84330876f0f96083c251849f093a0b5c09581390a36017c29885150b4e15c42f085ad00020fec194839f01760e3c17f803f089e0b841b3831680030c941d883b304a2070c0008183029606b40d7803f01a6034422582eb06fd163e3d789510f690e5627b84ef09f20a8447d88cf072a1ee43e287cf0fba1f8409e820f09ba0b5c231848d0b3a167c2d087d70a8a158c2d9853b0bde112c25f85b5098a126c3c68363060623f21cac2a1119e23ec27b84f9116a089c46680af016e061c32083950b1e04f41d482d7041a083c0d481a7031a1e843ba87c10fb2215443c809f0f1216c606e82e70a8e14dc189458f8542089c0c388b5016e02bc46688cf11f61dbc3ca87bb0f921f2c43c820f0f060b5c01f83ab089e033609c80cd0a9614c40c682e70bc20c4c2d785b110621734273837f07620fea1cac4f70b3216742cf88310b6614ec27284e707de192c1f984dd07520d64231848d072a083c24e83970eda1ef422584c511760da441f43958f821f643e98879072a1e2417c803f089a163a325c4f9072e1eea320c7af0f6a1eb43d9813d041e21e416b877f0b32167401f83ad106216cc27388d107de0be41ca410b854219643b5878f0d5e1ee413188e30b3220140fb8831116a152c113824d09ca02cc02e818308ae002e00585710385039e073804d8216013229ec2a90a65045e09e85b48217045c085802b005e1904325820504c20a841688599100a23ec450411781e219e433f820504c20a841688599100a20c427c868f09de1a6445a84e70cb6045c1fa83f3011a03a429e80c0821713e427784f70cae0a8408589650dc21c34388871b0e2e16642ce85a1040a098409e88050a8a16cc2f782cf101222d42da870f0e2a02bc43c87068caf1b943a087450e9e1d2c102813d055218a616b85990b3a1684402880b0a8a16cc2f781410e9216d439d85df91f608a446a87428b6b0ea401f844f06d6236c18b837b0821042e14a8223054225942cc859d0b3e20140fb88310a8a23ec467862902161ee43e287cf0fba04f41d4830312ce023c084882d116e0e52085c2a1119e23ec45a88cd044e139427380af016602dc0c3810b0de221e437b410b86b203c410282610cb6093407183b3037e042c07480490aa215342da85310bbe12ac01c81390a5e0dc41fd4629854225942cf853b0b32201414a86570c521bf43e7878d0fc21374102836b089e118c26249658ada1bcc37c8951827a083c16b462985420a5445a88fb015e25943c086f10f760eac130865b027a038c314895092cb0e6449bc3071067107c2db465b840a0984168824f0b16166a32bc2a10dde1ebc3bf820504c204f41d682d112a2166404781f7106604222e0c805119d15b610285c0809b088c026454b8562195c45a40e792ca07542a586970cfe19d4150826309f213bc27b868f0d321a5410788c30b3220140fb8831116a089c127824d09ca139c0c3818301ce039422b81c307ea15b4060454b8cb61a8c3a6809b026213e427784f70e8a1d3c3a583a9078e0aa410782d70b32166c2ce85a1101617342a285ef02820dfc2a580dd0822102c3a482df0e7600c41b1893706370c0c18d465b8542196c35d84f909de13dc35986bd0d7204f41d4820f05ae16642ce88051062) (q (ReplayFast.packedGroup 6 0xd4c1ab840e861f233c06642b382760aca15ac35906ae138a159c03904220dc4295414f87f20ad20a3c4c5097e0da40a340778566128c272400180021b1436886dd0e861b0c33b86c90c7a1b3427d84f909de13dc36386d50dbe1b6c09e84d30d8201dc34d8193052a098435f88570dae0b94047814e85cb220c2f1414f8cee0ea4150839507661b4c05783cb0d960dac172844907320e5c17c83ef061e053c27343cb873221e417c86d9087e076424f862f0a7210c21d9c8b50afa237a043c31d0632021c0234077827a0ea4150826301360f1c47185990b36168440281f7106215542f78227049a139c27280fd079610440f9845700ee04521cac0bb07ea0e520c9c2a105a6166440281f7106222d4113824d049e076427384e5016602dc0f9814d076603a40c9855f0aa11fce27b86da8e87227411a86c083b30a8c00240018002076439987b70e73134c372c2350e31045e107813d022e0b62343c7d50d07106c30c46638df605cc30c4661893e138a32dc40f096e13a2204c4c3081213a232bc49d08ca12fa15ac2b509cd192e222849f1069190624f80050c6b208c25f460d8062037223dc47b09b9076600081d90e821c9c11a860d0e1918a615188e28c1b13ec27784f70eb21ee43da825f041e08742f0c5e10f65179620b87b08bc3105c43d45078a0e0ba20ecc4d303b116d60c080af046116c63ab83368b5f059449c40c5818a0e622c9c29710ad163e2cc883109d115ee44d86e50ae3059443f456f85560ab4288452f81360f1c47885430b9a2372255c48b08f6105222ac2a3113d1056385833687f704f409886b287631c9419b43ab841e04f408b82d683b3000427b81d90e6208d438b41d98002076438e82350e010e561d488df071a0bde2e9854085cf17341bf41d989f600040ec871f046a2132062c0c508060e4a0ecc1d905ee0b9a192c7bd02d21bc217bc2f7046a0c921b3c4cf0fad0c9610784ef0e361c5424f82a309ca189c19241178b4217bc2ce85b30a8a045a17bc41705ed0c9627c82d7027a0bfe11a871085ef08d444342e7841e13bc27c872b0e6a04f415182d70b3220c400282e70e5d0bae44f872885cf105c39c41d989a6076213fc3bf078a0ca210ec2a3040f0b440f8c6270009076633d82350cf9070e2678690828f12742d24005893e1392000c001000a051c3db41bd882e1f6a0ddc5110b560bfa0c6c5b30c21051e2698146829f16cc31641478eca08f44264005800200144ad412d80be14c42b88551038603a4128411587e60fe441f40cf807204ec06e408b807e113c0da408181ba035c01c88fe800b00044b180810009012e103804b03c1020627d805b89a61d62002c05b0009013627d84ef0ecd001600284fb12da13bc27b87590c9a1d443aa86e70ec60ea43b38209006e020404588fb119e22d4113875b0ec202bc059818310f21d4c01f844f06d6013406785190a7614bc0da81d90989033e1b583a90bda151c317841111b613941df83c5013e12743f9408b8b0616142c085370a9217bc31685b509ce13943a983ef07ea127c3ad85bb0ec1020601b82090eaa1d44326812d0276145404088fb119e22d42a5875b031a1d8405780cf02ce21e43a9844f11a206d42b485b8810308243aa87510b06160429d862d09ce13941f98409093e12743b0832908e213142258928800b2134002805b89f613bc454400583aa0a4c27d875909f625b427784f70ea21d541d487670ec6016c00281bb006e1d543a8864d0d4a022c47d88cf116a1d6c3b080af10f21d4c01f836b009a084408a88db011e042408780e30092093c2c58080822b15042a381f70a5e093c024894c809b00fc45a80b70752152c0c6809f0099022e1d4857f0b0a16040a3858b0a9218b42a8824f09ce04541d9808a800b00dc3aa864d026604b409d853100be14542a885710b5a001447d88cf116a1d6c1808761015e02cc06788790ea623442d781f71062093c27383b301d100162bf85810b1618b4127824d09ce13941d984570009016e27d84ef0ece13dc3b1803712da0ea43aa87510c9a016c0a7827f0377255c04d83c712b9053e01b83a90eaa1d4432685930b2a16ac0a388fb119e22d4113875b06021d8405780b30306143443c8033013e1d4c026c0dd009a23420a3c5850b0217bc31684e709ca0fe41f9849d0a62143c1b883c50821016e099812d027609fc2c8852c806f061c2518227103e1392000c001112200dc2698740806f097c150803710fa051c26986590ed61e3c377856d02ca166410e880503ee20c404c809d00b613bc3dc4147854215ec2cd856d05a2083c085c4f70df100de12f81d510fa00dc0a384d30d5e026410e816b09de042a0a3c2a10af6166c47182d1041e02f627b86b8806f21f40ea82a104be03c427c84ef09ee134c3dc858f0b3220140fb8831116a089c126824f09ce139405980b7030e060c22b83b301d215bc0e14001806e1edc34b874d0e32000437d8261017a1aec0dd814e817b03c405e869680b722d4059805a817b0a842b68599100a23ec41880bd0f9a13cc3f188b50cb6139c05980b7076603a41fd85530bc902f6150856d0b32201447d87c30b4217bc2ce85b30a8a1e943bb866d0f6e04f41d481470f1602f42da87e3035313c43ef414791f6233c3ed87c306060e6405780db01cf00c420b82f680b7) (ReplayFast.packedGroup 6 0x4f41b5899e942f134437f48e185f602ec4708430942b0eb41b58620908b21141c34a1388361d7a508c4c912e9188609983cd0822188426b4a0f89921cb2506c843097d282e448870c8bbf10fc24f85de94130aac25484e4940f133433d4377868e0dda320c4690c810b560f882d49097097414283dd08aa0a8c4254a05850a0952501c4cb0f6928063e689ff89ee1f2a4fec7df09de1f824fdc4f70cd527e63db84f70f6927de3ad820b0de127d64f9820b009a1d924f9c6fb09de1bf24f8c75904161bba4f7c4c909961ec24f6c9ed09fe13ec3ef49ed8ec613dc3b249eb89961c624f4c4cd09921c4a4f3c3bd1391279642884ff0cd525b64b687cc93c7132434849e189961d92219c43f08650e761ce89e10f5e0e8c3d649e187520e7c3dd439d8d161a3c1ce868c823f04f44ee40c9823e032201ac09d006a037213bc27704da1d92356c6ad066d277e10782d08c030bec1d083f50c01277601f83ad01b916f62de800e93b70a4440949d981e603e420845058a0a169c174407980fa01e420749d78b3223724eac13d05b1190621f864093a708fc4d049d1894a20fa4e7c51d01b5270e31388dc8c6f084c23686368ffb04ec10880db098a14ec2a34187830e060c3fe45d78ba60e421c7c0bb074a0bec1c789c30bad20be4178140938b062c4e28004939b04f444f80db1397147431949c989ce211c20549c7876a100a4e2c81f045918d631a84e48a13025404f8508844b14742b4822501b520de0538836938714e421a43f187ee0fc441f4903920603724e0c2ab055a20fa250c4450942130a4dfc4a3093a20fa4dec83109cd26ee16988d301b5063601e836f1376063426149bb88860bec18a49b9887e26aa49ec43f127926de24f87f0932f0cb41da8996903b139c40e8390936b09cc1684199833208c2470c8e1072126ce22087ee93630dac20749ad873226b41c949af8be617ac3fc89a905b126b609280c69357127c2184585896e13922adc5850ab60e324d4c5630a8a037410d81b48a4f205c207404f8a36149c02749a585ae267426049798556080c16b49718a5a164413e48a38bfa18b4002484f87aa0e12414c3a311ba20a42cc47478c4e18ea3a2c81705ad1d061b5844f09851cee23584be8c7704f416b4601886218042ad838a8af711fc19b4533841e0aa42b288c287bb0f7442744e1875a13821eec3dd0a6619fc2bd80a5114515ee3a084cf12f114ce4d289a90e9618ec4b886c507ba023c27d873709f213bc3a2874f027a26ac270873b0af608d4299871c8af704f44b886c5041e032c1ee808f0e0202a4268857b07d2164c3a344e1827a083c01f836b089e03742a385450a7616742f584c305ae138420749ab89f21d1409e84ef0e9e032c4b886c507ba1d0405682350e3a0aa429983ab0e7518ee31d874b135313dc4d2463b8c76228e38084d112f118ee31d874113521cec1ee80a70d46269411a871d09f61cdc098853392e21b1427788a30a6518ee26583a90c7526a61d6874509f226963a684c912f125c64b8874709a208fc380493b85ee0e3a29ec13301ad0f761ee874109a61c0429e83dd0e82134c380893b1349269e418889e92770f743a084cb0e9a134c38084cf0e8e08f439b84f70e9613bc3a782a9130224ea403c8cf100e0b5a089c445041e127c08948e18ab618022f6c1b511c2036a2efc635131514f611f86c487bb0e1c4b8874709921d341ee84d10e0217b41c283e90d4608d438e823f0d8a14f411e87368a7b1d1409b853d0bbe090433f45df89ee1d2c299c20f05ae166440288310bbe1d2400285328bbf177c4d245ed92e22112068c3ad01a114de29b85ec934b08d438e48f5841e022a422c84507091ffe3ff81b2885723d416c4389871210ac26e49a3854e04bc16949a184de0994380499f85aa13144cec53b0b3d266e11a825f0e31254e04e887f05b200444a9494f83f2266a412c8fb104a253a4cdc15503a514a615482288227062c15482d7086614e42cf405181f603f408980510a5214b229ac4330862062429a82fc933314e42c1499785ea0e024cac033012e037205ac0b9016a1ff24c9c169119617042b04991886a180c2c388ce931f0bc41c3498d8a8a17aa4c5c3f509c520962ad858490470d4c1aa8823031a0c52094c20f10490396072812901f526261588987913e207c47d498582e621424c1c2b11303233c4bfc81f000925f620b897b883624aa4bcc41b0e8d25de1a1871292eb1cb420d8612855f02dc1574225844a06ca4b9c1ff05560b424b8c41b109d099e13282670e0525764ae87c692df21cc3af4967894e13924b2c20d02720b624b1c41b0cd5257620d861a92b705f44abc17710b9254610586be929b00ec06e49399252143446bc03311ad24a60ae8183035d245e1138855045123fe09c851091fb16d406d416f806605bc0da4149836a05240d94195832a06ca2dac5b503650abe157822891ef23dc1b948f18f4e0cda474c7b111bf105c3d948dd827a0b4a46dc2a3041e097c16847918f220cda468c8690e25121e24384910f460cda2afc4870abd233637c84810de922a6104820f0dcd228615c82b70a59226607880aa828f13140a383710a59220e131887d826e0b4a43dc3bf081520d6011802101b5208e1a983590985202619d833906fd1d0e14982950d39157e24687d28797)))) (q (q (ReplayFast.packedGroup 6 0xe4c023879280cf04f4107844f007e26bc4d8404780da1c2c0a9823b033e0d4403384170f3e0b543cb81d30f56287c02342d580da1c2c27c88a683a701b438584ef114d01be242806d86a20cc4199832b047a1d5c107806d04ba01bc3cf81d30f4e0a5427c84ef050a1ab43cb87ab0e7e04dc15182d483a70d44037879f088a01b412e823d0eae083c19883330656074c14182810d5a1bb4237843302520904344443386a2166c2cf880d0a76135c25f83cd093e1e5c27987aa83a70d44037879f00da097411e8757041e1cfc0e986ed04821a2410e87ab09e61e5c09e884914f9074e120832b06620ccc03682910d5a08f43ab873f06ba0d7c1c9879306a209741078689059e29f2037c06d06a208f43ab820f06ba0cc4199835f0656210c3d3829509f213bc35687970f5604dc42587fe80db01bc3d38a7b047a1d5c036806f0f4e1bb413982350e4a0d4410787ef0f5620642b282d080df08d41a8806f082e1e7c27787ab09f21e5c036823d0eae1c944c1853307ba074c344813d022501be27787ab00da1bb41a8823d0eae083c0cf879b046a1c94154899308f21e7a036c23509321e9c27787ab09f21e5c1a8823d0eae083c037806d0e4a0b1c15485d50f3e11140c58983093e0f7445788c70f3610cc2fe84098c5a1022463c859118e21c22eac19f08f112662ea849894fb08d43924a7b8f3e210e20b84988fdf127c222820908de12fc42187ee94f3240431d4a7792020b5a0cdc155033511c61358471011129d64ce84c294df1e7c20b815294470aa41a8820f088a127c26688cf0f4e160427c862d08121e5a496c9a70c751ffe1c987928f4706043ff435186a21e8c1ad8361098e13fc27887ab0eae13f43cb81fd06ba0d7c496870b046a0904392868905520e4c09e82d70f26269e4d38598925b1e8c27b88a7899a1e9a023c0470ef9074e3ab833106660cac376826b04e21c2c0e986ac90fb0a84441423384da21f20e9c06f00da0ccc050822104660b1c0e9825290e305f4487482b840a275240cc35f06c220622cbc18b04591216266870a88f301bc496841f0335011e023887086a31e8c1988351090a121c23c849989921e6a0cbc1970b2d0116022887086a30d4424c4819853e13b224cc333065612642eac41b0b2d0d4627b87a2859f04c41674089840a05940ee4085914e021404484fb0ead022627d823f0e060a2c04483eb09ba122c1a3c4d10ebd0216453841f010a29ba0abc3d91055054e268879a810b02143cf849f051608fc385833100de01b4199832b09be0b2411c83b1058e0aa443b86ed041602b61358818810b0214044c42114e9021626f828b047e0fac27c84dd09160d441a5834702ae054c0ac825304b203ac45b8381059202141838a23072628ba042c00d0baa02b4087814301120212511c4d1144528be3e88a2f0f8d29d6145833701da056412c4a6f914e29bc2778a7388361f5a538c4ef0f5529be453823f09de29b6268871a914f08fc38c841b036d12f61b584bc911713243d8428789921f420bac4c90dad0156531888b050e229c0e4805502ea27ba535c80b106226e43308a6985f22522533c805106214a4532c91909cd10262ce861108120b5a531c15311160a1c45381c900aa05d40f4857b12c21eda445c287114e072402a81751116276c4f48a5c94c313243af417582ea11f40f44a5f8e2e083c3604a5d836e1c6252dc6d5041e1f2a52cc4c90f8d295e36b84c90db929562588a4d08921b5a529c7c709a21c423fdc7fb0e0d015645380549117229c14383e909ba15ee248857a80ab0154445481d8daa1b2c36986c30db219dc1fa82fb017620724edc17313b520f636a86cb0da620f436c4a518e2e001438a42eb85d61caa527ca4f14a21f4422287d294a3110422587d8949f1b5c36d843f0db12936526844b089e1e12526c7d3089a1e22525c2ed07ce0e02524c099026221fa523c7d709e21f4a482c03d120920f636d8a1f0dbd089e1588226865f0cbc41e48a7850e03b44534a4588f6137424583b094871334399453f8a7e276a0e8c1d1076128fe51f873294232844399413b827600e406d41d184a607443094a4182b2184a51fc4cd0dfd28f65078732947703b412a445d88ba094a29fc1730c25030e298853f018526fe3eb82a90e59168e2d188dc8c3b1874129448382d6057c2864477890611dc4784991831611044c8448981b615f411641b789a21f52042c085036d11e6244847911e11ff601c87fc831b08440c647fd86e21ff20c6c44f031920a61fa882891c30e94470465f86b226fa1f8c35707e1061e0128186816b008c05a411586ae0452177c87105dd141616d85048cab067c0004135826a197a250c63d0ca9080610084a0936f10fc4db499b84ca266a466c0a70c15121e23f84868abf157c4664309805e0c22183c02f060d28e6222820f035d28de047883a8a7b02ec1d1853c91a7234c06b4a35831628d250ec46f143928d6223838e92770bec1d2893b01ad28ce3d5833694631c1c50f870e945f1e1450f87bc945b167416b41d382a2074a412c3f5104928ae22182fb0bf528a6015802f0731289e26687d4944b13443de4305805e0c12511c4cf0e19265e1fa89b0818b0e4c4cb80c4944313443964a1f8886127c3004a1d901a135a1c5c5d30715286e1b6813f0821286626487d2933f) (ReplayFast.packedGroup 6 0x2a92051c21501be0cc4120871901460e141f3c3d707ce105420c89e88663037c11d8a43055208ec06f83311486225c2cc84091095225e119889686630854051838501e2037c1bc84d1099a0cc420c87d481bf08ec06f86c3042a22fc3698ac30d860aa4452869b134e08ca45fc2a9114a090434d86c104661616204859881bf037c10a823b0b0a090438786ff055222944d389748b0b037c10a8a6705522294425859904661612425c4d10552201441888cf113e212a2c2c4f70d621ae41fa8585117d03be12980ef04b1299e06f8215047622943508a670e5e13444904a67826e09b4533859910621ca41fa8661154d299e16c8a23841e2a9a1a5c34b0929037e1208215114a08ec06f86ff055225d42cc85c1144525d634f813715560b5a06fc215047625d415484d101be10242cc8233159510261548a6681bf0aa42178409119e160431684e707de0e4c1cb830701be13dc4c787d29597229445fc8bf0d6d25d62688974958f04dc13a82d294cb20144188a6504510b1e1ea82f280cb01941634215842a2b1c120870295930c7c1144ac7842a016a562c1f11105227632f84e4842b085444e8ac384821b0244ec21511390e9e1d388e481df04840774535893e083c1fa83f905ae0ccc2cc836b06e2202c29a4ac184821bfa2c7c20f093e163c16b497f84821a7a10ac215158222444bf4ac1842a134c2658abf84821c6255ec227103e139a4bfc2410e1908564bf84d5042a27e4120840911d92a96120870e92ff134c10a82a9048213dc38b8aa512fe288a552c241154a288a005c08d00152aee27b87d8957313dc3e94ab78df2261602a866a8813083c15488cf093e11142c08408905f0a5414b86e08bff015443045858552127c41784e88af301542ff421584761c9c11d82411309017e03f805f0b0a15e410a489582e6225255aca6511692ace40287f707352ac648c88b491ab23541144aaf80fa1042556c6e30c2721dc3094745841e1d144d84aab89ee297a554c7db12c3105c4b049eb89a627aa553c4f70e611a2634486be936b08144da410981da0422552c2a9119d23b647687b2930b134c37f460b8dce26141104177850608840bb860a95470a4c479471d85520a8c38e4aa182ee178a54fc4c90fc52a762d6874e863b0bc418e4a3194621c52375c6eb0ded2a6e3e68a99899a1c4254bc4d10f8d29f61ea83e514f92a564f48718944f13445134a938f8613243de4a9185121b82547c4d10fa52a363df8a870f812a2e26886b495131adc35c8a1f0d512a1e107821c8dd71bc43758a1f0df116c61ea85b094df09ac0b2885f14dd2a161fa87be95071c0422a870e95030a0437d492b8dee01544954a2394461c5245bc8b7072d0cae246841905120cac26e4a7f8836182253ec419066d21ee1f9887a94f7106c2db4a6384d6298a2fdc49f0bf526ae22189aa946328c438b4a2f8e1e09b43584a09945e1f4a08ac4e51412129408a48c7918e1ac2539c627008d067653985f082ab05540ce4a758d6e0bec3544a718046009c1c8408984d602220aac23102aa094a084c3d9021129be135820505a10676118825303f20672531c20505b1288e20f886093970a2442b435580aa186a0ddc355037526be288856f03fe0b5a4d0c0550c15223e447871904e61b8244dc89b0e020984370412f825e102a4c9c9a104ce1c62362c6c50d81222e44587b69287132c4b04925899a1f32476c417110d231e37880550c11179626584c90bc922be44188a78c4e11522b8c2050ae121be51488009097246c3de441d870a0ef420543b1883a0ec2424c3ff09d9210e4a184c09033205c16c4811841e1d023ffc4990c291d3624883eb09b91c2e178870a84cf08643a6826704de1cda3a6c76504be1d321d8c3d907d60ec23f7c92511791fb64bd87d085e7106417941e584a206e40f242bf857e08c23f2c5b707251eae17983808f4f107c2ff42f385e60cda247c2f3091e10b23cfc3930f37105c183470b8af61c2a3cbca29001d1b1612f86c48f270fa4054477d899e1f1a1f1c7cf07c61af23abc75711da1f8a3abc4ef09e61f3239fc7b909de1eda392c20b13a916c61f285b08e1702a41c34527827a149c16946ed924e16bc35f46cf86062522356c0550c251a2602a85e28bab0a5c1f484dd0702124417a45bb883228ca2d6c0550be115ee1ef87e6808b01143f64055808a01522adc0450af511f6022847c895f01144084499808a298a19bc045066d0b0602282c08603011402a800e81e703cc1804485808a015430c427784ee1aec13786a488f3035c48c89b0886707ec2574361883e184a1afc30313590d7620f861a86b70fa405e43518f861f6c2dd878a8677102c19d840e86631edc35d83e707ae23c2195c3e907aa0f9435640478546011a037c41f124621e2023c25f05a5011624c87a70866011c1ae8361008a01bc3cf431f87ea156a022c35f06621d5c195804706a20d741ad8a1f0efa0114344813d07460c7c11c80310e4a02ec15480db13960642022c045008d10ce27c879686bf1e4c1ae835f07250cce53a82d686631264437432b893229c43d342d5802620520e9c26b0fc9065e09f821305b1054e008881481e7144c2d6406f832e10f2023c0470d9d01b607c80f30815011e036870b008e1c9403787a709f613bc3ab87ab144629ba023c35d06be)) (q (ReplayFast.packedGroup 6 0x1fc066c7f3022a04f416b845103fa18a41fc83f306ae07fc4d785310aa203a4066411589ee1dd2066c5ab07ea0fe41ab8771030e15fc2c185810b1614e431680cd04a204540dc836505fa10d42208ab90abe13dc0be81e70df101fe20882d713920fe41f983570406083c1b484b70976145425086c90a1e0ca431581c108b101f61d489c907f20fcc1ab85990b3a168440281f7106215142f784e5106a087404d809f012a01ec11f8009846a2a9c11381f30ee20024193812c80f713944e483f907e60d5c2518369093a078c02fc0090259007609e83a900fa1224476805f003a01fc03d890284fb263406e405f847e13dc31e820f0cd1007603e8489049608d411f813d0752114400e85e70be617a440288310a3a17341ac80dd06fe0b6c302401d827a0ea41e58411043a237400e84f70db6080c1d3805f0c6618ac28e85cd01ba0b541bf401d88a204f41d484d503fe083c298859504fa0dd4191880906720cfc2e585d1003a1466402891686eb14542e483a90b4a0dd406e852f0a8e2ae428c841711922aea302c013139213941f981ef11f214441708523122e01020bec4f702fa1be210ec3a9082221ec2cc859b0b3a20c42e685450439122609e83a9046a08fc22886e90042181410682130fe500860118021004a1222374c13d11d9181611f809b049604f426a86e90bce17cc41887f906b212ac30287f28dd3023c11f824b027a0ea41e5860505cb0b9435f4605811e08fc11a809f013613540ff820f0a62165413e82d30b322014374877088a3288c361407d827a0ea416b85990b3616742d08805106217342a285630bde20d40978411101e286c1b8807d01ba023c11a86e9154e08fc3f98183836a06b40c581830a1218142678450901f0ea4208887b106a203c10e48f986b222743b8421d875220d41ac80dd06fe202416d821c901f0ea443d8359011e027c11a823f0dd21dc41b4889c8ee32a9c48b87f28dd31ba455184cf0ee1171e13882d9101e03ea2d2c5150b9215dc01f8374843b0c340f1821c8a1f04bc287421d86ea171c2e285a512ce146a00ac25d027a23e434f80150e2e087440b82d2802b0f1c04d813d075212c4169859b0b3a16842aa85cd0a8a17bc07e801506fd23e612e86c1027a03c414583dd09ee1c5c0c9889b84721bfa306c48d127d08761e3809b027a0ea443d812f08220da447283710e0e1ffc2a0860d12d1055e402823911aa1bfa02dc3ef0e2e016c1ee88570dc2226c105821d10d1016e0ab805a91db0fe44e447ff8e0a190c418889c895704f446e82d712f2082c4b8405b895623e426e4015802a016a12bc2d70426095a367c70707ba2a0c1518a510d9e139a028c09b0a8615142aa85cd0b3a03f41bf82d905a625cc4b280150682081402841db809e1c4409e83a903b6221a3c8c04f0686221a0edc7170e221c2432189c903b621a2238c0a308e2187627b86948bc30fd434645358cfa225c20f869288e3013c051867b08e2028c292c1c30146013c33d8235091719f444b886a88e308fc33b43cf89b6000200ec033003908ce24584dc80b70ea41bf841101ba01f4404830d06ea010429285c8809f013c02d41e389ca078c273404f809e2242044c03301b9013e26a84d313f2134c3d780a30d1604f410c804f01120f74023859910620764476408984ba0a2414582330dde27c435782a914921c9c0b28088809f134c3d780a30432013c35783cf07ba0a8c56288ec879f1abc3d7868b04660a7c15487270c3a09b404c813d0dde15c404442338d5e08643ff8232857b076c2c7404f89a6028c345804f07ba1ebc09e80470b3220c40ec85e0821b02ec564405381da042408680530285013e02784d31341076e2228534839f16842f7859910620cec1e7840a809f134c051868b0dde27c4492829f05520a8c15682ab0e4e0f7415e825504a603b4027808984721b42027c1b904d61ebc392859b0ae603c409e878f0cb205942b8808908e2076c04e8463009e137403983eb10a6073c3c849258146134c34582190dde09ac3d787250fff16644188887000a237a0e6c47f039a079a05ec3c70179196e2de810a8bbb112422588148b7b1d3402a8933112603b42de4369878a0da4208425785ae22741fc865a83c70fe432f411b81da0424086805303c6050c08d8256894f097c1ee826d0cea09ac253450f924a1392253c7ff0cf10f3e4d183cf0bba143c27384e507f2129c29847ff89aa1ffa4d1c3f309cd028e05183f704821c6a2d6c5ad0df9241e11081510be1175e43b85f087ef028c48340bf934602fc1fb85d70b31241e33984d1120d271e53e87e6934f2a2435849818e5e1cc43948a1f0e4525fe11f87188147091c05148c5889211ac1b588c4825f0fe4097492585ae10440f7805e827f04fc16b807f082123e61f5841908290d661ac835709d104261458108917f04dc13882d28147028c45f82410e2122fe051892501461d7436a823b0e5622fc3e48417152d22fe26a82a91302280244bc2a913010cc6264876481bf18bc29c80de824b0e141c382f1060e0e4c1cc8125138d037e22388f88147028c120870310a2106c1a340a38146037c36e8241042b133436040a381be08ec19880a315820aa445f82150552225a45fc23b15820aa444b88a594ca166244bcabf158e25fa425c4c90d6908562cc8831113e) (q (ReplayFast.packedGroup 6 0x6fc14888b5044e1bec12780b3034a24e413440098592137c051800109960022101c5ef0795002615482a302b6137c1ee823f046a1ccc3618285044208340ad828504420a7c50280ed020200245228202841b0de4055420382d226fa061c3a9023206ac02e863a8003137c164837909960002011c023018507fe35a81ef8af21bd20f6c6f508362172000c0010381079e157881f029d07961d485990b3a14642a280888383133c34341bf841a0452044c09f011106b64478275030717fc34f41478aaa150a0a1c4850d7504ee154812d846a1caa000c791047e00043c882350daa040e395810313fd04761f582328227234c16b4103912e1f2420b877c80031e4423880a300020a54142806307ba01fc05cc3c701360a8c09e83a900fa238a03fc2950c721a9c3558743050a0f74151825d027a0ea416985990b4220140fb88310bde053c272887b00fe1a8445a82270166093412781f3029a06fc074854f0aa2154c286853104fe027c02c407f84720a1426a83ce80430f1c04d813d075201fa000c4710f220004010829f05520a8c1ee8253046a2902010c13d0752008404d83c700ff22fc03ec05900b900861d48021011e01f403f823f0fe60464019c3a9027a0814019407f8042023c03e8395027a0ea410582d70b3a151406e80d7015e01fc0098371023200ec1de84dd08c6269424f823f016f1b4c36588790db101fe047823f000501f603e8235154d01f6010808f027a0ea410582d700be046411f82350d85017e09e83a9011e16742a280d70b4217bc1b4887b106a1664418823f015e0d6409e82350e421b0c15e889d07561cbc05c872310f21ca202ec5a10bde04f41d488ed0439008609e83a9046a08fc02f807d00421fcc102811900670b5c2cc859d100a20c42a2835901ba00cc0814021875204f40108395047e0884258820b05ae16642ce859f0b4220c42a2853b0bde0d6406e80d710f602bc05b800300ba004c08c803b077a1b2436986cb09ba21e42318aa1149e051a001c13d075216742a280d7016e16842f7836910f6166441883590b662014010889d05ba000c3648955022601fa03ec23f027a0ea432387210d862a9c102811905ae16642d088310bde21ec1b481e280bf08fc11a813d0752027c02f8aa700421fcc10282d70b32167440288310a8a158c2d9807d06f613dc3ba8115007204ec05780bb03061f041b68947062104561ac891680fb04f41d4820505ae16842f7859d0ac615140108115007204ec0d68a1b015e02ec0c5807d0305045609e809f040a0b5c2cc880510620d64081c115122d017e11f820b00be0df41d4813d05ae16842f7836910f616742a288350b3220c4009812f08160e9c1f783f502061b240f141039062225c44e876d0ed22acc3b9405f875204f410582d70b4217bc1b4887b0b3a151441a859910620d6411f82350d421b0c15e872f07621374231837d0d861c8416b85a10bde167c29d8013025e197c25f844b124100063c88001053e0aa415183dd001308d4556400188e21e4402780a300120ef402f80730206042c0004119827a033c10680778a8a28b2000c24b09aa08fc0008143023a046403b410b827a0ea410982d70b3216744188545113e076427383ef06fa037406b80cf007602bc11f86cb0db20e6c369410387ba13dc0c383bd09ba118c09e83a904260dc416b89a50b3216742d0849f0a8a17bc20783ef07ea0df411a80dd019e00ec11f86d90d861b4c55986ca819b1fcc09e82d7046a2a9c06686330a3a161c06e81a7044d033627383ef00ef042c26e83bb090d017e05184710f22013c00483bd078e0f141df80cd025a001c26e84cf0abd001e09e83a900be001c09e84d505ae25e40fe820f046a08fc12580010c7a1b0c34d86bf0d921b3408183b3016e02cc0f185310bc618cc2a881730b1203a40f2405f827a0ea411f81c1000f16642ce81f7106215141ac814f09ca01dc41a889d093a001c02f41c1827a0b5c10782e4825b0f7427b812d030f2adc05e412d87ba0f1c09e83a9046a04fc16b85990b3a20c42a2883501ae04b405783bf078a0f1c1d5817d072a02dc44b807d113905f637186ad0d4104fe1ee83c7041e04b611f801c819b013c238879106fa002203fc8fb0452245c057807d8eda1da443c8772803b1a2434d4009827a0ea4004801d00b222e413e813e80b316742d085450bde2abc06e401d875204f40098059046a08fc3f98039041a0b5c2ce85a10ac617bc50d8aa7022a060a009c21306e223bc16b4009827a0ea40048021046a191a004c01d07ba04f403e82d7075227241fc83f306ae002403f85e70be617a440288310a3a173427280dd06fe07bc00982db0a22148c11a80410aee152c511404185b6004c107865f05c2010203fc23f075204f4208801d00120f7403e82d713920fe41ab823500fe0334361857703de07b4272881f044d033609e807d075227241fc8357027a0b5c0ff85310aa218a41f983a908a20ecc05980e9019a00cc06e8541100a07dc418830e80ff04f416b83a913920d5c10786c30a1e0ecc319862b016614742e6807f01ba004c1bf400987ba04f403e862905ae0ea44e483f907e60d5c04f8095046a08fc09685e7100a07dc41884e503de0024298820f0aa21b0c25080e9044e0534128412d875204f42088235012a027c1ee807d1392) (ReplayFast.packedGroup 6 0x1ada044c12b11fd01fe0a4819480f301e4265896080fb0dbc48b407b83061b8203cc4cb0dba1f7c3ed88970e721cca02fc13912ca00e42ce85450ac616d406a405d803a0f7202cc445041e28e40da818900b1016e0f581e9038e085a02cc039007e23da029c6dd0fbe1f6c44b873280a30aa42b2403b827200ec4854041890a09da019c20f040d008e2658618804313e44a1401584161cea009c2fb135500460bd8aa080130a1454040078cfe0a0433c400189be0b241bc804f00021c44003823f0da9001e00084cb0f9a137c1648379009e1c4411a8102800713244ae40018592137c0518379009e000c33d83a9027a1c1432184cb0e32000401080230d82005427b87170012001c10585990b3a167c2d088310a8a14ec2f7887b06d200441de88b3002603740f18371007601e4260870707ea127c38781570e29004e16484df01460de402780030cf6027c04a813d0752132c00087190042008c00a84f70e2e002400385990b4217bc00883bd0b3e14ec10580410d3e1c24382864300260dc4260840f093a016c13f871302c6144a009c2c909be028c1bc804f000619ec09e83a90996000438c802109ee1c5c00480070b3216842f7836910f620c4382864303c500461b4887b0026014a004c00309be0b241bc804f0146132c38c867b00460004010801509ee1c5c1d4813d0e121c1432186e100a200241ee8033077a0efc1e288570e2600442cc859d10621514367894d03c50046360813d0e121c1432182d712f2084c0f186330c5e14742c3853b01ba004402c82af1135016641f865f102a177423284bc80670ea409e80328013014400184df05920de402786e10002028c33d84cb0e320084011801509ee1c5c02087090c86092c00483bd10ae221a004c3a9027a23b400480130955014600184df05920de402786e10002028c33d84cb0e32008401184f70e2e010438487050c86023c02883dd06fa02541d4813d002601642cc85a103ee20c42f7807a80b30ea409e89c907e60fe4009809512f214b42a6850901d2052c128858d0b1617bc315850e80a3000c26f82c906f2013c00080a30cf6132c38c80210046005427b871700821a7c3a68051077a137423f811b0829014626584df05920de402780030e320004051867b0042008c00a84f70e2e010434f874d075204f40ad801300a216642d085ef10f60da4029c12f0ffd0146125869f0cf604f438486430e320b2416b84ab03fa04440e6841507b2014a020c3a9027a1c24382864301360f1c019c8ed0081008e16484df01460de402780010006132c38c80210cf60ea409e87050c86008c34f8033105e0974145816702ba001c1ee85990b3a16840fb88310a8a17bc0a7887b00a2277427b86ce80a30254285824e8067000c26f82c906f2013c2658719014619ec0008021033e0ea409e87090e0a190c27b871714be0af431d87150b3216742cf81db1062151429d83bd077e0f1404484dd082e118c38981610896195c45d827f113a144c04a80b10225008e0cf83a901e2026c1e3897502320172010c67b00420aa437f82390d8100861518701055a0aac15483a9027a1c2438286430042097414582890d3e1b8404d83c700a2059c102815d0b8e033c06b808d016a008a010c02102d225da010c29f05461c04370887710c100261d4813d00f9001e09e88dd03ae0b5a001c009099608fc08580330dba000c010829507ba02e434d40038002056c1108033047e042c00183dd017208d436181e70d9a1b2431e84cb0dba04f400480010592137c0518379011e1fcc0c9804104c2001a001c10b001208d411f80330d86209426586dd075204f4000815b0442023c02f87f3003a082c08982d7015e1674001854500b20dc406e83bd0076137405b8463093e269202fc6cd0d9218f41d483c70dd213dc36d8041875204f4009805d12f2146c29082d713920fcc02f85e70be617a4418851d0b9a139406e804106fd017e09e83a9002601744bc83a706d2095c319851d02a60372019c10b075204f411a80090996000416484df01460de4019825d11ba16742d085450bde20d4044887b00420f7405c807e80430a1414082830df6008435d40338002056c110810b00660f740d083a9027a08d411f80090996000416484df01460de4047805f01860ef432a806301fe02f42cc859d100a151411381a301b902f631d856d041e033202fc3a90232191c3908aa7041e18ec2cc805d10620efc1e281e28067068408583a9047e0024265800102b60884047811900be030c27b8105000602f44fd803309321be2082c4f70496237431d81d7027e061a061c3a9027a030c08280dd05b60b9c2a1405f82160ea4004800102b608840478119034208d411f81a500be2a9a0d2c4510c75068608582350012132c000815b0eee1e9439981a507ba1fd409e83a90232079431d81ab034203742be8226834b132c0858009046a1ccc09e83a90eee1e94000815b0442023c08c8105078e1aec0f2848511ba18ec0eb86fa820b0ea408c813d0186017406e863b0a82150c40288310b9a06fc00d837e808b04141ec80450ab6072c0f4410b8592137c051823f09961a5c27b86950592137c051867706f21492059c8471361001e1de810b077e0f14003407f81660a54031807e8167097446e85991062053c2ce856303ee20143bb86bb0e66))))) (q (q (q (ReplayFast.packedGroup 6 0x166440288b511f602bc1cc891a80fb099405e83070e621e240c58a35027e2524546403380260f7413280d309fa08d43608717150e21a2009c13501a6001c04a801304e609d40be8417011a007444b84fd0399004e06582c9049213f420b80130db61b64361849f0552139431987f911860b4c10581310039004e00980218fb21cc415481cd0b8204c415a4013802625ec44b80330dc60a7c14086128027083c23780130f0e1e743b9872f089e0aa446185990b3a167c40285630a76235c03e84c4802711bc1078307112e111424f864b0e4612fc1f7860f0726202c0098020812b034c0bb8275046a02520bbc00709fa08d4360871714be105c38a8177053e00ca0bbc707089e00fc32283070e2a05dc37083010d3e04c409485990b3a20c42a285630cc223f41f783a507261c3a0bbc49f089e11bc32584bf07de183c1c9880b0fe21c3a09ac4df05920af402782f7057a034c003813507ba0a8c13280010e1a1ebc368813d05a6166440282350e4e233c46f4135859e00043bf870d0f5e1b4411a872705c21dac3c788dd0b3216742d088050a8a047c04788710dde04d40bb86ae826b08141d6813d007e265409a891685b708d439342bd81a60af41ee82a304ca224417b84fd00020b6c36842bd91220af417bc00105cf08fc38642bd857a0b9c17ac0010da10b9e27e82e580021c3439387b505ba0b8613982750dde1abc02a88cd10e10b7629988de857b132c15e42db8f6a00cc46f42cf85520b3c0008726859f000415ec2350e190ac6000870c81a7034c15881b6856b16641694085810a003a158c4cd01a50abe49b89ac84070ad43ca8631027a080a14bc2ab016a24ea0edc83505ee29c2087c1310132217c16940d3800e032c08781db0e3208d44d680d3060d09fe1d6803f0a8a16cc08f8a37062509f641888051569043e0ed8719021e066e11f86dc821f076c3c580070f861c64028803f04fa1ccc087819b0f99043e3c587c301760aa401f83a50eee1e943ea84fd0fbe083c13f825d00ee049c09886bb014e0f7c081c10f02060e0a03bc07701b509fe22682d1007616642ce88050ac605bc48b427d83b61b920f1c2050855076e264871304fe014413e8785000e137c01f82350e5a26fc14b87c7075a078c13a81db0d69078e09e81e2852f001c41b84fd0d6a1f4c13a88a5025109f6028827d04ff08fc36b427d84fa0994139827503fe0f7213ec785000e00fc3de827d0f8e066c11a872c84fb1e14003803f0f7a0e9426f827d106e1ad213ec131046a1cb44df80bb137509a618f88fa84c3083c4aa88e70c75069e0cd831f14f2069c116425786aa22aa128c03f033508ee41b86b0846701543cb4227922a0f0428b421d881e14dc18a420d8daa081e36981e70d8507e638786ff0e22079e15480bb1051079641b869a83c7168c48c89ba83b7029c42241cd839a1c5a0ebc76d0e42066c3b741cd906e1ae20e5c3f50b4506c61d683a50f75068e0d881850169066e15480bb029d066602a88cc80a30004445400780a2091c0cc800700a2068c164819b09be0fdc27c819b099a06f20d1c00700a206640cd84df05920fdc27c800700a206640cd84df05920fdc0d186dd04761ccc44b81bf89fa1f7a0ddc3d103570f6c0d2c41911e1068e0038051033213340cdc86909be0b2405186c10336068627e87168337225c11d86fe8333068400380510332137c16483f7033613e43ea41a1800e014426881988337001c02884cd03330b2426f87130146132427c8718832b1bbc4d086ae80a3001c33d80510cee281c34b819510d6066434682390cfa0aa427c868f0c3a00043458a1f03221a1431982f10ff218340e98678833300043458239135a271c3cd4195800e219c33d4157923213a2028c67b140e1a5c000868b10ce29f443384a709ee1a5427c868f10d60004345820f093e2a1c33f80510c2e1fe44ef82d9053e04dc33a828b02ad01463a087e70d09001e00082410d1609040038697047e19dc11a86150a6a1872003c235048219f411f8677032a1a3c26486910332105c34784df0d26062c028867911e6001c09f81250bc1014615480511369066611a82410cfa0aa411f8677014e19d45638599100a233c4354195846a090411f86770326122c27e8694832709044f1418788d605a42cd859d0b3e17d42b1853b085206d418684c4830714cc10786410e5905ee27c871082cf04c4094895105b1058e23081590845058614a84dc8113147c2a0407f844623f403f855d01110576064819910ea08c20abca3b023a11ec19b4109811e04220a9c28b05121a7202cc35300b1019e1d68066829f0e8c4e6413b82761f3a01bc2b7006d052e145865a827f0ac455e413984d615c2056c205015904be1368a48808b0a5c022412b851616f208dc2a3115d046613182ce804f009c0dd411385022252088c2c91325042e1858a54820b120423b4103869a0bd207fc1f9033503a61428a9081ab146c2e2849f002612fc261833d06e5033e23184be819b04c404d80d680f309d403c86b8818702343a4407984e6099403c86f8817b09945434079930a1d2a010c6d3112e1ca2000c4d300f2000411f83428003008400040b98262026c08940b7848e08fc33d40b194321f7a04fc84b0d7501e600084f9000213f403c405d84e6099413a805c812b060c447408d9256) (ReplayFast.packedGroup 6 0x2a9a033c0010da21eb43bf83a509f21ebc27b813d07ea1d143da405f8026001c15182a907ba01fc02f886f047213e439584f7082e260202fc00700260a8c1ee807f10de001c00982a307ba01fc15480f90256017c36187230e5201f439583f500ce2a9a03ec4f90025017e14f807f01f2052c09580cb01a613e427b83fb01be137c20b883d00be1e243e087d90d721f2c01f83f505f6026405e80dc80bf137c41e83fb01be0aac14f820f00fa05c43bd87690f021aa41368099025e04a44a9805f02be167405a854501ad05c610780df007e208c0b889a7013213820b8c20f07f61eec3b786b30f9209b404c812f093e06344a9815f052d04ae27c871109ee105c51840ff813204e207cc28501fd036611c89ad10660c1a062c20b02e204ba03fc2a900fe08fc44d8239144102b637586f280ff032c05680f900fe1b2c383878502da00043bf84f70f120414107817680ff032c05680f905560aa414f814b09f213dc08283fb00fe0b2c062826d0e7a1a6c30f86b9075a019c01f8a4d123217b2062c4df0dfe1b0438881350e2e1a7c0628a4d06d6138417c89d904fe17aa03fc14b09be13dc082807f01b204aa082ca2907d21754145800f09ba04141c0412b89f204ac08f816b89ee2a3a095c4f90d861afc062828910ee0c1c21d89230461047e085820f007e0fec16c842b0b3a05b430f85450f8e026408f40d99452075406c83e90516003c26e838109ee0416210834a80ff1bfc36087130e12190c082803f089a1b840748877025613dc49884230d3e1c5c52f842f025216742a2856300fe13e409a414b89be0b2415884f9009d03e614f84df046a281441684f9116d02b605682a9053e032c12e82cb059a03fc00080f90e0e1dfc391826d01a61aa207cc0cb09be00040b582c901f213e4027817b037a052a0bdc26d145e1cf434d83f509ee019c35c40f98196097437f86c10e261c3c38680d3007e11341d284f704aa1a7c38b80c9046206040d985670a9217bc06e80f911ca05ea0b5c26b04e21bfc38680d30d3d03fe18282a9053e137c11a825309f213dc07f813b130210f42308432815b0aa414f80cb015a00040b581a30d961c1c3bf87850e4605b406984f70d521e24107812e834706c40d141bd81a61cac361872907ea019a0d8c1ab09a21b5c3de83f500ce2ae20d5c4d109f21f1a069c12b01a5068e06586ff0d821c4c37080e9007e113409584f704aa1a7c38b8a5f019204a43d1823082d702b4154816b0313285c396416b83aa02b4000829f019605ac36587070efe08142d780d302ef04bc354416b83aa02b414f80cb110e034c06c810582f604f406a40d989a2249c36b86b5040a04ba06ac6c10e26113401f801881a70fa4145889309ba094c064845d129e08c2056c2a909be08d436187230e520e9427c84f702761cc409e83f5041e275440b89b0808320b41dd4035893e28aa00cc16903c5004e00380d3002600640208034812b00043db404190de1e2c3e683ad0f8608e40c48732806b004c06986dd10de001c009801901a61f340de87c307ea1e2c01f83ad027a19b43bb87a505f6111c50f8a35043a18043ef873306c60d941b6849b094a12a411a8719008226f42a085610b32047c06d803511ba086c0d14041827a0a7c4e083af122a04142ed84c70a3a15a40fe88fc8033034c00380cb003208e40c2801301a6006400387c3082e1f6c3c583a505f608e439982a90176256411440198026034c36e80190e6613f43ef88970379006600980010f6e034c00384fd0fbe01041ee80190f360ff40d5809480331e2c00c87c28083266c54381bc803313f43ef8405046a1c6400c81bd089e083c16482fb093e17ec05685990df601041684019874a1f7c227820f007e19b43bb87a5055a0aac20b87db093e06342b7801911ea05240b58483016a024c515854101b100662b085631016184406a401381a6001c0658013003208e40c2823901be05dc266823f035b1bfc3878189855204320bbc4cd047e1c4200cc01301a6001c065801907ba05dc0c28265039905de4378176826b1c1c1d687108033032c00c8135030b1e6c4d641358032105c06f80cb026a207409f813d14fe0fd444f89c90b4618cc1e682730b0e23ec0be413581be080c15482ad05561b0c39187210c8e1ca4395872f007e04f409a401990de105c00c814f846a085200cc4cd0031037e0d881e50f05006617f813d03ca080c0ed81ad046a227c38287070e2a18cc318803f05f6111c06f851d0ab2053c1898905031206144ee8019016907960d883a30f01076e15582ad05fe04f410181ad07ea076c11a87050e0e1c5401f8134839b083420b8265054604fc46e85a30b320fd44028729119e1efa0bbc265054613340bb85a307ea06b611a870e82ef133417f413f8f061eec3958a350f9104d61fa82fb088e089c10e860106ca0db44e840bd87161502009c4cd002502561fe84190f5501f603e86d9089e1e1a03ec443088a1b2a009c0d3000e004c11c807d07ba1c7411f86ff082e0c1c04a85810c5a13f45284095916a23ec05783990e1d01f611f81ad10d208e437f81a100670aa400286330ff2230c169820b026201ea009c13501a6001c06582c900260f74019824900fa13f436d88850546001431987f90c52079203ec41704ca0a8c18384fd00fa1cbc3ec820f1186)) (q (ReplayFast.packedGroup 6 0x130c231846d085a056c02c40098016002410f898e801313f400480b08033087c1c24009803200241ee82a3000e002c185805f0df60a4435d86290b3220c40ec823f046a1b74399820f09ce04641f7835080bf08fc02f84c90dea0a4435a405f8016001c3148599100a20c40ec84c90dae1f4410782350e5a22d408c80af10f21ef200cc0090592075441b829a80130a0c04f828104ba001c09880190012132437a401989fa02c411f800b04160b642cf853b0b3617d42cc805f0faa1b74235844b02d20064262842900620c8202fc831100a001c00584df099208d44df872d000a139c47d87d107de2acc3de405189f20ac427e825d000201443da82350e4e0b7401bc23f0da100d61518180802708140b488ea8017001c065800b01b2004a00bc36b0a4e0fbc3f24013802e01fc005805f0026001c056807d006a0f7427b803501be02cc05e825f047202d401b81770e5623ec2c0862d03b2247201bc25f082e1eec3df88dd0c4e076201ac4f70472037c06980f901a2105c07c80df01e600d408680bb0de600dc19540f9820a105c07c41058c1a0b1c4e540d3816a037c38787170e221bfc09e851f0bce034a01ac1d30b32168441885ef006a04f41fa819113621e1a01ac783006a1f2207cc2c90f021eec3e087bf13ee04f41b58443093e0cca056c0170016017c009800700fa02b205ec0df0e0e1c4409e8a83108e034a056c4f701be02b411c80b5017a1f04068c7cb021a1cc205ac0b50e4502f611c841f0236186c09e83f51362179c418851f05d502b606f8a09047203cc05a80ad0f8204343e540b581be1e040868782815b037c07b80bb021a1f241148999136d01fe00b814b0025019e00084f902f500de09880991081005e11f800b802e21bc0054025800205ea00dc7b30f6a225c393400b8016040c0038037002d002e00984f7000e005c02f801300fa01fc1ee800b01aa006c3fd8067111a023c2708a528017293400d88b100161e0c35488830b3208d413e8722801722c41fd803f00161f2c35c83ad04c6220c4dd859d015e251c13f400b9162032c0058261046a0be44d6400b841e00fc1fd82d70b3a158c0d980250f8e1dbc3598263001604b203fc03700360414085806702d61c5a033c3fb041e0b5c2d085ef00ce0eb41308a691361019e38886b304da047a01bc0cb145208d4157401b949a006c095803f0002083c3d886590ed61ebc31d813d075a0dac068859f11d61d1419982e3084e14ec1fc83f31176197a005c037041e00fc46185990b3a167c0c3880503ee158c29d88b5049a093c0b781490cae002a00dc0010efd005e02f8013000e005c03f83dd09ee006c27c80ac8037019c27c84f701be02cc00d87070f021e0c45388da81671c5c3e087cb04be060200dc0f904be236c00d8a870b3220c444f891c80cf13dc27c80b50166019c3c040b58f821f2c4c482350e6102ce27c8235082e02d4079407f80fe13e427b80ad89be105c41e407f80fe052c27c80ad0f021e0c1fa80b3027a163c40d40ad89ee13e406f80ad0e2e1f043e5813d07ea02f40b286f913ce272a05ec7a10cd21dd41bc84d502121be44e580bd06b5042609e826b14c6149c087836d039d02b627c80df01f202b4093813d07f60fa4145811d139611ec3798337021229ba056c20f089e00fc06f88eb05ae05942ce854501ba105c04c832b015903ce4c0872a8037083c227803f0eda19743dd813d06d6098406884e111d60ccc00d809302be127c079407f89ee13e403f87810f121e0c11a820f14f21c8a03fc4f709f208d420b813f130202d43e08a350fb1005e02f8013000e01fc1ee801702e21fea0c0c9c308a905ee26f804f0e1905c627b801700fe13e406f80d502e21b4c36a86c502ef0dac1fa852682e3046c01f80f9041e236c2cc859d1062158c22a890d0f8d046e3de80f789a21c3a00bc0170d961e0403380b389ee1e22033c20f09f21e0c3a38454802f13dc27c80df002e1b4c36d86d507ea115409e80b2802f13e406f8067007e293400b823501ee056c08d88eb036a04f42b087bb0a3e1caa08dc20f14b62a9c4c487c081ef029c14a8220802f00fc1fd811b11d60b5c03b85990b3a168441885450ac617bc1ac80dd046a06cc00b81d702e20bac42a80bb06de14ac3dd86b101ee104208dc20f14b61f0408d86b882e31b6c3e087310d7200fc1d280bb0262244c45a416d80021eba095c0010f6901fe27b807e82171c1c3c286a902da02f6136810e80ff019c03f84f901be0de426a80bd0d961c1c3bd87690ca61e143c087890f062934107816d07ea04f431d812f11d600e40e740bd817a03565478716817b02f406a810390c61b5a06ac10b01aa0fa426e846301f2040c09e8a96820700fc10782d711d616740b689a9133e1f1a07cc70f0e220fd409e874481ab00fc107810b07f60b5c475859d0b4215142f780dd01a6086c08f40d38e1e265c38840bd84ba0a2c1fd80bd023e21b205ec25d01aa03a203fc4f709f208d403f80bd0d961e043c48783041e29e205ec28500ce13e411a807f01be02f436a8a5b0f7600fc05d8077024e0fec1f480a7020502f605e86db04a21f0205ec10b017a043436940bd827a00fc107874509c223ac1fa808f02b6243c19240b581be137c41e813f112e04f4542874480ff037c36187230e521cac09e83f50e8a) (q (ReplayFast.packedGroup 6 0x8600380150dba002c00c80cb046a1ccc15489ad05f20c0c53d87db13221f5200ac015003221bc4f4401d819602a200ac019000e032c11a89ad14f60054132827304ea0f7442584c903dd00560058019000e032c00a8235135a0c0c00e802102e900760058019002a08d4003801d0012029c525838507ae296409e803305a6168c2cc83ef100a0e5c05784c904521cb2019c29f0552074438e4021800e0fec01086a10d6e0aa401a402189be13243e389bf0fa21cb42b28ac6803b007413283dd04ea09cc0008194803b001c0058019002a08d400086d101621eba00ac00b000e032c00a801d0e1600544f4401d803a00560058019000e032c27e801504ca09cc13a807907ba008441b869b046a05f444b835f0119008627e8015000209941ee82190da208d417289ee802b002c00c800701960054181823513590056003800b09fa00540198219046a0082019c7e7083212ba010c1750066008201ac5c10569005600084fd0da21ed400a853305b50066029800b000e032c01a80190e3213443ea82f1016a021a029c059082e014a02cc0350016001c0658309008e014e00c89e8806b006400ec891056100660038019003a08d402c8417006a014c3e687c30e66017605d83a305522b2202cc00b0032007411a800701960c2402c8053008e00d202cc7cd0dba1f0c3ed87330746062c15480bb063e08b2029c00704ca09cc13a83dd118e014c15480bb00b20e8c134405984ae1aca029c6e30a7e1a8201ac00700be027c3e6401d803a105c01a805300ba1b72029c035003a001c11a84fd0032014c3e187df0e66083c154890105ae04c441b86ba80a713f4132827304ea01e41ee817d03fe083c154844b08d218d424d87ee806b007411a8a57000e13f401a87c30fbe1ccc10782a91202230a01ac4c90f4d007600380cb001608d427e80190612007401a804785e2021a00ec053000e0994139827507ba05f4061823b055202ec03c89c5003900d60298175143200ce02c8183050d006600380cb012a08d400087ad0da21c9c15480bb00320e740d3816c8033000439386d109fa04ac44b80158bca1eca004c00b000e032c164825d001201f400c8015047208fc00084f709b605ec3f38385135a0be41818a53027a00cc01a83dd008e166426884090e5900d614580a880671c4c37f87150e2e0aa421f85fb13ad0056005807d00120b2401a800102f602b4005807d003200d427b8063000e097400a83dd0546035446e85991062076401984e707de0e4c1818050806701bc38a4015800e04f40058289051601bc527801500661afc34d86d7018a1b6a00ac25d0e2603a438a87170e4a267424f801480c7002c03e80350002002405980ad0f5d00d6005801900fa097400380cb050a0f741518035046a23742cc8805106226b418184e709ca0fbc1cb80af116a1cbc24f8aa68037000400d40358592002400380cb00fa0a54031828509aa1b5426d821f070a195200cc07d001209740058007006a006402781f9015a2a5c51281e7144100d611c807d001601fc01a80ad89b61f9a01ac07d0012097400380ad003207e40598207000e097405e83dd006a289205ec13d04ba0a2414580cf03ce1b8c07f86a0803301fc03e84db003102b603f807d04ba001c11a80b3017a13dc05686d30dae1b6c01a83dd05120a2c35f80c50d3502b612e800701a604f4144828b0dda033c06883a3041e04bc056815281a70f7401a811a80670a2414586ed0066034637c80ff0d71033e37880ff0d6102f6005807f046a02cc003813d06f201f412e830b0d821c3c38987090e0a00d41d183f507ba0a2c074869f02d2081416c859b0b3a167c2d085f50a8a14ec2f789950fd20cec27b8717089611ac32b8507085102ce0048a52809f137c164804f056101f6004825d000e01f405987cd04721ccc15481e711ba16143e140b3801601f400480070196137c16480b3047202f44d6823f0a060c0c06782f10fce049408389410539033e11f89e8817b01f411c80070012097411f84cd03f102ce03e8009059208fc012407d801601f400380cb01660bc43f38387043e041c05440b5882e0c22059c00905920004368817b00121ebc005807f04ba001c11a80b18e4e0aa446e85a30b320fbc55985c10f6501fe004825d000e0b2400087ad0f5e05ec0f382da80fb01fc03e81b6815b0fd409c8a63011e16842f7841c813f1f0c0f3873280ff001c005800904ba01f438c87cd0dba08d439982a911ba166440281e70f86170446a87da80fb27a4004823500fa001c0058009019626b41818a5902ea097426f84c9137e1f44396856511b901f612e805f800e296426484df137e072c3de405989be0aa44df84c90e65002627c800880a313443e84033841e04bc545400980b206fc02c800b0066002402884170fb608e439982a904ba001c2bd86bb026207c41694009801213f402f84cd0fbd017e00580510066002402c86dd0af6083c00582f104ba001c35d8417025204bc3ed859f02b6127c222853b019e10b202cc4cd00110146513800880672244004c4f900a200240d0825d00a2002454a800b000e0b2402c82390dfe105c38a80330af60a6202cc00b00a2002454a84050af612c452f86c100160bc438c864304ba001c34f81290b3220c420b871514a20ab42cf853b0b3a158c24f8445097e) (ReplayFast.packedGroup 6 0x1f8c14f8a05046a038c39a80bb0031014e02780010d7a132c3f1805d09b21d5c27b89fd12121af414f805b08c62814129845d01da06e411f8a330dbe0474248820f0fae1bf40b4805280bb000402789090002013c26587e3053e0a5426e805d00b71d3c150801b846a1cd2002c04f0002242400084cb009e1f8c00284d90f8a0a7c065801b09f2017c131874f140a08d402d405f8002013c35e82350002132c02787e3053e1cd4150874f14761174519811d06cd006e00084cb009e1f8c3ab84f713fa017c11a83c701360ea409e80010996013c3f187a9053e1cd415082a5054e0f7450280e30035017e000804f000a1af411a800109961d5c02787e309ee27f426c8463053e0b2439a82a107ba28ec129845d146606e408e84910fae1bf44fa805302d208fc36f405984d6097c37e85d70e9d00160278001121208d42658001009e1f8c14f800500b210143e280cb0e6a0a843a78a0500b720b445b405984ba13743e7805b07a60f84131827114661d3c49886fc800b08d400084cb0eae0ea409e804f0fc613dc4fe87a9053e1cd415082a5054e0f74502800501c60ef402e86bd0136006e02c85570aaa15142e7859b0bd203741bf81970252006a02ec7e3050a094c5028101120d016e35e83e302c10166098809b01f501462618945081d013e27784cb038100d622f81fb0959006609e809b019a051c00c4033889605a40d7402589de1c6200dc3a705a900661e380fa801309d40044015911e050c088401384e622b2005c421066d00261368718800f223c0ea81110e3209d403d4005850a1372000c00b000e032c26f8005000208fc00a8239003213e44d6830300121f9c3c981248013002c00080070196001411c8019135a0c0c17c84f709aa28a411f80130012006c019825f04da0f745478025010a1ad2012c4d51452009404286b6804b0aa44dc849f0c0617f42c3862d02ae14a200dc0070016032c0028001047e08e400c84f7135a0be418181ab00271c5438986ff0e2e0aa40094019801600140008015047e001c26f82c900360bc43f38019004a13340dd8503006a1f32012c01909be002c0028001002a001c00d82f1047e0b2438c80250a062a6401ac0331282223a019c2a90b4623741f78599072e20143fb4025800a0004005823f0e32006415480150472001c065801b135a0c0c27e857b14a21a7c319813104ea170a00cc005047208fc51f4015800a08fc1648067002900060008417003213e4002823f000e00241548a53130e046a00cc001082e006a000c00b000a0c24000802509f2006417884f7063a0c6402183450fcd006600482a90066001c4c38019023500260048019031100ce00c802509f206ac38840258012001c0128019153628fc1548033130e1f0a019c4cd0e1e0e8c0d6402580160004184801b05e20c6420987e68037006400d80218faa1334389401b803213242688718803308fc00240018012000400380cb0e4e1eb415480bb002a13e40b6839d04d1005604a8005099a0bda004c239000b002c00380cb002a00d427b8005135a0be418180090d860aa443786db0db21b5c009c8a31371002600380cb000a0b241248035145220040038019002a006c005803511620fec27b8005019626b4181802105f2002452780250066083c009863b07ba166440288310bf6139c558872e80671f4c39889910fb1004e52782c9041e18ec2cc859d0b3e168440288310bf6158c29d87730e5e1f440b7811500e600e415988bb002623ac02484630dee056c02d402180661f2a002c01b006a002c00a84f700320024003806f00a21b5436c86db027a08d4360886f0016001c0658021009e0f74539800480a300d443780070032002c00a803509ee006c00480cb004208d4529804f07ba0354107863b0b3220c40ec805114a1013e514804f07d2292c26e800f08b6015424a404f809e108c0ac80a9109e03ba027c33508c203ba010c29f054600841ee4035800e032c16480350492013c02c892f006a218c02cc04f082e005427b803501aa001c02e8059041e18ec2cc883100be227c3de405f80b20174003820f0c761664418889f006a03da02ec04f00320d7202cc007009e032c14f82a307ba00240ae8254809f00640058015003613dc00380350012032c1848047009e040c52980d5000e083c31d85991062227c00287be809f001c065829f05460f7412a80c902a900d600c80150012001c11a804f006a13dc02c805d00be261c3e08417041e29e4107863b0b3e14ec2ce85630b3220c440285a10f7a1db4107813d0592112c0b7811500e600e415988bb002623ac02484630de2056c0f481eb03ea085a02fc0070e521cc4107892c80bb001c11a8019009e0d7401a405985520d82029c9d510ca0772027c6d50da601743614035802a13dc00d80151162001c065800b00360c24023823500320fec01a8025009e014c3e087d9074602ec18f859680a7083c44b863b12021efa027c7290e621cbc1fa858e806b137c3dd813b14b629dc39540338f92225c395402580120a7c38e802182c6094a00dc0190592006c11a8024803700640058015004213dc00382f509aa000400d87af0e4e27e4154820f0c76166440288d48043001c00a82f5003205b4027823500021eb439382a914f2083c27b812a803313e400ac0150032008438c886f036d)))) (q (q (ReplayFast.packedGroup 6 0x1f9a03ac75d0ece1d4c0338761143e21bc3ad4073868e1c0a033c9ed00c721cc530405f90e6257a02dc46f04f2135a029c3f50721012609b827105b1010e00087b9000a1a62019c209006500ee4058140803b00044b540198ebe1b9c0b486c6802f0a5440980a70711001e2778006802b02ec00c4007800e004636e863f100205d2003c239002a0b24024800707ba099c2798a43054213343e680110f85001e00a805b0092014c00384df09e200742798a27131e005c20b803b0d420264021403b81be0fec164827700be026404e80930d4e18e435586b10d7229d435486b7017602fc221838f0076063a021c3fb02f2105c184804300be290a021c2f1063a10b418c804306ed017e26687c30f161f6c05d893a803b016c00a8219003900ee109803a80b7001c00a8055099a1862024c01500a6137c00382c900920f741338017027a289c0bc848f08320cdc02c80af0032290a020c3ff00820162024c0cb00a60054003805b144e08cc27984f102f2123c3f383ed065e26b402c83b700920b0c063405b802a032c0c28a268093017c4244017899a1d5a00ac23900a60054047804907ba005c11f811109e6019a00bc4f1070e13cc11f86ff0e32044438b87110542132438982f108361c1c09a8016809300540478053000e08fc38c80490bfe1a7c04b870f0dfe13cc388805b12022b1a02dc70f054e0a941d18275026202ec38484f10e2e016c383806308d2263c3894063879a188426b83710c4a20544e7405b84ea0f341d181310e0a190c50a88e508da11a423385f30e261fe420b82d9032e1c5425a84b907e22382024c0cb00e6016a00ac053000e25fc0318049053e032c11f86ff00e61c3c00a84f30e21005605d813d002901ce16184eb018e0e5a031c053000e018c024c3dd13a60124279823f00cd01be1e688e480cf1bfc388870f05420042024c9d309e6019c11f83fb05921bfc38882990d3e0a841e688e30b32166c4f481f70aaa20340bc824d01fa135c0dc80491295019e0338385047e0f9a033c0cb014e26b42db84c908361c4a031c053000e075411f86ff0c861c24382805b0e1e17fc34f813104ea13cc38883a30a7a0f342a085430a8a174c2aa880d0b3a17ac3f580fd09ae2b1c16c87e900ea0a9431b857680b708fc27884f300b60e141c383490bfe0cbc1f683ff10920edc1c9805f84b610e40e384ac80b708fc06585ff0151014e00286d10f6e133400282e680330a8441c40158746022406b4007800e13bc27984f1002a1a6c35f86dd0daa006436d401584720052018c4691429006613883cd00bd005600a801909de1b7200cc007002a1a6c35f827100b611bc0b3859b101a135c1e68018802b13bc0038005006212c400a8405027a018c02987b70df61ccc138820b0e4a16742d085450bde08fc38c80c5013204bc3ea853d02b61f0c033878b0fce0bc4197842d069e125a033c3ad08f1014e13a83cd00be08fc02940638d76133411f869e806306a401884f1143100c62788962800f13bc0038031029e1b7202dc4f10db500c611c800789de001a008c13d1221001e50880310022001c02986fa800f00c4008888f000e1c6434181b6800f016c00389e9027a0b4c2cd880d0b322014266822911f602bc38784f107321c5c20b846f060e135c1de87e680b7001c4f4829f00b6018c05d83a3099a01bc27887170e4a11bc10585990b3e135c2e9853b00cd01be31287f90e4a13c438b4067871a0fbc203884280c71334387405b819628a4278805b077a133438b805f8e4a28742cd405b8fce0aba008c011047e1afa008c19b000a004409e827305a6166c4068037014e016c02e84f108e5017626b83bd0709016e0538385070e0f5c1794011853e0a841ee823f05061b44129881302a200440bf4053899a1b82018c015003313cc36a4015847e13cc54d4007941600160038001000a1c6c00c826d0d7a09ac37e825f1539001611a8001000e006400a874f04ca1f8c11f86df0eae04f400284f713fa083c02d4015800e000400a86bd00ba1f3c1e383a9003209d43f1809b0262001427b823f0fc21b7c1d5820f0f1a0b5c05c859b0b3a16842e685450bde0dfc06e841105be00c41b1801b000a000400380bb00a61f1418d87dc80bb00040038019002a1af413a84f90fc5005600a823f09f213dc11a8001000e1f3c09e86df0fc2083c002805b85ae166440283ab0f1a032c39a805300bd0056003800100321f8c13985ac801309d413286a2800f13bc00a8009002a001a02cc3ff072d005611a84cb09e21f7c0028733047e1b7410780150f8623ec402859909e618ec3e640158fbe1b741078733000a0de427987cd027a0ea41d588070f161f6c43c8303015e039c03b40098032002400a4007803209bc0038018809f08844798956803300640008909046a000400c80590f9e016c3f0805d0dbe045c3c6813d000a0b4c2cc880501961cd4027805f91f61f741af87c480bb000400c823f12110166202800100b1016e0008019099613dc3f1405989961d5a029c20f100d006627789eb046a132c002873309e61f3409e801905a616644028aa9009f001446740198996066a002c00504ba0004027829f0032016438d4019846a19cc14f8735054220843a740058002132c3ab80050002013c4844005809e000402d8053000a0e7c00084cb009e) (q (ReplayFast.packedGroup 6 0x7206dc877003903660ea88a881af243c00e405780ae007206ac1e90039034e0b9801c816f0a4400e40a9851a0072044ca030fbd01fe089801c806b09541298035028a01fc276405189de13ec028406f8526007202ac2090e75014634c80010d01006e42c801c80231a0400086990152004433b86810002015434c401189961a2c3408275026e083c16c859b101a016c00e83cd0b4217bc000869909aa014403786850fce0044266801a80df0c2c1d0836b0d1a10341f7879e80a31a0402880d30d290146340813700021a6413a80510c4a1fe416c820f0cee0156266805480a31a041e6827509ae11a4348813700de0a7c0288677099a02da028c0010d32067c107808905b21a142cc859f0b4225f4023880b0a7617bc22282f900a212cc21840d3800213c434c406f80021a64563859b0b4220342f7806f015313c434a406f879a09d426b80010d321354078805b00de11a400e86850d220bc43f38387002202a2006c00d003903463f0800100cd03363eb80010ebd0326008801c818f001434840c59016062c4028425096208ac05d84ef018900ee225803a80f305a4226820906d60322016c4d1003500961d6813d00490046066800109e200b41ee801100f2034406389fd12c61324523402f854200bc43e40c7827a083c06380d312fa08d4015873281a704f41de86bb04c604a42d085ef11b21e2c10780cb046a1aec1318733015e00ac01e40c7827a032c1de8265099202142d085ef11b2200c00f82350e5a031c05a803c81a30344120885a81a3064c1208696819f001c33b4011847e0042016c281001e0724311802c819b08f44b7823d0661031e00a8a3c815f1a5c00a8732812b09043404025841e022200ac13d002a2a4a00dc3430e2600944f4871909de2134000801a807329ac307402580721c0c000871b004a13244bb405580aa02da01dca0d136500e627f8717019a033c24f82430d82111411b86ff0316091433d864300ee00ec2b0803901a2160c2c085390c5a031c271898b015e0bf41fc82b70b560252068c717093e062c0a085fd0c5a138c4c583ef0e1e24d41cb40cf89ea1c6a066c2c9109a132446840c988d6022e413808a81032654040407f824601fa043c123010d031e2228436803b007426481ec803b1bec00e89f2818b1f043e2893d0f79030e1da807e817f0a14147873680371f8c3ab801b0dbe08fc536401b89ee1f8402684d10e36006c120804280371c6c05f86fd017a0dac22482410d3200fc1d6801b0b7217cc18b88d905be0ef41c0401b875a00fc10787f90c76089400d40bf918a05a430b82410ad223d434c40bd84821a64021813100f21af205cc2410d3101e64ed800e80c312341498060807300e403c406180c2137205ac265054215944ef402f8b32201401740b3865a0cd424940b181620962043c3b9010d028e00086c6812f0ba42d480968127024c45040998126146a04bc0930b7d025604985108103024c040404580be028404a80050c2a05cc2658697008a164c0e140958cf200143734093803e1e6404984c90f49024e04a80010125025627d8754812713bc3d4401787d2005a046c2731055021e202840280ff1014200400387a2000a03ec3db000501de280800280e313cc001406b89f2000a034c4c9033901861f283d50b7500be467897c8007000c0174055833e001a01ec0a3135900be3ab800112d900b60e4805501dd003600683008053003403f4023801a0b0200fc00d1001003e007800d801a090c00f400d803e067c0068851048e026430a401f801a008c0008851012a007c2ec8061005e00a427f82ee80570a844034023801a17c400f85d9012a13c404b401f801a28a430480950c36008c00f861909f6021c03b86148047003433589e509e200042f8401f801a28a430480950c36007c42884f50be2287c2648070803f003404a861b06d6178c0498023005a00bc015820f00d201ac16c859d0b3e158c29d8811098a114c23480710316080401e801f07420e64304401f80d601a416c85a10bde003404a861b005e194400f8089079226c41f7839307e21822035c00d012a186c014802b024e04dc09e860701c21852034c2c909aa003404a861b005a088c017807d048218544d680770c11008e006806b00d20184429802310a200042f884ef0119008e00684fb004502c62178162806b10bc01a407f917a01fa057c42f14a102b643c807e81470c0c03f409f883e01fa04ec42f0611026e217830680ef00344288099041e00fc04980768133003400080070be1025e030802f00520bba04ac0950a02193a04ac00d000213cc2f84077874a00b405d8001001a17c41b5813d01b601dc2a38545053e14ec2f580508127111c2268070811b132c33740718cce105c332402d812601c4125864900d601a4016802b011a137c04a408d801a17c4277808c812b0b14118408d811a19ba049c2370c91023604684cd0c89023611a864880e31924035806900c200b4006802b00e20afc339823105760004428408990322392037c13700dd021e27d84ef0145021610789d480ff01fc38a84d10fd901fe333807f047a1d8400084ef0fb901fe3ed84c910021f4202dc3cd00b501f6327864504de19ba005c38105da002a03dc47503c20d04214403d807a01e610881b280eb13bc03c84f9082e01d203cc4190b62) (ReplayFast.packedGroup 5 0xce053801c80630904017c23d01461b1c0678016805713d400b402980e2005a00dc4ef002f067453680b9033a005c0358a9e802f032c11e87670086006c00e80170fae132445887e2802f029c004823f0dbe00443f08209131e1e3422780170fc611bc046899d123d006e11e8767047e1b7c00887e100121de4338801b00470824024859f0a7616742b1859b0bea15cc2aa8271000a05a4225846b118a05bc03d8429006601540ee804b05d207cc0a684570b4e141404b856b013202441e180e50389007600e86bb09f613bc35e80010d490076460884a8037007c0664011803e13c425884ff09ee019c07180cc80171a5c00287b68013002c0048077048208f400e84ef00361a2c34b80450022278a00dc0770012002c11a823d003a13bc278808900461edc11f86d10eb2083c09e82410036226435780e107ba132401588e880470024120823d0156002a00ec009048208f400580ab0179006e38f8727000a19f2005c23d0482006c004800f12b6002a007c0c70f61002e0058009008613bc06b83dd046a003c005800900ee007405b804e803b00440028727005e1aba007c00b003a001400740118d2e004433a401d801200da00dc00b099e00040048425002b27bc39f400f847e090433b400b80121d64074860a8013002400580a9002a1d4c037876500ee003c064801a802b002400580a910a202dc352809500ce01bc3b2825d00ee00c4509400b801e01dc00580c909de003a005c00b001e13bc0048077011e029c27a8067012a1d94352823f02660f3436380150ea6006e3f38a60802b23644c689dc801f003c0048029003a01bc01180150036033411a871f009a08fc051806701a6137404f815908c6127c4c1803b07ba07f4058825300ae048403240238052007400485b10842008c014c4fb0039008e0048850803b003c004823d01ce1d92004c001001201a4004800100de0b2403080cd0be208d439a823f0dbe13dc068820f0482014400e8077013e00ac1ee80db01620a7c416808705ae0e5c0628598802b029c1c2400b81be003a004c02900ee13bc0648385014a003c0048235135a026c020800a801300a403b84ef01920e1400781590836034c05280a709e208d411f821f019e002401a80ef004602cc03f808301a900261ee80090d76098c057400987ba00245078015016a1a5200ac0af002a283a03bc07100ed03a603789e0818f031c3af40ab808a02aa03bc07700d603a400087e301ce17c2074c06b00ee1d9442880e78992106c06640e380022a7a034c0690fc502f60218758803b02f400e40e183320072030c0610039037e440801c8033075400c40dd88fa))) (q (ReplayFast.packedGroup 4 0x44004847304e6009c36b82410d220b240078025011a166c406805c804f067c1208006804b0094019800e8033198c1104005800a018c3b2400580be001403a807300be001403a8241000e0064035875f012a002403c8066803301ac03380090ebe11ac04a8241009a00443a9802f047e1b1c00c8235006a112c38f8027007a1d6a013c21909aa1d4432683f50746261c05d8989053e0ae415b87fd0e6e02fc013809304a6014c2c881b90bb6174c28e85750ad2179c0ee81df125209ec03680f5010100be035875f001201340338011007200bc23580350bbd00e6033849f00121d6c11f86c700720032017c23f0d8d007605b801c804b028400e401781d6007200ac4ed002d00362258054800f08fc0174005802a1d62001c03b099a289c00887df0002001400a8017000e003400182df05e21e2c3ab803f089e02141d6836b0181000e0028015070e01040008017000e00443ef820f033e001400a80cb001a0864164808f00061e2c0238757027a0214124813910fe167c4be815b0a76111404e842d08c6037425f8059093608bc4244003800a00541de80110fbe000400b8007001a009403e8003034901060028381002900ee000801a801b097c1ee826d003a09ac0064015803e000400a403789de0332005c00b0ec900d610280d90ec5) (q (ReplayFast.packedGroup 3 0x19b43bb800b0012008c00887de8013008401687650006002438c400b804200b43b280290196002c007801900061c6411a801102d21f7c225846b040a00943c580030e3200cc399883b085217e43fc872504ba004c0b482050bf215a44658205019617e42fb87f90c2218ec006829f1112126c1c28017105a02b4061801480331d94065800b00061c64019801d003100b6010869704822972013c02d001d0086264800f804e003c010402789f600da007c00f047a1d7a012c36b0115003e00480110fa6082c000800f04e20904348813105b2166c40680110fa6006c014805b0fa9003e164800f006e1f52007c0010052) (ReplayFast.packedGroup 1 0x1f00060004002823d004d000e0158027000600240cf8006801309040134003803600b400486c7000600c43604009805a00a400780210eca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h58 h66 h73 h92 h113 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R u124 Z3052 124)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1189,Z2430,Z3791⟩,⟨Z360,Z1531,Z2790,Z3945⟩,⟨Z685,Z1791,(R u128 (R u124 Z3309 124) 128),Z4018⟩,⟨Z917,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3575,Z4106⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1339 u89 89) u122 122),(R u121 (R u113 Z2532 113) 121),Z3874⟩,⟨Z478,Z1554,Z2813,Z3963⟩,⟨(R u71 Z745 71),(R (R Z1870 u108 108) u116 116),Z3351,Z4036⟩,⟨Z971,Z2228,Z3618,Z4124⟩⟩,⟨⟨Z164,(R u124 (R u92 Z1436 92) 124),Z2651,Z3902⟩,⟨Z515,Z1594,(R Z2883 u64 64),Z3981⟩,⟨Z807,(R u37 Z1912 37),Z3432,Z4056⟩,⟨Z1041,Z2332,Z3666,Z4143⟩⟩,⟨⟨(R u71 Z319 71),Z1502,(R u113 (R u101 Z2745 101) 113),Z3925⟩,⟨(R Z594 u108 108),Z1723,Z3231,Z3999⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),Z3508,Z4074⟩,⟨Z1102,Z2369,Z3754,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1195,Z2444,Z3822⟩,⟨(R u71 Z368 71),Z1535,Z2795,Z3950⟩,⟨Z701,(R Z1817 u97 97),Z3319,Z4023⟩,⟨Z924,(R (R Z2168 u105 105) u122 122),Z3589,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2564 u49 49),Z3881⟩,⟨(R (R Z487 u66 66) u73 73),Z1560,Z2824,Z3968⟩,⟨Z759,(R u37 (R Z1888 u5 5) 37),Z3373,Z4042⟩,⟨Z977,Z2236,Z3635,Z4130⟩⟩,⟨⟨Z247,(R u92 Z1441 92),Z2659,Z3906⟩,⟨(R Z541 u73 73),Z1606,(R u58 (R u57 Z2951 57) 58),Z3985⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z3437,Z4060⟩,⟨Z1054,Z2343,Z3696,Z4148⟩⟩,⟨⟨(R u71 Z327 71),Z1508,Z2764,Z3931⟩,⟨(R Z621 u5 5),Z1734,(R (R Z3236 u59 59) u64 64),Z4003⟩,⟨Z877,Z2025,Z3515,Z4079⟩,⟨Z1127,Z2374,Z3759,Z1127⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1201,(R Z2461 u64 64),Z3828⟩,⟨Z441,Z1543,Z2799,Z3954⟩,⟨Z705,Z1840,Z3325,Z4027⟩,⟨Z935,(R Z2195 u59 59),Z3599,Z4115⟩⟩,⟨⟨Z141,(R (R Z1393 u89 89) u123 123),(R (R Z2615 u49 49) u59 59),Z3885⟩,⟨Z494,Z1566,Z2859,Z3972⟩,⟨Z770,(R u101 Z1895 101),Z3386,Z4046⟩,⟨(R Z994 u28 28),(R u37 Z2278 37),Z3653,Z4134⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1473 u25 25) u61 61),(R Z2668 u60 60),Z3913⟩,⟨Z557,(R (R Z1628 u28 28) u64 64),(R u58 (R u57 Z2955 57) 58),Z3990⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),Z3446,Z4065⟩,⟨Z1067,Z2356,Z3715,Z4153⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1514,Z2769,Z3937⟩,⟨Z652,Z1752,(R u128 (R u124 Z3295 124) 128),Z4009⟩,⟨Z882,Z2031,Z3524,Z4091⟩,⟨(R u7 Z1145 7),Z2383,Z3763,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,(R u121 (R u113 Z2519 113) 121),Z3854⟩,⟨Z452,Z1549,Z2804,Z3959⟩,⟨(R u71 Z733 71),(R (R Z1865 u108 108) u116 116),Z3335,Z4032⟩,⟨Z958,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3614,Z4120⟩⟩,⟨⟨Z158,(R u124 (R u92 Z1429 92) 124),(R u113 Z2632 113),Z3897⟩,⟨Z500,Z1572,Z2872,Z3976⟩,⟨Z775,(R u37 Z1906 37),Z3395,Z4051⟩,⟨Z1023,(R u101 Z2317 101),Z3660,Z4139⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1498 u89 89) u125 125),(R (R Z2722 u49 49) u61 61),Z3921⟩,⟨(R Z570 u28 28),(R (R Z1632 u28 28) u64 64),(R u128 Z3199 128),Z3994⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u7 Z1974 7) 37),Z3479,Z4070⟩,⟨Z1095,Z2365,Z3722,Z4158⟩⟩,⟨⟨(R u7 Z339 7),Z1520,Z2783,Z3941⟩,⟨Z671,Z1765,(R u128 (R u124 Z3302 124) 128),Z4013⟩,⟨Z903,Z2117,Z3550,Z4101⟩,⟨(R u71 Z1167 71),Z2392,Z3783,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1191,Z2432,Z3792⟩,⟨(R u71 Z363 71),Z1532,Z2791,Z3946⟩,⟨Z689,Z1799,(R u128 Z3314 128),Z4019⟩,⟨Z919,(R (R Z2165 u105 105) u108 108),Z3577,Z4107⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1341,(R u113 (R Z2537 u97 97) 113),Z3875⟩,⟨Z479,Z1557,Z2815,Z3964⟩,⟨(R u71 Z746 71),(R u37 Z1874 37),Z3353,Z4038⟩,⟨Z973,Z2230,Z3619,Z4125⟩⟩,⟨⟨Z186,(R u124 (R u92 Z1438 92) 124),Z2653,Z3903⟩,⟨Z519,Z1595,(R Z2884 u64 64),Z3982⟩,⟨Z809,(R u101 Z1932 101),Z3433,Z4057⟩,⟨(R Z1046 u5 5),Z2333,Z3670,Z4145⟩⟩,⟨⟨(R u71 Z320 71),Z1503,Z2753,Z3926⟩,⟨Z599,Z1724,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4000⟩,⟨Z871,Z2011,Z3510,Z4075⟩,⟨Z1112,Z2371,Z3756,Z4167⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1197,(R Z2458 u64 64),Z3823⟩,⟨(R u1 Z392 1),Z1536,Z2796,Z3951⟩,⟨Z702,Z1818,Z3321,Z4024⟩,⟨Z926,(R (R Z2191 u41 41) u59 59),Z3591,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2586,Z3882⟩,⟨(R (R Z488 u66 66) u73 73),Z1562,Z2829,Z3969⟩,⟨Z764,(R u101 Z1889 101),Z3382,Z4043⟩,⟨Z982,Z2238,Z3645,Z4131⟩⟩,⟨⟨Z261,Z1447,Z2660,Z3908⟩,⟨Z546,Z1608,(R u58 (R u57 Z2952 57) 58),Z3987⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),Z3439,Z4061⟩,⟨Z1056,Z2344,Z3707,Z4149⟩⟩,⟨⟨(R u71 Z328 71),Z1511,Z2766,Z3932⟩,⟨Z628,Z1735,(R u128 Z3247 128),Z4005⟩,⟨Z878,Z2028,Z3517,Z4085⟩,⟨Z1128,Z2375,Z3760,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,(R u128 Z2475 128),Z3829⟩,⟨Z443,Z1544,Z2800,Z3955⟩,⟨(R u7 Z719 7),Z1842,Z3327,Z4028⟩,⟨Z940,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3601,Z4117⟩⟩,⟨⟨Z155,(R u92 Z1423 92),(R (R Z2616 u49 49) u59 59),Z3886⟩,⟨Z496,Z1568,Z2862,Z3973⟩,⟨Z771,(R u101 Z1896 101),Z3388,Z4048⟩,⟨(R Z995 u28 28),(R u37 Z2291 37),Z3654,Z4135⟩⟩,⟨⟨Z287,(R (R Z1495 u89 89) u125 125),(R u37 Z2703 37),Z3915⟩,⟨Z564,(R (R Z1629 u28 28) u64 64),(R u58 (R u57 Z2956 57) 58),Z3991⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1962 7) 37),Z3449,Z4067⟩,⟨(R Z1072 u69 69),Z2358,Z3716,Z4154⟩⟩,⟨⟨Z334,Z1515,Z2771,Z3938⟩,⟨Z664,Z1755,(R u128 (R u124 Z3296 124) 128),Z4010⟩,⟨Z895,Z2033,Z3528,Z4093⟩,⟨(R u7 Z1148 7),Z2385,Z3764,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1305,(R u121 (R u113 Z2523 113) 121),Z3861⟩,⟨Z453,Z1550,Z2806,Z3960⟩,⟨(R u71 Z739 71),(R Z1866 u108 108),Z3338,Z4033⟩,⟨Z964,(R (R Z2221 u108 108) u123 123),Z3615,Z4121⟩⟩,⟨⟨Z159,(R u124 (R u92 Z1430 92) 124),(R u113 Z2636 113),Z3898⟩,⟨Z503,Z1580,Z2875,Z3978⟩,⟨Z776,(R u37 Z1907 37),Z3397,Z4053⟩,⟨Z1025,(R (R Z2325 u105 105) u125 125),Z3661,Z4140⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1499 u89 89) u125 125),(R u113 (R u101 Z2732 101) 113),Z3922⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1666 1) 37),(R u128 Z3200 128),Z3995⟩,⟨Z864,(R u101 (R u71 Z1988 71) 101),Z3481,Z4071⟩,⟨Z1097,Z2366,Z3724,Z4160⟩⟩,⟨⟨(R u7 Z340 7),Z1523,Z2784,Z3942⟩,⟨Z675,Z1773,(R u128 (R u124 Z3303 124) 128),Z4015⟩,⟨Z905,Z2135,Z3564,Z4103⟩,⟨(R u71 Z1171 71),Z2404,Z3784,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1193,Z2435,Z3794⟩,⟨(R u71 Z365 71),Z1533,Z2792,Z3948⟩,⟨Z696,(R Z1813 u97 97),Z3317,Z4020⟩,⟨Z921,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3578,Z4108⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1358,Z2541,Z3879⟩,⟨Z482,Z1558,Z2817,Z3965⟩,⟨(R u71 Z749 71),(R u37 Z1875 37),Z3359,Z4040⟩,⟨Z974,Z2232,Z3620,Z4128⟩⟩,⟨⟨Z187,(R u124 (R u92 Z1439 92) 124),Z2654,Z3904⟩,⟨Z538,Z1603,(R Z2885 u64 64),Z3983⟩,⟨Z810,(R u101 Z1933 101),Z3434,Z4058⟩,⟨(R Z1049 u5 5),Z2340,Z3689,Z4146⟩⟩,⟨⟨(R u71 Z321 71),Z1504,Z2754,Z3928⟩,⟨Z602,Z1726,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4001⟩,⟨Z875,Z2022,Z3512,Z4077⟩,⟨Z1123,Z2372,Z3757,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1199,(R Z2459 u64 64),Z3824⟩,⟨(R u1 Z398 1),Z1537,Z2797,Z3952⟩,⟨Z703,Z1831,Z3322,Z4025⟩,⟨Z928,(R (R Z2193 u41 41) u59 59),Z3595,Z4113⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1366 u28 28) u59 59),(R (R Z2593 u116 116) u122 122),Z3883⟩,⟨(R (R Z490 u66 66) u73 73),Z1563,Z2855,Z3970⟩,⟨Z765,(R u101 Z1891 101),Z3384,Z4044⟩,⟨(R Z991 u28 28),Z2241,Z3651,Z4132⟩⟩,⟨⟨Z264,(R (R Z1469 u25 25) u61 61),Z2663,Z3909⟩,⟨Z547,Z1609,(R u58 (R u57 Z2953 57) 58),Z3988⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z3443,Z4063⟩,⟨Z1058,Z2345,Z3708,Z4151⟩⟩,⟨⟨(R u71 Z331 71),Z1512,Z2767,Z3935⟩,⟨Z635,Z1749,(R (R Z3263 u123 123) u125 125),Z4007⟩,⟨Z879,Z2029,Z3519,Z4087⟩,⟨(R u7 Z1135 7),Z2379,Z3761,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1205,(R Z2483 u108 108),Z3830⟩,⟨Z444,Z1545,Z2802,Z3956⟩,⟨(R u7 Z720 7),Z1843,Z3328,Z4029⟩,⟨Z943,(R (R Z2218 u105 105) u108 108),Z3602,Z4118⟩⟩,⟨⟨Z156,(R u124 (R u92 Z1424 92) 124),(R (R Z2618 u49 49) u59 59),Z3895⟩,⟨Z497,Z1569,Z2863,Z3974⟩,⟨Z773,(R u101 Z1901 101),Z3390,Z4049⟩,⟨(R Z996 u28 28),(R u101 Z2304 101),Z3656,Z4136⟩⟩,⟨⟨Z293,(R (R Z1496 u89 89) u125 125),(R u37 Z2710 37),Z3916⟩,⟨(R Z567 u28 28),(R Z1630 u64 64),Z3158,Z3992⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z3452,Z4068⟩,⟨Z1076,Z2361,Z3719,Z4156⟩⟩,⟨⟨(R u7 Z337 7),Z1516,Z2772,Z3939⟩,⟨Z666,(R (R Z1761 u66 66) u97 97),(R u128 (R u124 Z3297 124) 128),Z4011⟩,⟨Z897,Z2034,Z3534,Z4095⟩,⟨(R u71 Z1158 71),Z2388,Z3776,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1309 u25 25) u28 28),(R u121 (R u113 Z2525 113) 121),Z3866⟩,⟨Z454,Z1552,Z2808,Z3961⟩,⟨(R u71 Z740 71),(R (R Z1868 u108 108) u116 116),Z3339,Z4034⟩,⟨Z966,Z2224,Z3616,Z4122⟩⟩,⟨⟨Z160,(R u124 (R u92 Z1433 92) 124),(R (R Z2645 u116 116) u123 123),Z3899⟩,⟨Z509,Z1591,(R Z2880 u64 64),Z3979⟩,⟨Z777,(R u37 Z1908 37),Z3424,Z4054⟩,⟨Z1028,Z2329,Z3663,Z4141⟩⟩,⟨⟨(R u7 Z305 7),Z1500,(R u101 Z2736 101),Z3923⟩,⟨(R Z572 u28 28),(R u37 (R u1 Z1672 1) 37),(R (R Z3209 u122 122) u125 125),Z3997⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),Z3501,Z4072⟩,⟨Z1098,Z2367,Z3746,Z4161⟩⟩,⟨⟨(R u7 Z341 7),Z1525,Z2786,Z3943⟩,⟨Z678,Z1787,(R u128 (R u124 Z3307 124) 128),Z4016⟩,⟨Z908,(R u58 Z2136 58),Z3572,Z4104⟩,⟨Z1182,Z2409,Z3787,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1194,Z2437,Z3803⟩,⟨(R u71 Z367 71),Z1534,Z2794,Z3949⟩,⟨Z697,(R Z1814 u97 97),Z3318,Z4022⟩,⟨Z922,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3579,Z4109⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2560,Z3880⟩,⟨Z485,Z1559,Z2821,Z3966⟩,⟨Z758,(R u37 Z1883 37),Z3372,Z4041⟩,⟨Z976,Z2234,Z3632,Z4129⟩⟩,⟨⟨(R Z188 u66 66),(R u124 (R u92 Z1440 92) 124),Z2657,Z3905⟩,⟨(R Z540 u73 73),Z1604,(R Z2908 u116 116),Z3984⟩,⟨Z811,(R u101 Z1934 101),Z3436,Z4059⟩,⟨Z1051,Z2342,Z3690,Z4147⟩⟩,⟨⟨(R u71 Z322 71),Z1507,Z2755,Z3930⟩,⟨Z605,Z1727,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4002⟩,⟨Z876,Z2023,Z3514,Z4078⟩,⟨Z1124,Z2373,Z3758,Z1124⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1200,(R Z2460 u64 64),Z3826⟩,⟨Z440,Z1539,Z2798,Z3953⟩,⟨Z704,Z1839,Z3324,Z4026⟩,⟨Z932,(R (R Z2194 u41 41) u59 59),Z3596,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1373 92),Z2594,Z3884⟩,⟨Z493,Z1565,Z2856,Z3971⟩,⟨Z768,(R u101 Z1892 101),Z3385,Z4045⟩,⟨(R Z992 u28 28),Z2276,Z3652,Z4133⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1470 u25 25) u61 61),Z2666,Z3910⟩,⟨Z551,(R Z1627 u28 28),(R u58 (R u57 Z2954 57) 58),Z3989⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1939 101),Z3445,Z4064⟩,⟨Z1064,Z2354,Z3710,Z4152⟩⟩,⟨⟨(R u71 Z332 71),Z1513,Z2768,Z3936⟩,⟨(R (R Z647 u69 69) u73 73),Z1750,(R u128 (R u124 Z3291 124) 128),Z4008⟩,⟨Z880,Z2030,Z3522,Z4089⟩,⟨(R u7 Z1139 7),Z2382,Z3762,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1233,(R u121 (R u113 Z2516 113) 121),Z3832⟩,⟨Z451,Z1546,Z2803,Z3958⟩,⟨(R u7 Z723 7),Z1844,Z3333,Z4030⟩,⟨Z947,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3613,Z4119⟩⟩,⟨⟨Z157,(R u124 (R u92 Z1427 92) 124),(R Z2619 u59 59),Z3896⟩,⟨Z499,Z1571,Z2869,Z3975⟩,⟨Z774,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3393,Z4050⟩,⟨(R Z1019 u116 116),(R u101 Z2311 101),Z3658,Z4138⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1497 u125 125),(R u37 Z2716 37),Z3920⟩,⟨(R Z569 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z3182 u61 61) u64 64),Z3993⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u7 Z1973 7) 37),Z3454,Z4069⟩,⟨Z1087,Z2362,Z3721,Z4157⟩⟩,⟨⟨(R u7 Z338 7),Z1519,Z2780,Z3940⟩,⟨Z670,(R (R Z1763 u66 66) u97 97),(R u128 (R u124 Z3301 124) 128),Z4012⟩,⟨Z899,Z2061,Z3545,Z4099⟩,⟨(R u71 Z1163 71),Z2389,Z3778,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1326 92),(R u121 (R u113 Z2529 113) 121),Z3868⟩,⟨Z455,Z1553,Z2811,Z3962⟩,⟨(R u71 Z742 71),(R (R Z1869 u108 108) u116 116),Z3341,Z4035⟩,⟨Z970,Z2227,Z3617,Z4123⟩⟩,⟨⟨Z161,(R u124 (R u92 Z1435 92) 124),Z2648,Z3900⟩,⟨Z512,Z1592,(R Z2881 u64 64),Z3980⟩,⟨Z778,(R u37 Z1909 37),Z3427,Z4055⟩,⟨Z1032,Z2330,Z3665,Z4142⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1501,(R u101 Z2742 101),Z3924⟩,⟨(R u92 Z575 92),Z1712,Z3211,Z3998⟩,⟨Z866,(R u101 (R u71 Z1999 71) 101),Z3503,Z4073⟩,⟨Z1099,Z2368,Z3752,Z4163⟩⟩,⟨⟨(R u7 Z344 7),Z1526,Z2788,Z3944⟩,⟨Z679,Z1788,(R u128 (R u124 Z3308 124) 128),Z4017⟩,⟨(R Z913 u66 66),(R Z2139 u41 41),Z3574,Z4105⟩,⟨Z1187,Z2420,Z3789,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
