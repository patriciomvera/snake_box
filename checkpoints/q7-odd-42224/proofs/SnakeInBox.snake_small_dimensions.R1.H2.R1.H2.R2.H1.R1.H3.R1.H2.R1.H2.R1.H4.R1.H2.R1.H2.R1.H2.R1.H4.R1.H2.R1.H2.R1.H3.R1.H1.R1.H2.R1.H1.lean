import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2456849 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 102266124582956) (lf 548899) (lf 548899)) (lf 106114751783085) (lf 122060287918278) (lf 827445)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026797) (lf 140202833862875) (lf 141304224686273)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 66527500754985) (lf 3522875)) (node (lf 1400875) (lf 14832771277) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 13221601413) (lf 13422362676) (lf 13221601413) (lf 13221601413)) (lf 8855301943827497320592) (lf 123709622493385) (lf 17114816747)) (node (node (lf 10330573028832560971784) (lf 16107044943) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 68723570745373) (lf 9445746397716005191888) (lf 3416479)) (node (lf 1351717) (lf 125907840344261) (lf 132506789404873) (lf 3539273)) (node (lf 1417261) (lf 1958095) (lf 69826438291503) (lf 12482723864))) (node (node (node (lf 110510650499205) (lf 123157785346106) (lf 110510650499205) (lf 110510650499205)) (lf 1515577) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356244527) (lf 130307497681093) (lf 3375385)) (node (lf 95119098552453) (lf 44535120453641) (lf 9150666052579047833768) (lf 3375457)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 62129722499121) (lf 10469408796))) (node (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 139103322218709) (lf 1153061708313116862)) (node (node (lf 6375596059) (lf 139654083887216) (lf 6375596059) (lf 6375596059)) (lf 17114325167) (lf 128108608643271) (lf 3457321)) (node (lf 1035923583082487970) (lf 12175328519692063703106) (lf 62129722662989) (lf 3408241)) (node (lf 26941189365801) (lf 121510330785941) (lf 9445818463007429755056) (lf 11274715176)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 132504104607919) (lf 48933972287513) (lf 141303956185305)) (node (node (lf 15944596496389) (lf 123158724870216) (lf 15944596496389) (lf 15944596496389)) (lf 33539064504349) (lf 1843297) (lf 141303956119745)) (node (lf 123158188531868) (lf 565315) (lf 62129454227497) (lf 3408193)) (node (lf 10994736874783114616866) (lf 13758931085) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 15033172020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538661720085) (lf 1794139) (lf 16846119099)) (node (node (lf 32437673631771) (lf 16912449615) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 9445746396616225063072) (lf 3383707)) (node (lf 55528357404707) (lf 125907571875973) (lf 128108608430249) (lf 3260747)) (node (lf 90673421238059478307651620) (lf 62128917192781) (lf 132507192058031) (lf 647192))) (node (node (node (lf 109960827576452) (lf 136351925076026) (lf 109960827576452) (lf 109960827576452)) (lf 31339638497305) (lf 53332555767885) (lf 1139548160517701820)) (node (node (lf 103914654638235) (lf 139653010145376) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956063) (lf 128108474179749) (lf 3490073)) (node (lf 774711505958748292) (lf 99135754527523827993837576) (lf 16040960235) (lf 3490145)) (node (lf 7449485359) (lf 8265082710607389065360) (lf 13577312605488510795824) (lf 109961632350236))) (node (node (node (lf 3288473613) (lf 13423370312) (lf 3288473613) (lf 3288473613)) (lf 1414163272302936090) (lf 139103322218653) (lf 141304359002337)) (node (lf 35736342749209) (lf 35738356260913) (lf 1071984270166999206) (lf 3391789)) (node (lf 89464347826477860678582308) (lf 1925325) (lf 62129722466349) (lf 3506545)) (node (lf 62126769446959) (lf 121510330671253) (lf 1859795) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 131952938975276) (lf 4630585349) (lf 4630585349)) (lf 106114751766673) (lf 66526963769369) (lf 140754200363192)) (node (node (lf 46730922074117) (lf 136352864600136) (lf 46730922074117) (lf 46730922074117)) (lf 35738221977629) (lf 106389051217826615441096736) (lf 3187075)) (node (lf 11208532131) (lf 1728707) (lf 66528037642281) (lf 3522881)) (node (lf 129204227498147) (lf 8707854109071898083468) (lf 8855504637150434525356) (lf 425991))) (node (node (node (lf 1122313) (lf 16643981364) (lf 1122313) (lf 1122313)) (lf 12416606375) (lf 14832853203) (lf 141304224768221)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472877) (lf 15772475619) (lf 3195149)) (node (lf 29139809902597) (lf 7822338331541218279556) (lf 136904835899593) (lf 3342673)) (node (lf 130304007577771) (lf 62128917192721) (lf 140203773452463) (lf 15301640216))) (node (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (lf 66524816023593) (lf 68725987057693) (lf 210015244632158)) (node (node (lf 103914654638229) (lf 138553766936676) (lf 103914654638229) (lf 103914654638229)) (lf 106115691405487) (lf 1062975421309026468) (lf 3277083)) (node (lf 10847144907794593103878) (lf 128106595147973) (lf 16846282987) (lf 3424615)) (node (lf 16040468655) (lf 14698586323) (lf 141303419363565) (lf 123155772080156))) (node (node (node (lf 9731940489) (lf 15301640259) (lf 9731940489) (lf 9731940489)) (lf 7010609527555859234970) (lf 139103053652125) (lf 141304358969537)) (node (lf 35736342732817) (lf 11806208975238779568160) (lf 62129454243941) (lf 3375413)) (node (lf 128105521225897) (lf 1925339) (lf 139104396091627) (lf 3424633)) (node (lf 62125695672337) (lf 990909030104334484) (lf 1024121) (lf 123156577386536)))) (node (node (node (node (lf 10000343173) (lf 12482723892) (lf 10000343173) (lf 10000343173)) (lf 132504104607913) (lf 16711885013) (lf 17114833147)) (node (node (lf 10470203524) (lf 14228774996) (lf 10470203524) (lf 10470203524)) (lf 68723839311901) (lf 12986944727638820388896) (lf 3285391)) (node (lf 11476983971) (lf 55530505183301) (lf 136904835916005) (lf 3375433)) (node (lf 837765199746654370) (lf 909391) (lf 69826572574823) (lf 10469212184))) (node (node (node (lf 40133852274697) (lf 13087752250) (lf 40133852274697) (lf 40133852274697)) (lf 12819259559) (lf 16846151899) (lf 139105067049149)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 1135012671898730668) (lf 1876069) (lf 3244303)) (node (lf 88255274414894044227608580) (lf 12027628456416746422278) (lf 136905372803241) (lf 3277149)) (node (lf 130304812884133) (lf 114912724066449) (lf 9372026984762097385646) (lf 16912449560))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 16711688377) (lf 139103053766869) (lf 141304358887615)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117039) (lf 1612349146718330918) (lf 3227943)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 1941613) (lf 3441003)) (node (lf 16040452263) (lf 6241820693) (lf 9445818464107210014928) (lf 136349911810076))) (node (node (node (lf 14026940553) (lf 16643981379) (lf 14026940553) (lf 14026940553)) (lf 9224218816401005428890) (lf 69825498701915) (lf 141304224751857)) (node (lf 53330676293657) (lf 106115691421881) (lf 66528037642343) (lf 3522869)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 139104127639725) (lf 3539321)) (node (lf 62126769446929) (lf 1777875) (lf 1024101) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849709) (lf 1777753) (lf 696373)) (node (node (lf 1220629) (lf 13422420040) (lf 1220629) (lf 1220629)) (lf 35738222026781) (lf 17114603743) (lf 141304224555201)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 57731273269289) (lf 3195197)) (node (lf 32438747504683) (lf 15906513101) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 11074183301) (lf 647220) (lf 11074183301) (lf 11074183301)) (lf 1532083) (lf 136904298930389) (lf 17114816731)) (node (node (lf 10330573028833030774792) (lf 16107823216) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3449251)) (node (lf 24741763391523) (lf 112713432342661) (lf 132506789404841) (lf 3162443)) (node (lf 59926672416811) (lf 1712209) (lf 132507192090855) (lf 12885426200))) (node (node (node (lf 110512261111941) (lf 125356808634426) (lf 110512261111941) (lf 110512261111941)) (lf 35737953542185) (lf 1810525) (lf 1153060609606910172)) (node (node (lf 85837127663781805736280076) (lf 131956428636256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738356244511) (lf 130307497681061) (lf 3408153)) (node (lf 125905692598437) (lf 44535120437257) (lf 1925227) (lf 3408225)) (node (lf 8707709974640019669132) (lf 132505178546321) (lf 13577312605488510992464) (lf 102265050841116))) (node (node (node (lf 1695919) (lf 138551351017536) (lf 1695919) (lf 1695919)) (lf 1414164371881812010) (lf 123709890928797) (lf 1148555359906676926)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 1144019871287689390) (lf 131407277777095) (lf 3506473)) (node (lf 1384489) (lf 1695949) (lf 62129722662957) (lf 3441009)) (node (lf 62125695688749) (lf 121510599237829) (lf 2056419) (lf 102265856147496)))) (node (node (node (node (lf 13020446852) (lf 116559775957036) (lf 13020446852) (lf 13020446852)) (lf 106114751766697) (lf 66526426865689) (lf 141303956185273)) (node (node (lf 29139004497941) (lf 125357748158536) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860085) (lf 53332690051153) (lf 9482770506747171700960)) (node (lf 123158188531856) (lf 581699) (lf 66527500738601) (lf 3440961)) (node (lf 96218878664867) (lf 15906611405) (lf 130307497500845) (lf 3473791))) (node (node (node (lf 73735) (lf 15301640244) (lf 73735) (lf 73735)) (lf 4094074917) (lf 6376104027) (lf 2072701)) (node (node (lf 32437539397651) (lf 16913129596) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 15504023779) (lf 3178761)) (node (lf 29140078370853) (lf 125908377247941) (lf 136905372803301) (lf 3342667)) (node (lf 90673421238059478307602444) (lf 62128917192777) (lf 140203907735727) (lf 1695768))) (node (node (node (lf 9887797112474236461060) (lf 138550948364346) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 66524279119913) (lf 68725987057749) (lf 1153060608667254972)) (node (node (lf 121506840682651) (lf 126459138850916) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705583) (lf 1062977070778040516) (lf 3522841)) (node (lf 1026913085091496068) (lf 99135754527527676485877768) (lf 15906726115) (lf 3514795)) (node (lf 7449468971) (lf 8855446076609906966672) (lf 13577312605488242360368) (lf 10469629980))) (node (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (lf 1414164371814563866) (lf 139103053717709) (lf 141304359002305)) (node (lf 53330676293663) (lf 35738356228145) (lf 1044962122311188646) (lf 3440943)) (node (lf 89464347826477860678582280) (lf 1925327) (lf 68726792429613) (lf 3539313)) (node (lf 35737416605737) (lf 990910679573217476) (lf 1859763) (lf 11274936360)))) (node (node (node (node (lf 1409392645) (lf 136350985551916) (lf 1409392645) (lf 1409392645)) (lf 132504104607917) (lf 66526426767385) (lf 140754200232120)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311925) (lf 12986944728738600517664) (lf 3195139)) (node (lf 11476967587) (lf 1859779) (lf 62129453998121) (lf 3547567)) (node (lf 129205167038635) (lf 663631) (lf 1957999) (lf 13422362631))) (node (node (node (lf 22541666164741) (lf 16912449588) (lf 22541666164741) (lf 22541666164741)) (lf 1515699) (lf 16846135515) (lf 141304224768189)) (node (node (lf 12483526811) (lf 125358553464916) (lf 12483526811) (lf 12483526811)) (lf 139101174472861) (lf 15504007331) (lf 3244301)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 136904835899561) (lf 3391829)) (node (lf 103915460059301) (lf 101553310987325458780586000) (lf 9372026984762366017742) (lf 15435874328))) (node (node (node (lf 95118293082253) (lf 12885549120) (lf 95118293082253) (lf 95118293082253)) (lf 66524816023577) (lf 105181121517887267174711324) (lf 210015244632126)) (node (node (lf 103914386137229) (lf 139653278580836) (lf 103914386137229) (lf 103914386137229)) (lf 140200686117051) (lf 1062977070777794724) (lf 3391773)) (node (lf 11342766243) (lf 128107668971721) (lf 16040943787) (lf 3457383)) (node (lf 11745452199) (lf 1794259) (lf 132507192107217) (lf 125354795368476))) (node (node (node (lf 10805715085) (lf 15302418532) (lf 10805715085) (lf 10805715085)) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 141304358904033)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 66527500755045) (lf 3391797)) (node (lf 128105521160329) (lf 1053962173398220994) (lf 132507057873069) (lf 3449251)) (node (lf 35737416572945) (lf 990910679573102740) (lf 991333) (lf 125355600674856)))) (node (node (node (node (lf 11074084997) (lf 12885426228) (lf 11074084997) (lf 11074084997)) (lf 132503030800529) (lf 15101272265) (lf 16980599019)) (node (node (lf 14228299908) (lf 15034081376) (lf 14228299908) (lf 14228299908)) (lf 33538661785629) (lf 123710025212121) (lf 3293443)) (node (lf 15235080355) (lf 55531042054213) (lf 128108608659657) (lf 3424585)) (node (lf 1053937981860438178) (lf 1712335) (lf 62129856897071) (lf 11274616856))) (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 1466535) (lf 14967070875) (lf 141304224653533)) (node (node (lf 33537319477269) (lf 138552693194836) (lf 33537319477269) (lf 33537319477269)) (lf 1135011022429847708) (lf 59930162274341) (lf 3260687)) (node (lf 95119098552483) (lf 15503794375) (lf 136904835670185) (lf 3277151)) (node (lf 6936768500368374268044) (lf 132506252353741) (lf 9372022478413690945710) (lf 17046683672))) (node (node (node (lf 918820095555379332) (lf 125357211287616) (lf 918820095555379332) (lf 918820095555379332)) (lf 16711622825) (lf 121510733455517) (lf 1153061709118554334)) (node (node (lf 8117414155484147122316) (lf 139653412798566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325103) (lf 1612345848116068390) (lf 3375401)) (node (lf 15503532199) (lf 8560262138234951729288) (lf 62129722712165) (lf 3178861)) (node (lf 16040583343) (lf 12544200349672429617172) (lf 9445818464107210014896) (lf 138548935098396))) (node (node (node (lf 11879587985) (lf 16644595832) (lf 11879587985) (lf 11879587985)) (lf 9224227823600260169882) (lf 69825498701855) (lf 141304224751841)) (node (lf 53330676293649) (lf 106115557171377) (lf 62129454243913) (lf 3359035)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 139104396091621) (lf 3187075)) (node (lf 91880723694654925561987088) (lf 1827033) (lf 1024085) (lf 138549740404776))))) (node (node (node (node (node (lf 1335429) (lf 13087637548) (lf 1335429) (lf 1335429)) (lf 106114751783081) (lf 53332287332425) (lf 2039929)) (node (node (lf 29138736029715) (lf 13893173320) (lf 29138736029715) (lf 29138736029715)) (lf 68723839311931) (lf 17114587355) (lf 141303956250849)) (node (lf 105563922071696) (lf 9445602264933327044768) (lf 66528037642341) (lf 3350935)) (node (lf 32438613270563) (lf 14832738501) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1695796) (lf 13221666949) (lf 13221666949)) (lf 1466531) (lf 136903762026697) (lf 17114816699)) (node (node (lf 84628054252200188107194376) (lf 16643981391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187741) (lf 9445746397716005126304) (lf 3482023)) (node (lf 29139809902627) (lf 125908377215173) (lf 136904835915977) (lf 3195211)) (node (lf 33538393350181) (lf 53331750395977) (lf 140203907735787) (lf 1597464))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 35737953542169) (lf 53332555817045) (lf 1153060609606910140)) (node (node (lf 85837127663781805736230924) (lf 136354475212896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956091) (lf 130307766132933) (lf 3424537)) (node (lf 125905424130181) (lf 99135754527527676485877828) (lf 7449960491) (lf 3440993)) (node (lf 8707709976289488437388) (lf 132506252353681) (lf 13577312605488510992432) (lf 105563585773596))) (node (node (node (lf 13825851536) (lf 139650862661696) (lf 13825851536) (lf 13825851536)) (lf 1414164371881811994) (lf 139103322218701) (lf 141304359002361)) (node (node (lf 18144022470681) (lf 139654620758136) (lf 18144022470681) (lf 18144022470681)) (lf 1581121) (lf 131407143526599) (lf 3522857)) (node (lf 57727112224777) (lf 1679555) (lf 68727060930637) (lf 3457393)) (node (lf 35737416622121) (lf 121510599237781) (lf 2056403) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (lf 97318390276241) (lf 66526963769417) (lf 141303956054201)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 33539064438813) (lf 53332690018385) (lf 9482770506746634698944)) (node (lf 2617548835) (lf 1614019) (lf 57731139051561) (lf 3473729)) (node (lf 102816082665643) (lf 14832738445) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 319495) (lf 15435874356) (lf 319495) (lf 319495)) (lf 4094074901) (lf 1558297154291458074) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 17046683727) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 15772459235) (lf 3326217)) (node (lf 24741763391493) (lf 117111747289221) (lf 132506789388489) (lf 3178833)) (node (lf 97318390292645) (lf 53331750363153) (lf 140203773485287) (lf 14227767320))) (node (node (node (lf 9887797121270329483268) (lf 139650460008506) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 66524279119897) (lf 53332555767837) (lf 2089087)) (node (node (lf 103914386186389) (lf 131956697071716) (lf 103914386186389) (lf 103914386186389)) (lf 69823216705567) (lf 1062977070778040484) (lf 3195163)) (node (lf 1368103) (lf 99135754527527676485861384) (lf 15906726059) (lf 3539297)) (node (lf 91277957943850287122169894) (lf 8855446076609906933904) (lf 13577312604388730732592) (lf 13892812828))) (node (node (node (lf 3288604689) (lf 14228676692) (lf 3288604689) (lf 3288604689)) (lf 105016045559987) (lf 121510330736797) (lf 141304358969585)) (node (lf 35736342732825) (lf 96716463925156082222497824) (lf 1071984270166769830) (lf 3178801)) (node (lf 89464347826477860678565896) (lf 1794243) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 62125695672361) (lf 990910679573217428) (lf 1728691) (lf 13892911144)))) (node (node (node (node (lf 4630618117) (lf 138550008840236) (lf 4630618117) (lf 4630618117)) (lf 132503030833297) (lf 15101272277) (lf 136904768684216)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 35738221912093) (lf 12986944728738600452128) (lf 3227907)) (node (lf 12013838499) (lf 1613893) (lf 66527500509225) (lf 3227973)) (node (lf 129205167055019) (lf 647239) (lf 62129856929895) (lf 14227767303))) (node (node (node (lf 40133852209157) (lf 17046683700) (lf 40133852209157) (lf 40133852209157)) (lf 1564857) (lf 14832853147) (lf 139105067180253)) (node (node (lf 14631010459) (lf 126458065109076) (lf 14631010459) (lf 14631010459)) (lf 139100905906333) (lf 15772442787) (lf 3162383)) (node (lf 29140078338053) (lf 8412670170696942895236) (lf 128108474212521) (lf 3539285)) (node (lf 130303739125925) (lf 101553901283135817486237712) (lf 8855513644349823500462) (lf 16107044888))) (node (node (node (lf 112711552868493) (lf 13893107776) (lf 112711552868493) (lf 112711552868493)) (lf 66524279021593) (lf 123709890978005) (lf 210015244501054)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 12953575599) (lf 1892455) (lf 3522845)) (node (lf 127004935774371) (lf 8560262142083443769540) (lf 15772442795) (lf 3539303)) (node (lf 12819226795) (lf 1744981) (lf 141303419363505) (lf 126454307012636))) (node (node (node (lf 10805715081) (lf 15436636262) (lf 10805715081) (lf 10805715081)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 141304358904001)) (node (lf 35736342700049) (lf 11806208975238511067168) (lf 57731273498697) (lf 3473717)) (node (lf 6789194545579406164104) (lf 1679437) (lf 139104127639781) (lf 3473785)) (node (lf 62126769446953) (lf 14967054547) (lf 991317) (lf 126455112319016)))) (node (node (node (node (lf 13221568645) (lf 548916) (lf 13221568645) (lf 13221568645)) (lf 132504104607889) (lf 16711950553) (lf 16980599003)) (node (node (lf 31338296188937) (lf 15301640271) (lf 31338296188937) (lf 31338296188937)) (lf 68723570810925) (lf 141302345490653) (lf 3326211)) (node (lf 15235113123) (lf 97926681079912863791333380) (lf 128108608659625) (lf 3457353)) (node (lf 1053944578930204834) (lf 1695943) (lf 69826572574767) (lf 11543085080))) (node (node (node (lf 79791760605864921497911300) (lf 13893058618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1564839) (lf 14698569883) (lf 141304224653501)) (node (node (lf 51131384569877) (lf 139652204838996) (lf 51131384569877) (lf 51131384569877)) (lf 1135012671898615964) (lf 130307766132963) (lf 3293455)) (node (lf 125905424130211) (lf 1035941177416278210) (lf 9150666052579048063176) (lf 3318163)) (node (lf 8707709976289488486564) (lf 123709085556881) (lf 1974385) (lf 92369446043676))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 136902151184553) (lf 139103053766813) (lf 1153061709118554302)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114325179) (lf 13208364209916567142438) (lf 3408169)) (node (lf 15503515811) (lf 8560262142083443769480) (lf 62129722712109) (lf 3285391)) (node (lf 8781505959783715651750) (lf 119311307530437) (lf 9445818464107209818288) (lf 139648446742556))) (node (node (node (lf 14027071633) (lf 16912449603) (lf 14027071633) (lf 14027071633)) (lf 1548349) (lf 12913288357382577569822) (lf 141304224751809)) (node (lf 106113677893777) (lf 141300197728417) (lf 62129454243881) (lf 3391803)) (node (lf 8560118009301034123400) (lf 5167947789) (lf 132507057823949) (lf 3219847)) (node (lf 91882494582086001678942224) (lf 1777863) (lf 1024053) (lf 139649252048936))))) (node (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (lf 132503030849705) (lf 53332287332377) (lf 1693419987324829752)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 33539064504365) (lf 1144037465621479630) (lf 141303956250817)) (node (lf 123156108116112) (lf 9445602263833815416992) (lf 62129454227529) (lf 3375425)) (node (lf 58827831877675) (lf 15906480325) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 13221798021) (lf 14227767348) (lf 13221798021) (lf 13221798021)) (lf 12550824099) (lf 136904298930377) (lf 16846250171)) (node (node (lf 1269787) (lf 16644694136) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 9445746397715736690848) (lf 3547567)) (node (lf 55528088969251) (lf 117111478853765) (lf 136904835915945) (lf 3244363)) (node (lf 90671650296583557193433100) (lf 62127843418185) (lf 140203907735783) (lf 13422362648))) (node (node (node (lf 92368641532036) (lf 131953878499386) (lf 92368641532036) (lf 92368641532036)) (lf 66524816023605) (lf 53332555816989) (lf 1153060609606779068)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956079) (lf 130307766132901) (lf 3473689)) (node (lf 125905692565637) (lf 99135754491495030974873608) (lf 1630363545496281130) (lf 3473761)) (node (lf 3288719399) (lf 8855446076609906966728) (lf 111225344864161882050265136) (lf 13087506460))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 11584834534455803985946) (lf 123709890863261) (lf 141304359002353)) (node (node (lf 35736342749213) (lf 139654889193596) (lf 35736342749213) (lf 35736342749213)) (lf 35738356260921) (lf 1071984270166999238) (lf 3309867)) (node (lf 89462576903014139050622984) (lf 1794253) (lf 68727060930605) (lf 3482023)) (node (lf 62125695688745) (lf 119311307415701) (lf 2056371) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 132503030833321) (lf 53332287234073) (lf 140754200363224)) (node (node (lf 29138736029701) (lf 131954818023496) (lf 29138736029701) (lf 29138736029701)) (lf 35738221977645) (lf 12986944728738600517712) (lf 9482770504547611443392)) (node (lf 2885984291) (lf 1630403) (lf 66528037642313) (lf 3506497)) (node (lf 102815948431523) (lf 15906480269) (lf 9298240007368016167116) (lf 3539327))) (node (node (node (lf 581639) (lf 16107044916) (lf 581639) (lf 581639)) (lf 11363464596172608667668) (lf 14967087323) (lf 141304224768237)) (node (node (lf 10404368998033204142098) (lf 17047347326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557073053) (lf 15369789603) (lf 3178765)) (node (lf 55528357437477) (lf 125908377182341) (lf 132506789388457) (lf 3211601)) (node (lf 103915728511147) (lf 62127843385361) (lf 140203773485231) (lf 15033171992))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 35737953443865) (lf 53332555702301) (lf 69826438225983)) (node (node (lf 121506572230797) (lf 136354743648356) (lf 121506572230797) (lf 121506572230797)) (lf 12953575611) (lf 1044961022799544484) (lf 3244315)) (node (lf 56628003282983) (lf 114912455614661) (lf 16040943843) (lf 3359079)) (node (lf 12819243183) (lf 1745107) (lf 132507192107241) (lf 116558702215196))) (node (node (node (lf 5436219409) (lf 15033983072) (lf 5436219409) (lf 5436219409)) (lf 105016045559963) (lf 139103053717661) (lf 141304358969569)) (node (lf 53328528777241) (lf 11806208975238779568176) (lf 1908841) (lf 3309873)) (node (lf 128104447402149) (lf 1925315) (lf 132507057873125) (lf 3375481)) (node (lf 62126769446957) (lf 972894631594852500) (lf 137454121795762) (lf 116559507521576)))) (node (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 106114751733905) (lf 14564368585) (lf 1153058409375531192)) (node (node (lf 117108525670533) (lf 14227767375) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311917) (lf 12986944728738332016672) (lf 3252619)) (node (lf 15235063971) (lf 46734412161093) (lf 132506789404901) (lf 3342663)) (node (lf 129205167022243) (lf 778319) (lf 69826572574827) (lf 16643981319))) (node (node (node (lf 22541666230281) (lf 105565599039546) (lf 22541666230281) (lf 22541666230281)) (lf 1515687) (lf 14967070931) (lf 139105067180221)) (node (node (lf 14631256219) (lf 131955623329876) (lf 14631256219) (lf 14631256219)) (lf 864795044787617948) (lf 8634112179769926238370) (lf 3211535)) (node (lf 55528894341157) (lf 1630279) (lf 136905372803273) (lf 3359067)) (node (lf 130304812884139) (lf 132505178579145) (lf 9372026984762365821102) (lf 16643981336))) (node (node (node (lf 95118293049477) (lf 116561118134336) (lf 95118293049477) (lf 95118293049477)) (lf 12953526441) (lf 139103322218715) (lf 1720444884026638398)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114341567) (lf 1612349146718330950) (lf 3227941)) (node (lf 11745435815) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 3391851)) (node (lf 16040452267) (lf 51132995510293) (lf 141303419347153) (lf 131951865233436))) (node (node (node (lf 11879456905) (lf 16107724912) (lf 11879456905) (lf 11879456905)) (lf 9224227824150619963546) (lf 1826911) (lf 141304358772929)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 57731273498665) (lf 3506485)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 130307900350637) (lf 3506553)) (node (lf 62125695639569) (lf 14564352199) (lf 991285) (lf 131952670539816)))) (node (node (node (node (lf 10000375941) (lf 1597492) (lf 10000375941) (lf 10000375941)) (lf 8855234388183685070992) (lf 16711885001) (lf 16980598971)) (node (node (lf 10330573028833030774804) (lf 15302516836) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 68723570810909) (lf 141302345474257) (lf 3350935)) (node (lf 8338730055520019054755) (lf 117111747322053) (lf 136905372803303) (lf 3490121)) (node (lf 1053944579064422562) (lf 1827023) (lf 69826438324271) (lf 426008))) (node (node (node (lf 92918464454789) (lf 116560715481146) (lf 92918464454789) (lf 92918464454789)) (lf 104465954128038) (lf 16846119067) (lf 141304224522429)) (node (node (lf 85837127537679366701088780) (lf 125359358771296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1564735) (lf 128108474425541) (lf 3326223)) (node (lf 125905692565667) (lf 1646665) (lf 8855486620552901755048) (lf 3342687)) (node (lf 8707655931444491223180) (lf 132505178579089) (lf 62129856716849) (lf 94568469331996))) (node (node (node (lf 9961593105864873607174) (lf 131954281152576) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 136352328261800) (lf 123709890928845) (lf 1153061709118423230)) (node (node (lf 4228112411) (lf 138554572243056) (lf 4228112411) (lf 4228112411)) (lf 140200551866543) (lf 131407277777123) (lf 3424553)) (node (lf 15503581351) (lf 8560262142083443753096) (lf 68727060930661) (lf 3375473)) (node (lf 1450033) (lf 121510330785989) (lf 9445818464106941382832) (lf 94569274638376))) (node (node (node (lf 14027202705) (lf 16913031292) (lf 14027202705) (lf 14027202705)) (lf 35738222026805) (lf 15101321435) (lf 141304224686305)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 66527500755017) (lf 3506491)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 132507057823917) (lf 3391869)) (node (lf 97318524526761) (lf 1827015) (lf 827477) (lf 11543150636))))))
set_option maxRecDepth 524288 in
private def p2456849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x297447246cb81a20262353c6a70d9529a60f7825312f9299e20c83ec934f091443246b78d6e017a47ec619145a22f444088af134e23f41958a6591a6297e30088348d4b05b437086a50d8e028a47ec619110222bc51688bd14be239430d88fd0bca298e20c83ea923708bc48d80a494c310643074a5f8c3229762fb883494b71794254837f07d52966292860e930326043704a578d4a1b8252ac14d047d294e02f872d0ef61ad2528c53b149f107c30a4a4d81e625f64be8606949719f43084a4987060e043254a47883e184a522c90302d91b7e3b986de9487145c2664a41811a283a51fc93d093128f633d88c8947705b417a890392061b7a51cc3ab01f20d3417a8a3792061c6a51ac3ab093128ce1418a328e4f1c9c1b04a3381da0bc2518c733143d28be07c81f5049e00ec0b680a50dc21d9c3634a2d8c3228ae30188349453101c07c809e944f02dc06d4a25889a287a511c41f0c1d287e2028a1e944303bc04f4a1f86360f6a50ec2b30c95286e299825b0c21286615f823e941f03bc5074a17883a183a50ac5310c1d284e12d87fc94231024507c03b01492836158867d0c95282e2c6864a9413161c2664a0782a608fa502c32b09a11ca614082ee8d330d8434c8728940701640e24a0183a604640cf49ff8c0e027c3bb86c98e961b224fec329099d27ee48186c493f30aac0c981c293ab12ac28e89d493ef27740a2817b099a133c1c3801d066127d6206860693e7144c1d5834a93e3104c30349ef89560cec28d84ea93db14740bb49a5934a19141c289a693d714ac343861093c311644f049e984460b3c13a49e7886a02d24f2c14502f5278e19583ea93c30f441f849df89560c9428d84ce93bb051419784ce93b716942b885d893b311fc1e9840093af0f441f549d5827a1332103c20700c9274e2b789d1895a132a4e7c21d04120192391c07b03a20192348c6910e460d824e6c1f9076217324d2c64b0c8e15c42c089a4939710ec24349c983b207440be49c780ca26fe0c689be938b0c9426549c38b32170a4e0c5e30c911c963928360937f0b6c13949bd8cca191a4ddc96905ed26e630c865e85bf0b7c03249b790b615ec42f49b58cd226ce241865e93630cec41649af831e09e24d6c46f079e0fb2168c2d100c9075613a81d504f126ae1568646935314dc30749a78c36269630e8372934711bc159864693430a3c13f880092a70b64032474f92a61d3a4cfc6650c1d267614987b89337180c2fe88ba93330a3c1498814932f20c430188b8932b261441389938bfe20aa0eac1d500c9264609e817a931f12ac265498d8b121332369c7810da5262e2bd84cc93130e1c1c28642930f186432149858c02260e30188b293031a943ba497f8c4a09ea4bec90505ed25ee19284ce92f3054c0ba497785ae19720e7c1cf00c925d6102815702f925ce35286f48dab1a9c36a4971840a01924b7c5830c891a8e24c86a30e8925b648282f492770cec27546cd8efa1b32374c7810dd11cce24c893b0e6525ae2c4864492d308bc4788708921f243c369486d90da002a4b3c325099617a41f549659132019241cc8390015258e40d88330cfa20c24b0c8b1117a19bc45c46a18d420bba4afc5190c1d257638586a30d8a027a4adc3d30bdd2566328895792661d024aac58709a20e1432549538f0a1d7a4a8c05f06c21adc3be8724929f1064309494d879e252e18a83ee929317a41ee84ce928f14ac3074945884625024a1c46f0c8d250623083ec927f1464308422b8456224c2fe8820927b1c3c3a4c74b0e911dfe3bf893b8f021d0a48fc3e70c291aa62e2865112661d7a115c22b10411a863c1865284571e9c49786a10bee224433c86650cf619f444788951112214411586a90c2908ae12280f90bee224448f82c50456088c41d491f8a3214cc44687e90b3207d432982f50f07247c3c146a98bee22443018419110d08ae12280f90c06221c2fb8891057e08fc0a689250bee224427785190a6622343f4859903ea13643a786a90db61c1c0b4822b05ed1d463b98750927314cc2664937889a03cc2494935865e1342499c7850f0524c612782f4925f222c30088209257187c2f746a18d422082491c7730ee12466255851d09d11bce07682f68d43090444288690bee180430188911116221c33c867b0cfa182c306888f11122144491825b0f4e1fa407c81f5123218ec2ba85890b0e201c1b9828f02560f4417b83ed0e12020c35086f3045d24664428869125617a425684af11fa0fac48c83ec925721a426684cb004e24ac496c3cf0bdd24ae08a800a9247178c30d861d124524a625584e8924f11bc324492588321852491c62f06e60cac265492187a217ba48fc7850e0d1be635386f8923b0f3c200491b8de61e043614919804a002a48bc05f007a1ad43bd86aa8e2f014c0e246bf8e2e1a7e02f869f0d7d245607e8064922714ac2bf84cc922307140e08113033d243e3c08708921b1c24485c7810efd24263c2874e920f14e430849058ee2240e3b9870a9203000c02f86930efa1ada47fc04d01561acc34bc0030d2b1a5c34a47118d4e1c4247ec45908d60dca47dc2d705ba0ada47cc7810e6523de00183610d2a1db439348f588c2190a479c0b104f123c63c086f291df1ad43bd86ec91db03fc032436f86de002a475c3a9089e1262474c32507d5) (q (ReplayFast.packedGroup 6 0x1da435383d6967f121c2004b1d963a172a59ec7490ed12cee255851909992ce638586c514512cde2988a4e95eb1c3c3a4870b0e361b141278af4966b08dc2754b33962a08dc4f74b318652132a597c4e709d607642db4b2d888a11241b04b2b8ab2164c2e24b29858a2c9e1778b258f062c4a591c4ab0a322632590c3a309492c7e1d683a5161d2c763b4874909312c6e2ff87b09633165c3894b1789561af438e85cd0b9615642c984cb09ce0c5419b8344962b107c2928614962716643294b118e361d8a57cc41f14292bb62b48b0e95cf001c5734adf8562160c32546e7800e2b7a368c8a715f22bb20c4c05f04ee1b9c3688189015e09aa587c47908f62542586c03701ee0292585c03b0a2605b2571c89905622be45714b09901220442c08af3800e2bca583c67d0cca2192582c8250c96191c2b885810c3a2c0e00480070eb12c0600480070ec92ba641e8ae895ff14945114a39807607d42898a3895fb28dc1a64ae995f22ba257dc3a912a1000e00186e703112be6323864b0c3618742c6800687af1c6c3a483d695ef147c3084af581f20f5a579c0090e492bc62f4840087af101c01d8513075628441a683d709312bbe2ac85cc8e5307ac3944a7981de11342038a7914812bb6323864b0c3618742c68ade95d70cec1ab4ae98c8e192c30d861d0b1a2b9e004883895cb00243a949f38076103c4f94ae38c8e192c30d861d0b1a2b86004886c95bf00243b34add8cfa19ec42c49018306240256ac3db09320c541d1835e94f30eac3628a78954307bc2e64a7b8a9216da517c5190956133c26689c7870e0cc24bfc6791103147c307487f825e05b243dc5e507d91c5e15487168b5b16b425885568b1f0cbc013858f038921de3bd84110ed921d6314844090e712b42f7486f84460b744bf4869844e0db2427c38b070e0fc240fc22305ba18941394805807e02023f3c22704f11f1e2f683f08f4b1ef409987d28f0b22640c78193000e21b23c0c30d07e1052e0e081bb0ae615fc004800702951df62078a2e8d470aa44e345d1881a1a8a1b9c61d14f50cf60ed85d086730e7419e430b872a0c2c19c400980120dca003c00706e5002e43b800a8ef721bc005477390fe002a3b6c7a500151d9e43d800a8ecb213c0054759903e002a3abc87500151d4e3e3800a8e9721cc005473d9102002a39bc7e700151c96402800a8e0b21a4005436d86da002a187c30f00150c46188800a86cb0d94005430d861a002a189c31300151a76382869c8d5b1c14356405f8e7a017a001c73d00051b663b686d88daf1db436b47138efa1c92349c77d0d251c0e3be87028d631df435846b58ef61ad2372c7130dc91c6e3b9871a8d731e0435c46fd8f021bf238fc74b0e3d1c763b387648dd71d9c3a946bd8ece1c72216c7850859151e3ac85468d731d5c2a3442d8e6e10b20e6c6eb0399017e35e805e8d6b1ad402f469b8d72017a001c69b00051a7634e80028ba319642a485d10b6d2a5e54b8aa0945f144c51749f7800e27da4e3c223138d29062028a408d47143c35149a5861a269248bc02b122d296e22f8a5a94f70f4453d49f98af227e24edc66713b526fe11189be92eb095c4ba4151805a05421dac39307690c76184831c88fb0e5c23e403d805600f219cc02f06710ece1c983b294e70b7456a472384ba29ca1e6c3a10e450cc6186833087370e6c1e643c987360f221e5c39b07950f1e1cd83c68b6b0e842da4487873e121a199c30d06650cd618683348b670e842d945b7874216da2dcc3a10b7112de18984b68b770e842dd433d861e0cf254ac1d71529272e1cf89ca95b70b5c33a830495b3120c2514ad78676139a13bc27700bd2b56312866295a7036421d80b68d271a4c0014ad1807e05d2380c7130e011bee3c286fa839f01ec0e74acf831e09ca367c62704e506460c8811e8d2b02bc00186950d9d2b3623b8400886710cc217865e95970e2c1c681c08aa3154432f81570bce08fa564c5ab0bb92b1611182a915892b1e1118ac58c4e064c1394ac38b4a1972558c24d15612b061c0838b0bb907fe0ff820d00c9080e10a820300c92afe2bf84d2957b189c2a4865c957702d413a4ab984160c1a55bc57f156b050c269475d8b5a197235dc5930b9509de3ae86ba84e309dc2f38270956704cc4074aab886610d413a4aa195422aaa558c24b0f352abe1d0839d09d92ab60ab823e9557177c2f0838b0a920dca554c431085e1002553c38507020d52552c2d500c92a8e09b812b0fe52a7e54f851509fe1fd2550c30d061e0d5254fc7e90a02223254ec21712e11546330865f0742179c2a8823f02b616d254dc23d02e92a661708064952f0e841cd85de93cb085c032456b8ad6159c46645b1875617320acc1590b6213a2021c04313c92a3e2558a8e952b154c0cd4a93828a1332548c18f023d1c563b68714951f169c2734a8d8b02190a545c20b06011b6e48486da951311bc543c3cf07e11cae149886486c31cac1b04a85879e0fba541c6150c2614dc3464a81814627ec17b4a7f8ab2192253ec417135929ee22c84408ee3118c21083f28d470eac30386a30ee129e63a2849892e70b3c11f46e192e61b8253bc68914eb10743094a738d0e241a100c21104020192477c8ef00bd29c6077849894df103c51a4a0f881e283a362c7730d8929b630088d294d7) (ReplayFast.packedGroup 6 0x210c23784af064a23a426583d1185d31762fd84071096210462dc67b142d3166209840f1092210450b867b18af212c2fe8818923f247c573cc2b109120f641e861d0c3630bc5028ae6923f247c2998c3c923f247c61e4c55823618540bb817b084a01dc024491f84b6247a629c4ad184a251425785e907d631460128312984b20f422c8c24989f18642f7491f8c22251440c85fd0c06212c41f8c51189e18ec61783d114c6247c4a24c51804604f441c4c4f923e134a4a2c945189b20fc3018818934b15ec32289a51897178c26543d789fa07d412780f916820f5c15f85930b3221345168c498cca1972623c5330c21311638582ec9887118433d86469883126461fcb3d0b9925164a28c3d9086180440c4c398cca184a51cc40f147130de35e87469863093c0fa8b0a928b30ac42488190bfa212c4a283d108b2299a4a2c3cf107a30dc1958ae7095a20642fe884b0c3630bc192883b185621244a28c39099a2cec29585330672211c3f18c3108860f8c23787c3159a20dc33e8bf2959b21041d5824303ea03cc14882f70e1e1d245668494986330c41f64c399856212440c85fd1096251461b8c3908de299a61cc4c90242210441e832b15ce12b440c85fd1096186c617832510761f0c61c83e30f422d74321808b0cfa19e441b82b7108e1df40a187e29873048442085fd1096183c33e86650cf220dc426884701e60a4461c87e3028620040f78c3b1376022c3d04c3b8482185261cc8410756090c28981f505ee1c2c38686df0e3a05a42e5814d0b2616642748844986f30ac42483cf186b10641f74c33827e051c1b74c318c12190a617c83d0aea161c5734c2d895613aa522ca4505ed30ae2fb8818985317b41f64c2791fa2eda612c46b15cd308e20b83ee931714bc4c54c21865e0c3260fc27b04e60a9405a4c1d81d60bc260dc293050a206260cc2f3182f173460ac71d0e19304e13f883298232f6441b4c0f8832247210dc1d3043530363b98acf844e2b3a10dc1190335081e10d820698171a14307851f0a6e0ce25f9c2590c25028605087fb0a662de25bfc25b14e90d06383870b0e1a2424362871d09ae02941a085ca8d7f0a4441940a18bfe234429888930d7e1b24419803b0812023412480a08d7f2dfc46f86bf0e1e20cc6058bf310c5302e124829117d5037e06080c501be013435886b68d7f1afc2ff88d10a661fec12488328617136426b814f06151afe5bc88c70a5614c429988df112629e43fd430b8d7e0c2a604c3eb07da301e0128332811300cc04480a4980b065c08f4c03844a0c32600c32517fa133a5ffc48312392ff62f483ee97f71344012883897f31b143a24bf78d0a0f0421384a897eb093c04680ed14212b66337841d15b1271e59d89c7099d2fce12c8a7692b325642474bf18f820abc3ff4bef94ee20325f6c66f16e92fae0fa86f281cb02a407280c083b30cec27384eb167e07641b885b697d319c43084be7904214944164be586520c325f1c0570eb12f862d286210cb52f7e07c82f697bb079416382ee97b71484259815d09d12f66142828b1035167e2cf865281eb07cc07a82f697af104c4434bd587260e5c2474017802e0c725e9c3930732170a5e8c5f70fc12f3e0f787de979b00e40524bcb8bee20ca5e4c0f50d352f1e2578312978b12bc268410d82da04340b54ba3974613a25e1c15102d5294e090816c8767294c1d94bc1915600240038772977f17cc4594bbd8bee209a5ddc0f905e12ee616281f504fe0bba570c89915c12ede2bd8642976b186c30e8b00975b2ebc5d64bb39602160442f4bb18b0616344514baf8af6161c451c8a30012001c0054bad919a227c2c08009000e1d2a5d5c82f0af620aa5cac58317292ea6408857b101d2e9e30d861d16052e960f681f510052e8e0a6812102d12c662e68b1907621ada5d0c283173f03cc1784b9d858a1ca25cdc44509252e6601580a286f30e4c1cc85ca86ef0de41bb83da972f1a9c04f4b958b1223324b6c51103ea25b43034b9386220c4c2f74b9187260e5c24b40178066005c0b64b8f8b1219225c6c6b7006e2e2e07b80a2885b111423c842c97130e641cb865096db11ec5b64b198b9a17141d48b1893830b2c2ce86528fdb270426847378fda1cda5c3c59309d12e1630187ee8e6f001c0048736970714dc5114b81858a2c4a5abc2b116ad2dfe2958b7896fb03e45bdc2f10e161b140514a4f8a6e293a5bcc5ff11a12bd60fa824f01f22bd417b4b1d81de11341d58b1c91ff030447588ff018928c61d58a3096ef180c4194b75884e28525b9c71d0de92dc62cc865096df125c2df86568ab7165c2ad85c496db0b3432a4b6b8806027a5b4c8a70c96191c2b885810c3a1b9a5b3c7490dc52d96190851b09951aa627e85990d512d8e02a891096c302345144b5f8bfe233a5aec61b0aea1922570c00715c12d6e1628a3296b32be44434b23964622ca5abc201060d291e12c8a4696ab09643084b0190aa2c02572c00715c92ace0958ab296a704ac5854aed8aba2bb25a8c13f0ec92d3e38389330cad2d364d08801169704ac4dd4b49858e0b2434d4b47907a162432485e30c36187426584cd15ce0484190877d1075287e046844d14821b0c47c8a1e968b161c2ba8b03904a2c0a5a1c0f901da1f425a0c24f03ea03e457a82f487af0eac2e5876b0ec6))) (q (q (ReplayFast.packedGroup 6 0x218a67cc4430c8d33de45d8679116d33d640a8665102d33ce42b81ef101533c642d81ef101d33be152891505fd33b63018cde99d733ac343867d11bd33ae42f867910c5335e66b88650cda217a674c6850d12217a673c5fb106533962fd882699c717f4670c5f91055337e42b867d11752b7656e88c699bb091442b4cdb8cca184266cc2d90b5619724d3c9a71069335e338868711c13356122886299a7185430884270d1933461208a50999f1d641228764999b01140bf4ccb81f2093c65a4035811e00d40524941882a2502664c4810c46197a663ccc70fca09143cd4cc7848609243d14ae5844a0c3a32cc8b10bfe22fa03bc17700ee05ea2eac0b504f1025604a808b0f591396617815b0a4e139432c8ae50baa05f2662c29f0522218a65fc24505e12726293861518ea30bc0ad8cbf02fa27242ea815b18a619662f584b1047e19642db4c7582b60ff463a4cc38956051409e8cc1861e13aa65fc5270c2a0ff4572c15b0a4e2abc63a84eb0bc617ac259823f1726076c01f80648f9b1f345724cbd83ea090c1774cbb879e10542308c089973229c2ba85870dcd32de45385810ae21b9a65ac03b081e0292659c61f0c522f024adc62312b532c60038098995f19d416b830093db14744ef815513da05ec10b8048817b111c23c8492817702ec05e8498995b111c23c848e8d371b6434d4cab89061002654c517131d329e23885810c9132962d184b115ad328e2d184b109d10f3616b8303079a0c02547c517151d299e1e78a66992f149c29d833897ef19bc3074a118a72325a07bc0f703ee284254bcbf90145129e213868507820d541ae801d008e01d403b8bf7094e10bc54b49578caa255c2494ca1885e121a64fc685142d327604180a48d27021c048869299371734588834c993324cc5894c978cda184264ac5330c29324e28c86149923096c4834c8f884a26a2646c259129d31ae07e8aa518d5322e12d8c2e991314ac3084c8785ae32161fd865e99070b1c1648950990313f42cd85ca98ff14ec63ec4250c2931ee2ce859712a131e600e802702f531de1d584fb1385067e0a08057038a06ec2a6819e98eb149c27642e38cb2076c1714c73879e23a2638c44307d531be278859909ad31b607c81f5049e0bda62fc53718bd31ae100830098d30cc42c3838518cf19242f184cc98cb0eac24b4c638e9a1d14388822905ed31862df865284531b7c36280a5045205b262ec749181e11dc24b4c59883e0ce261ec4ab06d215d459d8c3d0995315e35a86af009531362c48c4c98a70ff42754345868a135c4848718989b050c59d41e9858e07a417a4703879e0faa151c6b70e060a8a57dc45907d916ee1d88afa83a314ac265837f0bc217640e885ba9883022c5074c3d804e0cc2617c5270c2130ae32d865d08ee0afc24b8c25927a0bd2511c53b14452fee09b89ba969b0eac28985ca968f158c2e24ae98c3a11643234acd884a2962400cae9100128462e689718ed61a9c051493181f224c23a7c74f09ad251648f8aa512e20c0248fc0fd042e0c1a423c61b0c89210e12c877c908307b4585483b88462fca41cc1db0b691f8e3708b0a8efb19ec53a44c98a62132a1ebcc2b109220642fe86030c02212c41f884310720f5c2f185e9097a12b425f8c250c8618241f543d79032180442185fd10960f5c48f87e3128a1324090812b100216245fd44c9903218044218c2b109220e428c8531067220ec301883f0bfa212c5a38847123e1f8c4a28b4d100216243be8a1109920ac415a844307c211841f28837159a1f0a3becc2b109220643008843107214c441d85fd10962d1c42387a1123e1f8c4a280830cf619f43be8840969b30ac42488190c02210c41c85311076180c41f85fd1096247c3f187a104922d1c4238945010607b458586dd11e208bc13e828f18c22d3241cc8190c02210c301883f07ae25146178839065e008c2674c2f8c02210c301883f0bfa212c61588490832314a3bec77d106d2d1e6268c2b10920f5c4a288190bfa180442588430a5615ec41c8ae7865e008c2694a63882e23a21ebcae707ae315a426c4230c251aa6354863988ee303a1ebc3d70c7220ec2988c3c8c7318e4332884d0cfa20dc33d88410cf2211c48f87e3128a020c3d0864f881e093c32746398c72313241ec44d075610140798c408c732d1c42383d7128a20643008843095e2d3461784c907c20fa431c84d1022a17ba264c6430bca20f42648a62985f0f5c40c8601108614c441d8005123e1f8c4a280830c821314617858907a220041f5812b08461e8404c88410efa0acc41b4b4d9422131c2ba883d184a191a5a3c3d70a5630f2508c6450c96186c61243d78f420f5c57348458d4e283a1ebcc5718ba211c62c894518c6319441b83d70cf6210442280f9123e1f8c0fa8005128a020c40c80990c022d342378843056a2d1a327c0f903ea00ec1d58513014a1b1c362871d0e161d142e582f50c9e125a422c005013625121ebc91f0fc607d463189450106183c50b8419083e210441f883b01f217fc1d583d70a2628444218845162e1b1a632c0050cfa183c20c809a98c7247c3f18241049e1844630c67d106d317e213860e98bb00144a2809b0832317262ccc2b18b2212262ec60f103219e42fe884a98b3316441d8403000a251462e883f103202642fe86011096) (ReplayFast.packedGroup 6 0x1934416815b0be620ac28e84ab13aa012453d84e893db17c441941c7906210440e389ec93ab056c28e84ab13aa27dc3ac49ed905a056c19f85f31056147425589f70a3a330c4f687588f1b17cc41541c79062143c1d588250b320f3c2f985f1105620cc0e3878d1626194415f8477140e1d640a2832f187615645a289c308b2187422089e10ebe025c48480b309b2088c52a4c3b865e13443f684ad08b211ac003478d8f1a1e2c3a4871d0932270c22185590c92178c5d3832b09a204f41bac1450eb1071e2cc8791103a208c15382b305620f5c3e087ff06ea1e343c587490dd61c7424b88eb09b2270c2e581c70aba07c458743758b3220943c8881d10462c4c32889c116da0afc23b8479140e1d640a2832f01660dcc5a284d10bd612b411f8007029a055c1ba84d900ca2424033875f12a215744e14c2d843e2e162fa883096c71474616453f84aa092441842e78ff209343f0421f843e0b9c29f8241198e2d8c2fe87fa96c719f44a78b84943315d432249c78c021fca4bac67d129d20f630188568a7f0b9c122853f107a286c120864d091230ec19f8d2b19d920f661d82e7067e122432682411a56261229fc5fd05cd01264ba8157040a012400d817685e7051419784d280930184024897482f701dc024817a85cf087c61d833f04821f8417384ef09f6141c492882d1056056c25589f71986271a173c2e7048230ec10f87e1067e12243268d2b13290b6e111815705b608fa175c5ff104d0b9e120821f0fc214cc4928827143630ec1d5840f0c0a17ec4b1883305ca03e417382eb0c7618bc5a2858907a61ffc0f7883d0b9a33543b587690e221d2424b8477088202c41eb828105e50bae07c82e518760eac207833f048214fc67789c305d61d7c24c8933088611345c08cd507ae187c15686488a7f14cc29f42e7843e1f8450d8605048214cc49288270bf6258c1728c3b067e15641738cef0a7f056c25589d513ee3302173c559043e1f8450d8605048214cc49288270bf6258c07c82e5106620943c8881d104630ec1d5840f0b320bac24b8499088611342248cd50a7e1ffc0f7855d0b961d7c3b589330e222c4c5c08d0305ce0f5c5878223143114fe0a182b518cd0bae2cc87410e8e24cc38e8b1305d6172a10fc241043e0924127881b149620cc2fd8925104d0c0e04b8758843f0c0c635821f049230ec207860916c614fa628c3eb18a20fb229fc16307560cfc24485bd0c9a14fc41683390b3232642f484bf08022cfc23b842f12b20fac225882699330eac64c83cf19c93266244864d0bde100459f822508ee10bc1b689590896209c19783ea98d7087c61d833f091219342f283030c122d8c19c840108722cfa5b1c2411926338a181c2410c260c0c10f4b578ebe242426c4303849217ec69a421f8492093c40d8c3b0a2600ec0b183ab081e18142de824112c620cc3098c99105a24fc4158b570bce186c5d3861f18d62d8c11f815f1936163431b8301060601ec10f4c9b881e34dc3e087331a692d8e41282d5154a326c2ac85630ffe0ac41008b6298d720940ef81ed1a2e1ffc16a8aa5056216345b14b5784920904127860512c630ec40d8833193220b449f882b0c262094289803b0756103c6988c9b03da1ffc1588b570c8e1914635838b0af21f04581873308b2209a64dc3ab1a72326a698c5590ac634c269cc31b1a6b10644134c9982c60cfc2de84d50a7e253c41385990a260eac2078d350c3a2e9c5a28d370f8203bc2268b1d0932345c3a082bf193134de15984710c9534d62cc8513081e34d43af893316260afc68b8b1d0f820acc323864508ba2d1268bc1df03da345c1804d358a260eac2e18b4d0ab207b4698c6451a2f0ac43ff4c3b9a2e34c420f8d171a6234d43f0824f0c0a090461d882718fa184c2988ce112c530ee68b8d3107aa30ec29889949a6b09241208601166e1fca699c67d148d34c63f482491041345e1208cd11a2e20842fe8893149614cc697c60111152a2e1588a8a9a5b085c01f817e9a5724941e784190a66149c19c8d29981e2cfc1b3842f14ce301c1f54a2586020c0c10289148e6703bc2268733011a28924e3c4ab138d33563e282450f8131d663a87230a7209044928cdd18ea324433c87230bf6335263acc910cf234743dc459598ea18521d6c3ad01f612622a3c4190f59061e2ca81870a8d33ee1208cfb188e0904693c61308322652692c01d02e9306607c83ab1831348e05088ba9a430fec3094d1f85ba26ca3a7c74f0b8533ee120866519f61ee42fc87b10a6624942fd87ac9a3b17f43cf4d1593ba0cbc68a84ad08da116c0034cfb8ce2199467d853319c6335666a88329a370afc503477f8756103c077845109321dfc316422182ee01dc1104d1790a209144104cfb9a2e19c440d82410ce219342fe8cfa9a33153c2f74d17848218543388665048a20cc20c85fb19b9281e1128a069a2b277404b85e907e1344e26985e30bd6045c0a28b929a2320a4122885885e70b1407c82f29a1f014c06c4cdd99ba209a686c23f02fa01145524cef905a091442e42e382b613a4171823e93cb088c167823f02ae27946774d0b8bfa1ee2684cd050f3d341e33c8c909a0b18043d84a1980ce03ec03282f302ae2862681c2c70b42194a680c589033533fe2ac85c899fb180c3d643fd87fa185267dc86519b6)) (q (ReplayFast.packedGroup 6 0x234409e8533188e325426684cf19a61a341c38528844304f4299822087ef22ac4f242d1854a247c1688a24843f04f449c415584b605520acc367016210c402e41558966055429384eb044e24940ac861f0c2a0fdc2f741598a4e22ec0ac841d0c2905662de83fd10c62a4440a81ef0a4e231c6a987b901f20564473868d188e20cc10f88d1051e024c5fd415982aa2abc259815900c9354e0aa852700ee04f45bc43fd84ba12cc0aa852707fa13aa6a8c52515ad353e2fd85f9116534d64658133105934ae46685ff116d2bae20f8aea935f34c41548005135e063c69a8d2b13293536128824b8496206a6a5c8330bee238a548c155152135262db88309a8f17e44674d31855200144d7818f1a6a34ac6988d0c9a8b17dc4154d438c3e250a6a0c5fd10690cf62928acd067a13a2695c13f1a56070a69fc82f03ea1f82502c13f0b16281269ec3ab112934ee3cf882f10422c2c3f04d398b7a33b428387f29a5715dc6954d35800a26bc02c80530012189c3514d31800a26bc154861f08de19242c685790011052e0e08585029534ae2c580089a2f20bc589882c9a27344c68b88cb09fa233268bc4f70a122352689c7f30fee13c43fa4d0d99c6304c4194ced99da1424289888a99db2334286888e99cb17f44314cd9863e11b41f54cd5864e025c1f74ccd804e0c32661c08b01da26ea660c6650c3232fe322838b0c8d017606b80db00e601724d7c2a9016218a443489ae9967109447449818a2227c44c08b0a995311a45168646994b020c5334c9b865e1f1a64cc0b101b132060c2869698f7015c0e24ac38c422b0a3f3c6270fcd31e63148c6b816209d2367c54d0d9d31a62b8864498bf2ccc4594c5581f232fa4fac25113e920ee344883a98a315f42b78bc0988b1b7c6224a91844e12cc09d8a9090ff143443f4c2d9066183c2958c138c022342608c07502f130362c285731781301605880da97fb064c2b985a30aad21d6058887497e317a42654beb97fa132a5dcc8fd1763116432140f7806e03da0e8c57d03a12ea60028ba88b1f0cb42c74a39849e28e25d7c24317711656293859492830f3c4a04af3896a2bca1a0c4fb068103de1d880f6845309241144ba9822e315258ec4091639163e010858e963f0e5c58f433598d20cd25cac39918f516ee1c985ba961f0e5c5874b738bd231424f2c25713c91cce2048732928b095c4a2419f800a067a4fbc2a9181925b6128896c8087010c4fb459584b6165229bc51d1985079e0f38c80894f14dc25340f5849e03d25b2c67519b1272612d89c8948712ac5214b578d0a317a584cc1b18212bce1138c0495db12ac5b24adf850a304a29fca8916110b9e29f82e695a314846524ab98af632a2544c579176129562ba8bae93db2e545d445ad8c4216b24a5c68115bd20264048af28dcf229c37348498c4e32ca2d9c8af000e16ca08cc11902c11e2e27e81f502d11e2633c896e8ea3020c4a546ed8af21912375cb730b991a2e22a845f001116ce45780090e7914a62118330842f1c2c17a41b3849e2faa0d6c3cf117102760288027003606cc0d681b504ea02041c880cb016901261458049059e2122024c27d053a0bfc1058812803b16f43268241043e14fc173809d048a093443088a70c02233c00e8849059e088c0248a07047e279416d88d700ca05343b381451a5a085c27788910a5216cc2dbc5fd11c516ce153861f04ea279c3244529875616642d941fb80861d9a00ec1fb043e0274126853f05ce1804467824510c212242de864d0482012446b801d0b322dc40a6815702a61e2c3758529042e224427d84d8842f229c29a8065042e33320fdc09d043e093429f82e70c02233c1228861091216f43268241009200740a981fb0a5305143b341fb843e14fc173824109120274126824510c21804467864d0b7a012400e8157114e019410f853f05ce0904244809d049a09144308601119e19342de8049003a054c0a688d70b3211ec452879710f2019c10b852902fe13bc29a88910756136448487510ebe1e244e185cb13821ad43768aed03f516ce2ac8b57138514a601f8766803b235c13088a70b7a193400e8225140e04f425782bf154a047c589821703021e3c0ba870100e2098c13e828b050e238c40982058b12071200ec8a70ece05140db8aa5047e01942f58529003906de10b8ad0803b051410282d503ba05d400e84d10a9a06742c481b70d160c02294c1450b7216cc102854902ea00742684049914e056c25585290a3a295402484e90ece330c2db8c790a92134a49dc0970ecd1fb61678223047d14a654e8528813b087c29f82e7013a1fb2294c15b0a5227b449d47ed904220c42f9882b0fda27562fa88268fdb20c44ea87ec94ab281c09e80771549010e29a804293db17ac0ad85291a1927564f68b4513a311641e88a628fdb20c43c68535064a344c4e2453d864a14d44e841c793da20c204ec21f1062094c40d8411104a14fc17384890b7a1934120833f185a209c0e380e301de02743e089d509aa279452a855915120acc23787ed0c9220ac29e861b174e158c02487ff041601644884a898b7a20cc34585670ffe2fc455c47ed856611bc3248ba706562a243f6809714f704f43ac4a559062143c1d589c30ebe1d8c499871b16260d3415f83150be2281c4198759012e2a224eac33f0b7a) (ReplayFast.packedGroup 6 0x191a66cc3cf082e33626d2c46b08b216ca345c45f082a1a2c003830f1239368e20a8d9b0e05368600380090ef5367e00481489b3b001c0a44d9b865e0cac6ccc0090619365e2358587130d3656255851b138a274452a4d938cd6268a6c8c32b0b16134a6c7c46b08b216943734c9f88da327a639c647197e116437346cb8cd2186424183cf082a11844a08ba90c8e1b2c251441b883611846394d8d8cd219cc46f4d8b803202626c3c6251b0d362600487049b0f088c2f74d85844a1d9a5d9c85f0ae22eca6c1c5150a22223a6c0c667176d226631582910ac222626bfc581076e176211dc23b0bdd32ae20e8caa9afb2a6432e85ab00c90f361e689769af7234c2ff88bc9af323f44a14d77916211a43e74d758c8e15e46b9c45d15c135c616e8c849adf10bc32d4d6d88ba15e439b4d6b91a619bc45f4a3d9ad628f44734d6b8cca19bc4634d69917a199445d4d6783de2f7a6b2c5a709d1358e45d880b0f9e18646b0c2b512d5357e2358b009abb118429b411787c6134c26581170bd612b40038b929ab704cc6184d598c320ad44a14ab395462acc3ef4d57888612526aac5e907be13426a9c3f31a8713143214c4f9806313a23ec499085611f2698c00906212fc61928bf11965346e15a846f0c922ea41f5858d06652a0601d840f1501298e231814b879e298a08dc11b02951a2e08d868a935f046c4d74d15823634c261dc11b187532c608d8cb099e3046c68a49458236251248ac11b1229269608d89a4840f046c10340078236001a0ffc11b03fd002608d8008954b046c5524a9982362a624a9c11b12a5080e08d8202939f046c4e741d582360752351c11b0d45019608d806491db046c4764cd38c3218945ecc3d704fe2f644314cc591b20a4c42e429d9332218c14e8802993f025c19683f2991b33143ed82930f891cae39588e69833046c5558c1898c7191c65f864502b2115c3e685790f7d317e14483d698a7025c1b64c2d82362b1c60cc0071725304623783f903261efa145c293051621843f683d6914f229c409417b8a3a05ea603c3d30c3a11025fec40f013d2fee1568d4297530fac01283ec953b046c54e4b9f88b211ac373453787d60fb44c48c0689cb056c12d85950a4e0b6c2728c5282f712ac29b804302f52cd62558b5d165d2b46203840911112abe03c807f02f92a9e09f830e9523096c64a4a5b8a4e0e82518cad10a420cec48e8aa7085e1b9a512c4b10c4e2ff24f2c3f706762cd244dc46111360faa48fc259124922be33e8c8c83b30f3c20c81d89157186c30e86e690eb0f4c43a48a78da2119422b86e70c361bb2100c11b0401227e2958c9e9137250465d8025070e262452d809901a2192a44cc27d04fe0a3c1eb88130c3e2e3a442cc2d11bd21560128c02904b22d462f88868fcf235c44889ef119d1eae212832507e507661fb81d88d37202c5c788b28ac322e43ec846f11c514a620c89ac886322ec3ed846d08b62f021fcc46f08b211ac3e643f5858a0fd21fbc4b30bd20cec20b891d167e10bc5b943f584fe0bc21d0c25b0c29073e0e782f4873f19f41538644873b19ec309436b855619221b1c0f914d1003e007891686c3107464a42df853206ca0a8c69b02a10b4630f8648844303e40fa82490a2600ec6318c64843f090c14786a084170a3c2b48062839f30542e541a98ac20d8208dc1a9073a0e7c4128603023506a645385f71049065e095822e831f0a445cf4173828231ea067c675019d05563438b548237303c44c40cf85ae1982065c25305dd018e0f5812b0351017611385bd07ee187c156805d00c60d8c1b5885504ba19f43228647188e16440c7820b04f2032c183406380c6206c4d785bd04b6054c16d82210137180442d406384ba19f4168405d87ee0554067864d0c3e0ab40ac82270b7a018c324844308de11c408f809b00ba12d40cb8557023609ca04dc8251136226404d889e823f12bc10f409b84b629443d5888501f2101c0498a3080c7187c15681590136018c237863b1132286c2ff889e80c7187c15682e50c8e16f41b1836b02e20e74031839f044e00140a98173031e047c2f4825b08022944304817a82e7054c12d82210b2105c609e813b0b21056633d84690c8d046e0ed85b88137089c30f82ad013601740cb8273057e12d42f789af0ab215d408d82e504b629441fc81590c2a13bc4078cf1105622fc44587b1051e306208dc09b00ba089c30f84b51259026e4d782ad0c3e089c65f84710cf619242ac8587071e0e1c0b985ef0236045c08e827301360fac30686091751026e15f82e5013605644078cf11056232c45f888b051e13ec0b8409b800a14ec04d80dd0216073c608417384b6294417283cf02b2203c678882b119622fc445828f09f6346c0b8cc190f61056630082ea80bb26bc156861f044e001400480b108ba09e402e811d1242026a067c3f7055a187c11385bd000a0e844d78431019e234c257813d0a6617bc26685870aea0024490809b02b1033e30f83a1055a089c3328cc10c8a191c234845d001212d40cb86cf0a921f9c2f782df0cb6032c06783f50c1e184c29d817102e614a21d0c3a1073e22bc332865a8a530f1c040443182a6089c12d823f05ba297a1fbc83307ee12bc60943fd8846183a1fbc3fd07ee218a1fec833044e0b9412d8153047e0b742de80050c02)))) (q (q (q (ReplayFast.packedGroup 6 0x398c047861f1cd6180c11188ef137e259402981a70fde096c1068e650c9215e457080b1185a09e403a81b51535069e3018e6311621eb466e81f512621c1c49981a7081e087e58988248417187c0d08121026627e46b9869a834f07d445889310e161b1407c822d013d065627e8e48811f180c45887ad01f23374731862b101633cc1478d670e1e1d2410f82bf058a0b2416383d70446187c13a82730162023c3f7805d04b60b6c0cd86cf14a20b44443844314dd023e0c08cdd051e22c46b387090dd202e407c88970f2a04ac5a580630416069c047855918ae0b44033847112ca0654570421f8c061eb466e880b051e22c46b38707126633cc731821f07ae2ca432985931cf322c466e828f1ace22d438586df0b2a1fbc0958e779862209210fc6030f5a3374405828f1162359c38389331cc6087c3f784e584b626545898c9509ca22d210fccdd10160a3c4588d670e161b7c679812b1862087c2cc88258c022092198cbb706622ae264cc579032606f2616c45d19312ce659c8d6683531a7c6168b190ab606a2616c5070a12245a477c61f1cd626bc1118c2d1b5107f647781fc9c9711241d4849896df0bd4725847b16dd39d623d8b949ce7096c5284e7188e211746f54e6f9266194c2c985949cdb12b426646b992a22e5435c4e6b88e239a62c686489ccf14ec1d04c61935e31843b64e078162381c06d80530215017e02f86529ccb11c422e8ae10f0a15e40e04e639c52265a5e3c53109a613341948bc6866b14cc2c4814306690a2e256828a9cc312b42ba8a9295f70f4457d4e5f924a397c4a74e5d9cba0f3c5288c0f192a121c1b384591811397e29c868c9cbb325c30a4aa18a0e158c1d58aa09cb729444104e598a6616240a18c61066b0cd426941c9895a15d426640eb88f603aa02fc2f50932072402f4e558ffe39543e04e5787320e5c32b4e07855a381a72ac0f3052a0bc2650ca6707de0c9419c8ca1181d34562f48a15064a14c44e2863b07e5327e68a82a90bda17941e8831104e6327c0c9800698230aac30f85ed07a2175460881930c9216343e64e3b87e6020c4dd4e0b870e16426ffc7c11c16187c3e080f31bfe0bd41558e3a9ca714c44e24e51844e24aa727cd0309262c7c24c4e4d88b2366a6a5c5fd1a952c965928ba09c972e543294405880a28d259ec1f5080a2d3459e8a349c9316640fa847b05ea073c38383ab076224241854b4f83ea16645a782f49c8f19e44a34e458c8e32fc322845d0ae22b82721ce3d0ffe20bc33c87891c6f38dc5824e41905a208428c8513162d38f615a87fe994f19e465386470c8a11742b88b0298c3187c1568b8f08ba11c402b814713f2001a377c6791c7901be02b89f880bf01bc02f8c610dde07f271fc06b093136d622c8db4984b07d46128c649c7b14ac4d24e3b9bfe1e2469f4e399c2a2d742f2861d1b360fc2010c021066538de2388ba69c6b2a7c46b85031121381e0588e069aa716246ea4b5f96be22e235ec6bd0ee92efe2fa8bbe9323233c29a835b13222f9243dc46f10f6354a36dc6db09b938ce25685569c630aac3ff4e2f83ea2ca2716c82d0c0622d2715c083045d357e22c8d5e9c0b090c147812b12d23812714c5f517791f0e14187c29c4f0c9429683549c4b0a3c0cb4e2387f21f3a710c3a309312e6e23c8b9a83ab21240ea4e01851e38026e6c5391b99387e141827f0f8138763a487769c3717c45e5478186221e0270cc3d50bea265a6eac61f1ba91e0e3c183f49c2f088c139823f0233074c08c4e158c92191c2bd868e9c2711c42d94a4d852a07ac5264063851e018a708c5811605383e2c48bc49c1703cc5d082f10f871f0c40c4dff9bfe382c3ff8e0d852a1f02705ce051c130a443df4e0788ba035a702c28f03d60bba701c2511c0307ac17b4dff85de0bc40f580f30f7d37f615a8d789bf70aac5c74df983ca0bd2198c385066137de6fb8646920b24143034df78c92160c3474999933220cc14b87fe9beb1f8414987fa9343268440c82810ffd03ae07584929be7306c5ec883286632ae42bd8331004e290a6f8c61f0c89373633c8610969707ac5a54b63896637321acc01b004e0d62021c5eb02b6010c5b14def88d637aa6f6c2b112d537ae00380090ed937a62c3800882a300b40a849f58a2a27d23aec6210eb9087610e85e09bcf0ffc3314de58c4612143314de3865e051c2684de18c32321a6efc3a306990a7e14f87d89bbb051409e8766931b050c4c64ddb8b1615dc3734dd98cda19bc4614dd7800e00243a54dd5855619126b6c7bd1ada1f7a6d0c80d0af23682624c6191891374e6be85d91ba301fc2ed4dcf8c46366a6e6c15d09d526460a989909b9721cc6cd4dc9927a0bda6e3c1f51699010e28e80429b8b366c4c7499d933a1e8a68dc3cf1a35012613e8049079a238a0fdc15b140e07ec0bd4dc38c3219a432d4bd788162f5a345c4550d1536f62bc86e68f8736f4148827f0f850f3633586190799370642b8293117536fe42b827f107d36f641b82890f890a7e22e84710dcd0a2e2ba84d08093095c14f804905161f640ab89149b7718844394db984d606040dd4db38a3a12ac4ee8db29b6f199c3234db588d636826d9c5ef16c7056c5728b629b630f541fc84309b5f300c6d6c5ef095e0c326d5c2b5013130b60588c2c9b530ab413a4da788ba) (ReplayFast.packedGroup 6 0x172060c29505ee243c06040eb8c8e187c40040898d4e1b54044804d017d01761a1808f00b9017e075805e80bb0ed4397872d0e26167c35a403189ca01fc41480310fc2398c02e827d00d60b141eb825b055a0aac6e687c10ffe20bc04681ef003a28a44fd8bde80d709f43f080f904161f04035882f003a0cd449e82f080d7113404680f9080e16f463a82f10e121c2c38786d311f21b143a480c500d60f6a105c27d0fc20ab471e83d71a0e20bc00e81ef1ace2ca43838e6f10590176731807f00621f8441484e51a0e20bc10582bf058a0f5c12d82230c3e09cc16d8a0704ea272c72d83ab00ba1f0405a89e70e660dc41688d011055017602e8992841701fc41484e500621f847318d07105e0074203820b0f82023422683350e9a1d0c38888f91caa0f6c18a89950a66162455a4335889a13b2105c07f1052139401887e11cc6341c417801d01f220743c883350892111410587410e9a24cc38882f503f2023a105c07f00621f84731848b00fe20a427280310fc2398c6838335088620bc07c840718ca2654021c82908ee20bc00e87e10a6601741eb81690ffe26840f78b29105a096c0218c8a82d3050c105405d8a6618ac02e80f502d10cd605c882f003a03e420388230f2218ac27687410e9a24cc38882f503be07bc0fc87ff066a0cfc07b82610546195e23d8956866b265419a8589028631ea276c0f9080e28d4245c25b1cb50a8e07c8bbb05ea07a40f782a282d3187c5a2864908e22c0c730875880d70054035416785ea07e45b740f588ba21d2018c4e500fe20a407c8163049e1a6c018827d01ea34fc41782f715ea1c1c38589330d8a03dc1568b610f8103de410882f07ae0b14589841f0ca6345c32a8be70b260cec56b847715e103d613e80f9080e208c3c8867901ee1f0422680df17ea05a206fc08d049e1b0c36286d311f21c2c06283db05ee0bc45ee80f5002a0df40f580de81ef19e412782ad1c7a0f5c0f582c50e521c1c38589330dbe194c2c98b83104200ec0b6887f02ce13bc281882b029a24a441640318d36139403f882901ee1f042458995105203e40b1824f089a1b3c69f808d0a6220bc4148407083e2ccc41684fd0d4a027c01886c30d8a23e43a28ad4832b093c03f882901f2101c0ca89948917093c33c86ef1056287c0b4cb83104103de34d84e5049e058c03f8829080e208c40e87910d5a34fc4178785088611242228169057e0b1416482c707ae187c16882230ab236a413980b103022d14415850901ee2c6435c876082d3110c41781631a7e093c07c88230f2224c45a087070e16208449986df04f220b45f3833b166a20ac2848169029a13b42c981cf0916195a3c2c07f0d361ab4272824f02c620a407c84070d9e26540ca82bf058a0f5c111861f1b5209cc0588730832b20bc41488230f22255c0ca8b3310591cc62988b450c922f1c238811316061d642aa8b308d9f20bc69f88211a762d9c20246ad8cf238dc653469b80fe2e122cac08d013d139603f879e878f187c1eb42e395f21e9a116c5f50f6d01fe03f883c808712ac02182e2843f161c324406b880e0f6c24c80a500d60ddc1a183b5007a1ab4398420b8a66162463341c98a6607220d3c61f1355023e3298e750ca901fe03f899a806700cc052407f9cc618ac30187ad1162337407c808f19ee22dc0d383d7058a0fd4383870f12661d243298593130a14ac2bd8af90c1e17642ed8403074601fc24c83c908860dfc6258bb6834f22c407c81090f9e022c148820b0556069a105c1090f9e0a44045861f01f21e240d3c80b169632443f741098c3e0ab4722408f8c0622c43d680f919ba398c047810907ae0b141fa870712662e0432988b50b26069c15b820b132a31343f741a791621eb407c8cdd07ea1c1c4998b81056a39e4405410984fa03e466e82ab055a202c67987cf1ace330c045870b026e04ac36288b30fde096c5b58c94811f180c45887ad01f23374731808f0f9e022c148810907ae0b145d08b25132a1c1c384870f116a146437d893311e21d2425582650ca6195411780a70b2611dc0908d511676221c5178c3d0b0e103c51a80070886301a084c7cf021216f445887ad01f2337430f81a7057e088c13a80a7043e068456789bf045a1fbc12d8a5110da259405a81ff007e01440408367078d08b6148808b036607d43848cc30da604cc06084430d35087e30f822304ea029c1398291011603e466e880b19e6359c5a58cc30e121fbc09b86d304b622cc06082db140e110c5ae819a834f1f3c148808b01f233740c7870911e208bc11681a7112e1e5410f88b504f306545a7422d99ba1f3c148808b01f2202c5a581a78fde1f3c0c7870712661392047c08f034e0afc16288ef07ad069e047860311621eb407c8cdd1cc6069c1eb83f50e0e24cc5c08653116a164c10585950fdd082e45880f919ba0fd43838933170222d4105821f824204cc591420b916203e466e83f50e0e24cc5c0870b0dbe39da0d3c20b0c061eb466e88b1034e2eec38787490e1a1c74731808f0c3e39ac10f81df0c0209e210fc8b1045a39cc443420b8c061eb466e88b1034e2eec38586df0e0e24cc731808f0c3e39ac3f789bf12ca014c1058c31043d09e630f81a111661a6c2c4814308ba1e140de422d8c3e03e419f840f075628d472c8443116619242838aee834f)) (q (ReplayFast.packedGroup 6 0x5e000808f0cf6005c5ba819a825b232c71788cc811320bc7178be70c1d005e30181650002023c33d80170336208444f8139105e34fc416808904fa059c4d08189174e25aa044c67b1652022409683d683d3161c40441d18fae38bc3ea41a9800e36220cdc3d51329065630d861d0f9906262328a0a82d32fd44fd8b5a82cf09f40948e0d01d50596301879e827310744af412784fe0f1c33d827d05220a3c63140eb8ffe098430f8dd501d632fc2bc8126825b1f04094c469034d049e22b8b02821b0da40e840f7884e302c25340e981d22f2206fc10d1785030659d8b2b09d102fe4d78be301b902be28c84ab17462cea052c84918d62f02048c5fd0fc100de27e81f50f1605b40a7803700760eca015c02f005600b436d816a811f17ec5bb408997ea27ec0d9404383ea2c9a00bc01704a6010c043c245106101ae00c817480bf281c3b34043848200043be80170002010c120836100bb17ec5bc4043849e0e32019cb6908ca115c3738cb7108d00c60f78b46802f08b412080010bf61df43dc401184360dc43138aba801f0e1c014400180020b941ea807f105100061ea8e6305ca0f5403f81a50f3e101c07c881d0f2217ec41980310242005c01987e100d6341c417800100221c1c385870f12661b143a48b9b1c9602fc2218043001e029404780390915010e2ac85630c9220ac2f18938801f0b941ea807f0f3e024404380f9080e06942fd80311066005c01987e100d6341c417800100221c3c3a480bf08861c3438e81ef00ba1f04411881d0f22003c1d885c9092e165c0218b2d105604a434e400f85ca0f5403f879f01f2101c0d285fb006220cc00b80330fc2341c417800100221c1c38787491c962e6c499881d0f22023a000c2e507aa01fc2fd88330f3e00cc3f08031002e341c41781a5080e03e4411881d0f22000402f800f088a112404487070e1624cc36280f7179a023a044c0f9103a1e4417a81f9011e2e5c3c7400f880e03e4007405f80020b941ea807f0ffe00c43cf81a50bf620cc00b80330fc201ac683882f00ba208c3c8826100be110c0b4899480bf101c07c865702ce0624151400185ca0f5403f87ff00621e7c0d285fb1066005c01987e11a0e20bc02e8823103a1e44041808907ae0f64043840701f2062402f87070e1e1bec49987490001017e20380f912ae11e423d8189010e07a435b86cd0d2602bc087826b0dfe1bf43a4878700bd022617283d500fe00c43cf81a50bf620cc00b80330fc201ac683882f00ba1f0430f8e6b0112110c16885791c0e2c0a044c5fb05ca0f5403f883300621e7c0d2801700661f840358d07105e01743e0861f1cd603e409080890e1e1d2405fc405091502263e081a50f3e03e441982e505ea077c64c8b0308ba381a02ec40701f2208c40e8791011a1134007c657001d00ce17283d500fe00c42fd8833002e06943cf840701f2208c40e879100ba1f040198e3d04fa0ab4096812f024600441eb882b0e0e1c2c38786fb12661b143a4865316da2e6c0448cb5104203dc33c8af88113101c04386930d2a099c0e58b8c8067193417283d500fe17ec419879f034a00c400b805d0f82058c20380f9104620743c886ad105e34fc5a08279126220844168be70e161c340ca86c50e3a110c19d8033166a20ac09385090ab62cb434e8087061101760b1840705ca02e4046844d1bfe07cc02e4017834a1e7c1628819002e1f8412d8dcd105e022413e82ad05561f043ff808d167102263f0825b1b9a20bc162881904460afc11f815b105a166450382db0c3e0b24163879f01f2208c40e879104e601940338e5b16921a7c1d584fb0dae02240d081ef0336172c2a18769165a1d2420240898fc2096c6e6882f0756281c3ac800d0ffe04e447787330f81005e1628819080e03e44118791002e09f415687c1011a113406f809e802f0b1440c82230c3e0afc20380f904ea09cc053801703d604bc41586ef105e02243e080b1168a1cc416884430b3d022607c808d089a030200bc2bf058a206430f822304ea029c0b182c9058e101c07c8823103a1e443ff88ef159e1e243e0882f1a7e0234226864f01121d043a687430e8e10b435386d50dca23e438e8033161a029405f83db169205940d4837d0e2a005a044c08d0c9e113416482c7080e03e4411881d0f222e6c7258499076216ec5a486b70e2a1ac43ac8089001a1cd43b583db063a14242ad41a58f3e13b4129883082cf101c07c820a802303e45dd81a505e9003e20380f9031201740f486b50d560bd44ab8479001e1d043a6874312661a9c47c8653014a00441ed400f81f2101c0c4805d03d2101472581670f1e1a9c00780a48b3f208420283ab167a1d1c2cc8e4089db13b43cf40318c9a0b941ea807f0062339a2cec41f150500ce048803289db0074127882f18ea1f82272c52b10550ed62bf85e0871b17ec3fd43779c4217721a1cacb071a2b040eb8910843f11c410f433581da1a9c2ca421787561cca105c20b00bb1c3c3a480f9080e195c02e41f381f22c340f986c5042d0c5e0fa830992ba0bd2105c70b0e1e1b143a48e3f014906260fc83b1147e0bd201ecb970e990046184801103ea2e5418b803c8003194c4ab847b08f20e5c2ce8e4b0b2e023c000818880bb101c24c8b9b0e0e1c24385893311f21b142038b991cae02941ed83770612) (ReplayFast.packedGroup 6 0x1df633d8d5c8e5300ec5a182f7148a1c2c09987a50d8a22fc0458cca889310641e7861f03421df42378bfb055a1bf432487030cf203ae72884b51c15028e30f87e11056208c3c88729044600ec28687ff1c6224ac56784490f122b1c25b87c1105e34fc26a81b30e161b1436f80a301d621d2424c2e50e861d44093807e8e87187c172875100fe000433d812918b622cc3f787cf09de04cc01d80ed0e8604bc695880b05561e22404c61f0f7e1f44608867b084635723c5c4a70f911ca639480f90ed11df63008aa30fe61f4c0f584a68ed31f84415850d007604ba394c7e1105620a4286803b0cf604bc09480ed0f8118a61208245034a1df4414449d8afa134a0b5c16b1a910c263138872850b180c418412f825e1cb20b5c16b050a0c2432682e504b6397c00088ba861305ac1428d0d005e1fec18483d7058a224c01d824f118e103c07c8adf16f50c2632682e50446127428c84ab000222ec20c83cf0c1e17bc34686270c520c246e2449d8c9a000445d841910010a160b58d0d0d3622ec2118a9102d61fec0b5869b1176108c4498d0d005e151c46f828507ae088c394849d06711ca61e789d90f16117c5e0884910e50a160fa824f058a2b7c71782ef11b20306385870d0dbe1c74060416b8ed205ac39482848f9b15f4265428582d61da4686802f0f9a20241eb82850bfa21d6410840f10510a162fe80e9050a0b143f08821105200ec5be4847879e303c59f842f104b10e43818ba91b5d202632682e504460f3c40085190956257c2f7868d0c4e18a46cd898f07de133c2be857f0046367a400c3cf04460ce46078b3f085e18a43818ba91b591f3620c87688f8718a42f747a18c52366a0b5c5fd02d51276255895f079e17bc31384db093a1a2a3c5c4db0f0f0f3c4ec88731b451aa627d84fd0fd105ae3b484231a1a2a440b540c183ea12ac28c803b0a260304618416b8d520f5c14282c50ed2108c686802f0a8e208407487e1105e34fc01d8e2f0a260bbc416870b0e1a146425586df0e3a34ec060c16b0242053406046a98ed2108c68686a904fa0a644cc86ff0f8226fc23188ed135e0c0c05f46a9805e108c2a380e904461f844178d3f0dfe1aa4255892c8d5320b435482bf00851bfe313862909b6117c58146a988460ce441686a90ffe1bfc3e081b30e0e24cc31c8b708d53159c354478580fe1d823b4c5fd0ec3000441347518d36209a3a1c69b03ea06cc443890316151ca632682e50e511cce3998c128e6b025c06e47338bfa1c6a398c5850bc11bfe64f86fe8e5f0914076808b12d20bc238dcce110650d26207803b0d8a1c6c665875106911cb60f58a448e53096c72f46ff935e1bfa38ac1f513e628dc4984713892e30dc1a546ff88c61bf61f58ba9061902be21180ae8db710641e78d288db32ea404c402f805e1eda1b5c61f06d51b5e30f8dfa8d9f19fc5db46cd88c219fc29b88f507a232da35cc67b16e91a761f584bf0bdd136e2f286270c5211166cd83ea873b088c40c4231879e14da057c685110100be00087ad005e1e6c26d80af0f72193412d839d0ab502be26d802f0f3617e454887b0805f1e7c26d8d1d0f72090c00087ad0d9a1ebc6828e470f6a07d436b802f08d611642378deb0f3215d425680f305ee1c2c38686df0e3a394c3d38dc70a26164c2cc80af0f6500be68286d700021eb472387b503ea1b343d782430d9e1ecc649895f0d3a03cc3cc802f0e1208c447885130f4e277c6598445024238aa017c6d7175e32f43d082bf0446187c017469d92be324c36b8e470f6a07d412182f70462144c3d389df064a048471d42318e1a1c7438586df0956146434e8593015e13a431785870aea08c435c46d784fe0a3c14887a10f3a31843cc46cf848600043d681f509fa166471787a10446187c34e876b0e2232f417b82bf01e61e64017c2ad16ba087c017469d969a1a742e246cd848600043d681270cf611843078d050a8e14643da87b31c5e1e84111861f0c8612f42c385750d7324846f546ab8a4a279234ec7a70ab20eca2a3c685128d136e0008546805f31e46f5402d805e00b426d469b80023862075c67b01d51a4e41887f909da204a32bc0ed03662f3c17b40e9849e09143f040df8aaa047425b40a3849e028c06f86d901d11416003800917250a8e15187fe84f3147413c42a389de13e428282a2806f0e4c01b409d86ce0272024c2570091088620782208b3f105c51844ed848613b2253c245094d061e2ae818687b30b941ec4597827e383a2cac6191b2500de1278036817f0aa405f455b88323972276c28f1695129e1488cc2891709544c040338cfe00ca224c2ad11dd11162128d1482132fec084442d848638021c5c38b1ad9101615a8e6a87b302e43e143c78c3236da1d9c53117e10e862578a04873f058c71a438d85ca37ca1c4c4611b690d8630f839e86830cfc69c431d8b063032184c57b18a10b6e20e8c0a80430e2401042a3905620b413cc4ab131909ae5a2864883f314440b540f183f203c417b405d8ab2171200bc0ed0b29000600b805d0a66000420e83a084cf160c6ea422d8cf62dfa105c0ed011a0c2202ec05d000219ec5bf801681d738c407541f38a9612da0cdc4271ccd06262cc8340802f005c30187e082cb04a40b287bd0fbe2acc0f78cc282cb187c1558dd5031215e432384570e6d))) (q (q (ReplayFast.packedGroup 6 0x109c2cc84f1045a16f413e8033067e00bc07487e101120f5c15582ad1c621f040188c150cad010e7178bcf165100de3b08033084e1c6c01b882f07820b6c71340378066066c01987610e3614c4244802f05ca03a43f0803708c6010c65983b3057217a40dc897a806f16f469f87e100660c94419879104fa00bc17287c1057a06cc3838933014620b468b82c9006d028e19289df0372263a01bc70d0e3a1c2c36f859909fa17142e585590aca134c09080368087109c37f83250a6209f4231877119660ecc04b80cd0bd217b43ac897b0226044413d82bf067a010c416409f96ae20ba02dc7d30bf21f6a01ac5f9101d00ce017864d05ca05ac05188790f2e22944488831048a05a4094805b07ae0b1413f8033118a03e42078bbb0e0e1c24385870f0df624cc47886c50e9209941318b6d0ca6195401a809f0a8a072c23c8b1f0932110c0e7810f045e18040418e39119d073e34a8697089e1c9a019c16b025205a40518461082a00cc40981cf088a2e3a019c0a302d604a40b4803311ba2504041841508c220c402d83d704fe0b141e7802f048a381430081ef0ff2233c5948445046d016e0b5812907aa05a4051883111221e5c43c862b005e1934172861f05e6231407c840f0632204c6fb8443173e15842a18579011637543478a2511ae016c66586c10d8a24cc3a28e4e80b7193405182e5005e05ac0b4812905e60c64409861f1bee2e7c2bc8dd50d1e16f4418862b07aa1584148819308de11ac45287970ff2083c0de81c10242050402d872f094e019c16482c703f90c66051802f02d605a409482f3118a03e430f83d5106218ac32682e50342073c70a8459173e158465c84ad01161914349868f1bba262a179c61f079e118420a89410c920fac5d48387197632e423f80f5013105a601780a310620914448879710f205ac172827d02d20f5c16282f3118a03e42078bbb0e0e1c2c37d89330d8a09941318b6d0ca6195401a8545039611e404f83191026000c15a810f0e5e1f6218cc1a1030a0adc05c8694813f021404f42f382520f3c0b580a308c210544a08ba905e636ac40942f3814605ac0e7812908c2105422286cf11ba2504041816907ae0b141e7827d005e20c412281ef1c0a2ca43fc82379b66235a0e7c0a3034b20c40c4c601119d05a605181cf118a06940b48831005e05ac15687d9011603b415588130c3e04a41e7827d048a22441118db31256235c257818911ba14bc2bd82f30ecd06262078d6703de06220e7c16b055a04a41e78461082a1b644a041a5814620c4017816b055a1f6404580ed0556204c30f812904fa091444888cf026e0ba411788dd0dee1b240d28bfd1189069620a86cc82d3028c418802f02d60ab43ec808b01da0aac34941298146398a069c03b0d4903066cd839101a60fc2051c16b0c9a028c060822d069103ae1728245034a3442060c0a301d605aa051c0a302d600bc3268169018200043f7841902721fc407c80e90fc2138442383d706720fd428c84ab19261c1c4998653046e2e1a060c169014605ac017864d0252106409c84e1108e0f5c19b833912be08ac723824f00760304461882f01f2103c13f8b7a8183093c38a882901822eba09cc4190cf6316c2308703088a350a094c16902d600bc172812907ae04e444f8784827304a412782e50f0a0b9433d81390002209c3d288b682d305a44e387e082d305ac32681cf0c7205a420c897f06721b6a0b4c639039e16f4051816b005e0b9418c865901f2193c1eb877d049e05a430187688c9f0c64127864f04fa1d0a327c61f0cf2193a352c2810d49193e32285710c8e1e24000803b049e22cc45881091016388c07c82950d4918e60b581cf0cf2212218cc001110d073e01780a302d621d439481cf125e106418c89ad0106193c25dc8290683180445f43199686093c0fa82f50e1e1d2418c840f0e2a319419b86388633093c41487d105220d020e7cced101234ac01d824f0d3607d4459879510d622c449880f9081e0eac51c870d147630940e7831909761c7423d8479139a2e5243ac16b0cf6212620e8995079e226a404c69b110d200633d812702cd11162f2861b0c3a11123d2cdbf0f49151e21185468f4b38bc45a47878256246a3b4c75105021da23bec07f104d1d4672187c08e5323bc41746a583d6311443f46298116246a2adc2910e5d028e0b5802f0c9a0b141eb80a30ab61384075455b805e05ac16283d70146193409484e1879e106430f8223125612ac19c880108c21e1a094c00105ca1fbc413807f0cf604a46a987cf101603b4224c08b09d9028e30f864d014603ac20c83cf0efa0d2612d855a85d307bc09b84a681d70b943a8822d00fd02ee64888b68147193405187e91042222c0998001110e10642708679111e03ac0fa878a814718a430f82c7057e19344248419079e1df4270867901d62d0c05182e901760a4414788090f7a1e94207803b19da1a9205dc3cf083219343f0882910ea20bc3e086db19da0eac327833701760d243a240a39092106432684e10cf203ac1e780a308921ca2075c3cf0c3e11bc68d82ad0dfa192407587028e53138430f8419079e1df439483411205138630f8419079e1df430782230db624ac2708338920719e4477c60111991ca630f8419079e1f7c11182ab159e24ac13a89e716e50d061a081f50e51) (ReplayFast.packedGroup 6 0x81e3348ca880630f5473182bf0d36339c51689b504f620a410386651892197c2c9847700621f0449b83350e9900c62de80f90d3628b416387e11a7e2bd45ef88210e1a1c3c57c8aff0e3a1d244158d130062124c71e8cf8858f286c4c94207857e1a6c51689b5105209841ea82e5105e199c6be865f0cba12142d28b031cc60efc2c0866702ca081c660898710421f8423887c1056e287c2728214857b2fe4249429980a206fa13dc5fb057e07fc13d840b080e0a6415cc9b510510a6646381d511c509ee13d85fb03fe0f5440c82991cc503d624280f485330afc2fd8833136a20a4332865f08ee121414c82ad1c621f046b3893d126d0a663328cc10c8a2af4581427b857e17ec13d882f0bf607fc15f83d71c3219b45c1865f0cba32444198829104212142d385a50fc200ec4168b030a0633042c08989055a38c43e081eb1482287c363882b14ae14ac52984d284f707fc6c689b283ff1864312884a81d333ec074405580aa07fc0b98383100908561df82150e61003e029803f03fe05040078a02817f2c0c10a8759077e161404e8716810303a467d8830803318ac13e82991836266440f87c10c4a088c4df86a3158e26bc0298c7911da2c0c3ac8467077a02fc0128019072206c404042378a2614244108bed1055081e10385390bc108b66ed8812841f10ec05a41fd952a19720eac66f136507463368b82830b061413141cf81b6016402981d483730a6435f4135826a08ba094c3210939017634d87ac8067186c6eb402f8252017400080330c9a0b940dc841b03a2204c2c4802f039e11ac5cf88ab095a25ac4e2852d0d1d00be00081b902520f5402e8033064a07444098831113200bc15a82ab0fb20f5c162872f0242052c0ecc28b173d0746000802f0066017409481b90836231407c83d50c56068441881cf08b22e7c2b08cb9011614f434941cf806604a40a581b9800206920cdc601106104a60008996823b02344ae82f080bb00046a440438a6a33c4021813d12761e02021c325129225ec1f884af127500de2cf88d6800300cc7398043079e00cc02e8165084a000401b802f0c9a073c09487f10fea1fdc07c80e90fc204742988af90296211c650846b08b218ec3188ae703721cda08ec3cf0066066c08e83d70f062c4a0e7c6ab162904a602183cf00661094000805d0c9a04a42988af90296211c650846b08b211bc31d863115ce32c40dccae510e504a60178001006601740b28043079e109401b819b097604741eb872903ea24c43838933170204a468b411d879e088c495811d08de336416886fd0a9626bc2c8411d8446187c0dc84b7000a047404c8afb0ba906e611183710aaa17520cdc2bf058a0f5c30f82231256037c139416b884a14c402340438002010a0b2c6791705000602e8037006619ec0b28af900021d840b4c6011165059621384611886179430d861d01d72ea41f580a3863e366202ec03700661934172841f014620cc00088bb01d616740b28bd905220a74646823500b90596051864d006603ac419800111760b940b2816b18250596051864d006603ac419800111760b942ce802f0d56231c07c83cf0ff6107c01b87db011613b440a860111a214c457c8325029632843468abf02ca048439740eb814620cc00088bb006603ac60940a38066107c32682e50146010c1e7859d0d5605a41498c1b053226643e089af19aa1d620b4c2e50066028c326804302d2338c0b5c3cf083e335466c8af90296211c346845b061e12bc004856f1ca505a6671802f01462d0c17280330c9a03a402183cf083e00dc2988af902963284346844302ca0bc4384890b0c5a156407b4165857e0b141eb8223155611d42be80f6814700cc0518ce301d70f3c20f853115f20c940a58a6307de127c06acd8b06bd028e4cd876080bb26bc5638c9f1b621bf2023c32506b60d5403c80470036006460040378066107c733803300ba00dc17280010efa0594019805d05ca00dc20f80010efa04b406a802f01d609f432680a307ae0b143948bbb0e0e24cc5c081690caa11dc48e833b025105a619f882d17ce0762051c3cf005e03e407580330c9a0aac156822312560fdc689816901461f7c3de87f305d21fda0b4c27d105638c4416882f1ace30542cc803081ab00cc02e8001006e03544588165821e2be2096c679191d043e31e863f0765028e15582ad1566028c40884490fad035601b84ba80bb00cc6868531006e1934172805d084a0c940a58af9079e1a341f780d5057a15fc07bcae70131017601b804385ca1e1201bc03300ba1ae4019819b008600cc01b80f711dd010e019805d0cf62dd402e822d0066109c02e867b14b200bc01b824504fa043c1eb8043056a271c2de824503ea04b409984a703a1010e02181298c02232a087c24504fa0aac15681651566028e0fa84a7013f18043e9405d8066066c01b803301ee0174044c5fd11bd0176019809f0a62022401b82e5021e1fec02e846319660ecc2f4897b014606e415c40a388c632cc2f683250ee2020c15488151c0a0afc094405d83ea00cc192827d005e0b9415e87db014606cc25388d90e1a04842cc84fd0e3a01742694129864a14c421384630ee232cc26d8097019a17a413d8b93022625ea087c5fd006d027e39980368113266c01bc033013e1d8401980370cf62b3441686b91056)) (q (ReplayFast.packedGroup 6 0x2c40a800f00861f7c01a825b01d2202a005c00b01eb02443fd40c58832251a005c04304b603d40058a110ad6237c2b188d08017156412d8a1b0a66047c508866f017e31fc678899901721dec00585671ace15742b488a910fa224c3878749018903d602180bf01ea096c5088c7f023a266409380691ace1c3438e81ef0832296c2fe80a480d3096c0348924824f2084417882b1ace3054550411d808602fc07a825b010e231c2fc88be81eb096c074c5331249029644980a511b10396410882f105a035e1d581ef1ace13ec60b40bf801e22ec00780a18bfa209a021c7f9102635244188189001e22e4418828f08de18643158879114a02e404788dd014223146b3870f0e9202fc2ac855d0ad2031444880430a6a259a062c0f9001e103c6328a3508561a6439c8452817f231400788b910620a3c6b3870d0e3a07bc23783cf029636cc44888d7014b0eac27d85cc814318641e784150906298c6d983391239027638e82c6811f18646c04089882a2ffa043c66f109901a629c8088801f1a6c5158081001d015622e8b028063006470487fe80330a5414787c0801f17d4007401581b601cc06b400f801e00c40438014801f00c434d800f145a005413e80190cca191c66083d510020272018c00f00321a6c51680150cca00c413f80d307ad00c600780190d3628b400a827d0cca191c22e8159017219142218cc100aa00c403483d705020e2c6d080f9080e01bc0fa82f50e1e1d2424984770572196a037ca890a7e15c44084069801e1a6c516806f0033015434d800f145a005413e80310ff201a43ec82951026006418c88dd080e07d41054069802a20c402a80930ff21a6c0078a2d04fa00c410382db118a0cd446e80f9062d015634d800f145a005413e83d500aa3304332864700d209fc09383d7011e027623982dd0865023e34d8a2d00df19940694069801e0154034801500de021e70f83d680df1994511869b145a005413e8167105220843e082950ffe1e244b5882f042e20aa034c00f00aa1994511800f00aa1a6c516801504fa1994323845d0c8a3304034896b0af217fc6eb4069801e005413e869b145a01540ac8ad10cca191c22e81590d5a20a415c88210ffe20bc07c83ab03de30aa02ac00f002a20c414887d904fe0f5c1478813135e1a6c516827d01ea01542c686a3041a05cc1b24055935e1b9c1b7814100dd0066333896e801f0054034838d133206e400c88e30fb6003c6fa80870c4a005413e822305ba26fc3518c79158a27dc02a8bc0810f1a6c46f803111262d044638a3d0c4a347a007c01513320e340dc87db04fa189411182dd0d4631e456289f704ea003c5e04019802a0e3431281b9133201a413e8031052620c441787c1135e088c16e89bf0d4600645628c7904ea20a45818759001e37d45a0882100ab0ee4191804100a901a600a827d071a26640dc862500d21f6c11182dd158a27dc04e80a480d300541c686250372266413e82930f8226bc11182dd103e1a8c5628c79017d005600a831e802f24343164015810e03a4043808f002a005c0348407011a03b44ae80ed00620bb43018d3e80d3113420380ed0062096c52882f10e1e180c3a4811d105d005e05081d4802b0284043808f01da00c43368c9117062b440ea85fb16ee0054176870b0c061b144108bf50fc100562268b83011a03b400b86d311f2180c06283db0f22208c41087e100d200541be831b03d60794026882b0ffe1abc6a980e483ab180c414411d946a2082050c0870cde09ec05081d509060472050c087011e10745fb85fb014109ee043827b0d3619bc213861317ee023c2fd80a1145a08d44da427b8692021a08eca1709c6370a072c3d701ca1ad2043c087023909be3238987196e0f4c24284410cbe09bc059411d811e03b4018828508160472043c253010d023e047808184a6091404042378bee23120b2c5f711b9023e301808e81a70ab416e822304f5023e04783d501a6199473140d387aa08dc41480d31cc617fc4158a1b15f21f8457a882081a708dc414840701f21f04047803107aa20bc1648e6319221d4435687e1055a07ac40c82ed0e1e1d24170844308ba2c0c5f0847709220e8c0b289db104214ac069882a85c320bc64887e10062261c5d580d302ca2082163c5c90b2630aa11bc7c1011e0f54731869b040e38f41c1882f03de11a4018823705da038c56c42378d36081c71e8383105e07bc23489870ab21c3438e82c70fc208dc1708b4513250b8623484811992370c170859311da2c842e3438388d2261c1648571160612046e185ab0ba623b4252435794aa2eb42b888cc86930ce40eac66f14ea32ac2f2823503a90cf60fa8511120a0bba19ac40b080e2312018c031063f1a6c51540178d86005a18ec58d130d031e4c48587131d015620f8aeb06ae16d46f3400f80aa031c007409d84e606340328c79063a080c1df809d140500c6301803104a6020218cc27d0fb2231414a8669114d0bce1d8849885b7199c5b4864508ba32da018c03105e60b6c70f839c85b70afc34d8ce7145a00c413e83d51cc619946d382da85e70afc34d8ce7145a00c413e83d51cc6199413d42db85723122164c58108e2261a15cc665198219142a48b0284f719743238433197e19142a4850483af154c0eb85b4806317ec15f869b0062101c4198a2d0571) (ReplayFast.packedGroup 6 0x26c40d80d510be044c3778ce482270a1443040d584f60354428820b022604f410b853104bd085e1058113022a12bc06a88511036271413c82170aea161c14e411380461d9206ac81b041a09ec120881b0106048410580d5049608bc37a8a5702261f94154c02302421e8c3b28b0b027e2e92089c02305b5035613d825b041609ec120881b0046020c3f28217188621641748b070f460aa4089846f01aa21143e242e98c8e191465f84590aea2c02170c60110350b6e09e8764858f008c04c427b84f60ae640d80230eca04f404d429990b617cc430427b9036008c105827b04f20a64089846f08b211ac3e28b01053630cc401411390362d745c78649100605242c382870536044c08a8b01106e23cc3e2429984f209ec105828510c2310c42c8299160e1e8c00e82a98242020c14288611886206c011822f0df203545ae8b8f0c9205242c384c3022a0a764908b0081ab11bc1f480d50f890a66323864507ca131c30b42858bee206a125c81b0046092a13dc20b1036085c13cc86304df17f440d424b96a20a7210bc5e30c3618746cd8b0108d6161c22284cb0c961824106c5f710c1082e04d881a840f0d9c1b8859083fb106438141e58bf2218a0ecc4150e05075623083ea81ef025c3b240d58f460f841f2844301721d543a688590c9a16f40778a6f10a203540ea849508ee303c19b833b10ba31bc42d8531142a1a3431d80f683ab21443c7875510b20e8c24681d5159a2dc442e41d58c9a16f4346863b08d6116458081d50a4a14c442e885b18de0cdc59f41d586aa0cdc19d885d18de216c25689c481ab0f9422187550e9a216424c8493074611dc607833706762174637885b0a6203520e4c52f076906d601788130cfa200a0d8c3cf109d067e1f88dbb1b9e17ba0cdc19b04961f920cdc25304a21e6a0bcc623088105b6099816c824f33641e783090296116c28240d38c4a07f4437401f824e002c069801f001e1fbc3f089c70cca253c1e786190c9a16246cb8bb90e6e08cc439417382860722093c0d3003e1994093816784b6253a0acc2ab1baa191c22c8a88824f199450d8994823b0ad42028d750c8903d611189af05522b1437e846d1831034e01880f4817f19b44a340bb8bd627741b640318062007c05f825b0832325439940a588b63012048c2a900ae00a42c781930375010e2bb8e6c8063007c05f825b0832325438d401f80161fe40188d49106219a400788b90c3218ac17283cf0122007c041808b0fb2158415a8405135a0fc45c7841700420ccc05280dc803f20c400788b901220f5c13f8669118a03e400f8c550e121c2c47886c5045e1804069401f9062003c45c83cf0c32007c5cf863f0c7606240a18c3b1b0a21ca00fc00f0cce19a441888b90122047405c80bb0c7a007c059804280d302e4059401f801e20c445c83cf0c32007c1f88601119e01a46e5401f801e22e415f819b119e050c30c82790296049c1f3859705161b9c1fd87670cc6007c2da839100c20e6a093c3cf0e062ea46c28dca8177186405d411d8c3218ac3ec8561056a02ee5c7818881230f3c30c82ab05ba26fc40f8d87158e2b3c5cf86d706d612dc04881b50362056c6f2836d00ca137c01f8178814b042c030820d033d02462c68dbc808712141b94031801e22e4005864d1a9218646fe803110621f6413e80430e5e048430088cf0b12261c5cf8d55051621cc034c32f1b09010e00587f91a92003c45c82bf0c32197c32e83cf090a010c2bc85530b5e153c03285ef041a36140a0829880872e7c18e86e680631bb4639400b8016047404886650cde19b401887bd0fbe1fec3f881270fed00c6005811d012202ec4e4825b18fe19bc332864d0832325401880690086029440a880f101a059c40340a5814a05646b540698cda1994034882e82cf157c3bf415985d220a2052c29503de359c386871d024e23442b180a4824f0a540ac4091823a02ec005894f0832096c30787bd0fbe00c43f084ef01da02443fd86190d961fc409387f703de359c174870d0fe61c7450a81170fd1049e30c894f04b60f3c20c812d128e14dc2358459046a1cdc2d28c488123047405d894f04b6024205dc00b001e1f3c405811d0fde049c3328a1b017622cc1748826824f002c00787cf10160a5408e864d1176049c3368961116e05662288016824f003c45d811d0fde286c6a7411f9b361f3208ec00b0fb203b44098295001e22e46a4811d0cd2199c46288dd1ace07bc38586c51062022c17484a701a7233c0908b6b01a5047600587f91a92186400788b9079e1f640768813052a047446e81ef10621b2c04588c51ace0ba4253870b0e1a233c09086c50e3a36cc46b80d3082e224427d811681a70f3c5fe889101a623a208ec619013a23ec32e8d8f04dd045e1d5840f0d7630aa072cd970c3219342bd808f1772045a069c32503b102766348c72802f159c00b8d6680871f6c2fe87c0806b1064458400b801e010c00586190cca034c4d080350fde1f7c3f0846f138e186433286430ab2003c3f7864d184e365c2ba87f70e6e07bc1e88cb30fd203943f880f91ace0eac207809d0e19039621183fd098a0faa01ac6190cca034c4d0800f04b6286c6488035129e202a01accdb0a7613bc3328c2f0c32265423780870c86156439481ef0976359c072870d0e3a17341d58d2e8017))))) (q (q (q (ReplayFast.packedGroup 6 0x20c0458db10f0113562fb875883ab1db418683110806102c43b81d510d90b662d582d90cc1097e26a825e81bf135406f41d789aa075a1eecaf707b90b8617083dc8cb335941ee40c7818e0f7232bc88107b902be05783dc83e713540f9433186620f721cfc4d5073d193e26a8e168c8324641ee46399b2a0f720fdc1fb07b918c63ae83dc8c5336cc1ee462796c60f7208cc4d5023105ee0bd83dc8bbf135468945d589aa31622e4cad707b9171e59783dc8b73263c1ee45b5962a0f722d7cca307b916b652183dc8b532b341ee45a795720f722d1cc2f07b9167e64983dc8b3b2a3c1ee458f95da0f722c2cbdb07b915f62d683dc8adf2c5c1ee456b92fe0f722b2c4d5153d158e4ef83dc8a8327bc1ee452792be0f720afc15f07b905760ae83dc86770cec1ee45258b520f72291c5a307b912ce25983dc82b7056c1ee45198a320f72290c52307b9147628e83dc8a3f149c1ee451b8a4a0f7228bc51b07b913c629083dc82c313540b044eb89aa16d2274c4e907b9139e27583dc89cb139c1ee44e38b4e0f7225dc4d50b7112c625883dc895712ac1ee433989aa0ce225bc51707b9124628f83dc88f313542a04453927e0f7213ac56f0bb10176007805c84e317f40e3420f8c4a197432f8275152a083c1384275844e083c13a425f86e2097a1eec82d08f220b422986050f660f74460849110ba003c01788b50d96236a248c3dd108623021eec82d07ba1ecc25b824d11ad0f761ee87b2891b321c5f94451884a2fca1eec45110ba12441ee882d0c0a00bc46d866508a5114641685f707ba20b446b867d08a50f761ee849087d30b3c111827287bb0f742b184e3105a0fa43ea845108de096466244518ac613c445a43e987ba158c416829109c90f76246882d08f20f7412c856287c30ac437643dd89c60fa446a882d10ba003c45a846f0faa022c22888d7005e0f8425d81f5111a092c1ee84a68ac720b42fb8563116a253c46b45638c0620b22aacdc914690f7669a83dc8aa70ad44934545827a25e229fc2b1171d14ee0fa83f689f72a7417f44e389c638b2278c00f09cb096442e44e388a2235c4168419079e2ea42fe860111b2232c222875709c312bc26fc2250bdd136e3388bf2897f07d45ef44b78f660fa446a84b7105912ee1f488d510ba33bc1f081b313f6332a25bc01d0492236c67d87f4893f187c153867d0c8d0fa6416860107d11276237857b0d0228721f4c3e91195123624688d8892311e4416448d8bfa20b21f4c82d07d211e62fb88d687d30fa442e84678a56055222dc40f007618a21f4c3e908a2235c01788db0cda20b430088cb01ca114e2fe88d888a317dc416444d8cce261a21dc52d138910ae2268a7088372a7418343f781e60a4417b43e987d222d21fac0570e690fa600787b287cf2d7419789e1000d0f86017801f11b50f7646d87f50c0a1ecc1edccfb003d0efe3408644877b03bc31443b9864a308a1dac21710c10e760a28d2c813b2da404e861b173d0e6e1328263015202ac48041cf85621e22058c0b101b6073c02b8868872318644de438b8c42346432e43838cde120c4d987030c421a2a051c32701450df62fb878c866717dc47242e98012001c186831107d5059e007801f117a23940b387fc853b179430e861b07e2213c0038332833f193414e41398272067c230867b088a190c17485870705067e0cf837c870715d4262864113ae2c020cfcc390482067c40d437d8272146429883828273267c1be813905c20e0a1bec37d0bd212b46af8cb286fb0c944e2897b0aea04346af83f285c310641e782170b7a0b8442d895f09561464423837d0d1a17bc5728ba9065e18ec265437d842e16f41be895f142a0e0e19c884686fb1a343188444842f206c300885b042e217a14ec419083a01fa01cc0391715039629580e5128d076667d8cc6833f19943d1861914361f9414e81d9065e300c0cf899f097e13142f783df130d067e33283e707c60f740cf84c1130d0d2629689a4842f14ac40d8217083220f210bc2170c1d01fe03f8864866f14ac55f4335895e244a10bc21710350c8e2fd8cea863f189c3d0411781f2045a18ec3c30bbd0c66184802e859b17dc01740e1859a0994070865484bf097c41c8cc8862f0a9c6f843098bee1e7a176c4591bdd0aa62ff87ac84bf12046e141d985d209f4154885103b2216420782ed0c86097c6af846f05161f1415b8121028603bc3f28cc70076246a176c6410aea161c58083d107d617dc20c886083b311840ec42a9864a0aa416dc5e30bca186c5da8d5f0b0e0fc408684d085530ba415482b7057311bc0a542a98b12190c6af84ad1ca6083214ec4b90c3e2fec6a982e90f8a200c13e808b025608bc37b86f50d92295c14e88510496083214ec08b141e0a7442c89b711e90a764018ba516a509ee017826f917a003c3dd425f8126022c42b846f0f89043640d820d04be0434170885b05721f9406a827d1036020c0908cc7049608bc42886f514ae0aa212fc10d05c2216c15c87e501aa09f440d80830242331c11786f514ae097c154885084bf035440d82e110b6043c672410d9036217c08682178bfa33aa086c2e110b609bc4318217021a186c30e8d9b1571092e2128a14821b085c2f186190c3618740868b00842f15ec33c864307ca391a0e5c2cb04c6072c32940d59036) (q (ReplayFast.packedGroup 6 0x3c225885317aa19c43a088ad12662e22043c167113a021c2fb88a50f52092412287eb10a631d467d8cd1114222b4441801d001620ec1c1889682cf021c2fb88a50f52092412287eb10a631d467d8a1b114222b4344801d0015021e0b385f7114a1ea4043800b03ca214c06b8293001e03e400f889704be220c24784250c1e19b445084fd03ea12fc60a837884bf0e5c1ca8393081e140c01d871283cb021c00587a902ce17dc452839707320e541c9825f0fd60d44441840f0a0600ec1a58719121224cc26e8651029a0794456435182ce1ea4043800b0bee22942478409112e09641a8440984b231f212fc00b0bee229412e84f504be220c1a88c7f112d0d461cb83990726101c225841f0c2e19c41a8425f8bee229427a825f0812225a27ac399072a0e4c27785390a66228444e855f0e9d102612e892484bf002c20785f7114a09741cb83990726112c12f889d0a662fa41a8c9591159021e2fb808906a2021a1c1c40904bd0d462fb841d11490226452866f0d1213d445640878bee22945f987a90bee2294429800f005e225c456860f010e022419c8351068b08d41c141678bee22944548167068a220c3d4840f0812002c44b867b14ea1b2c456802f04b2214a27ac02f10a50d160b384030bee229445483450cf6183c247c5f7114a14c42a343458bee2294454856b15f2151a0b3c1670c06225a18dc67d041d097e1cc8395072613d418d834482cf17dc45288a902ce002c24788ad04be151e300889c84bf118433d84230a8e365c11b825f05d1123e452802f1076214a0b3c48f0e8224242fb88a5115212242b584190c1e13bc0b3448f91522e442fb88a5091215ac300889d091e1f2c07787a88ad719f433280d6891f0e5c1c9848f08862e442fb88a50ad6214c07c87a88ad7268c26bc41908890796338825905ae2fcc11f85e7190d059e1ca839909ad035e2fe807f83ca035c2fb807f005e09ec00587bb134e239c2e3802f11ca16a444a80f90832059c2b5852719da00ec47088d303ea04cc52245c78bee01fc01788e701ae09ec1e788fd068229b401788e504f610641e785190e7a2ea4197863b0b710c8627285c70a9216e20f2c5f700fe09ec01788e504fa0a4c147827f05221cac0f28cf507ae1f7430f832108de10144d785790b661cf404b80b08d470c942128e5317d612bc573830c81af17dc03f802f11ca1a8c44a827b01ae2384346c12d02e5035e2fb807f005e239413d86a3112a035c2de868d11fa29b4087c425021e05b4361863b0b0e32cc1e882e88d8705b41928531084a0ecc5f5892708d6116465846a380fe17dc19f8339005e239413d86c30d46234a361c33f067212e436d419f82561cb206bc00b00fe17dc017827b0f76269c0cf88950c02234c0f280d702e717f447340d7881e00bc47280f911fa035c3ee83e311c20b8440b85891772190c221846b0aaa16cc0fa81730ff90f8e7238c270a5611ac22c83e313a616ca170c08b01f200bc276816681af23f46fe846f102e309c32188e10ab2035a0f2c27d05221cac6bc87dc833f00bc4728425142a29b203fc19f0bee218410b81e510b616f4346807f04961b0c17041e5833e079216dc61d0c36366c16d471588321bfa0cfc5f710c201fc432819f0dff04e404d46fd849a091c3d14005800a026237bc67105ae0c12376c51f12491b860c9857703851b66296897a8d9f14d44fe400b801620a2008c01107d11b36370822e801717f400546c9895617ba361c3390d450f6e0b183da8017002c41446c18a2a27c22d6c57b0b591afe271865a8d770a545344389871203aa35cc6d907d91ad630d84b10a46155a357cccd1a490e6e2ba853c830b06141cd46ad85fe18fc18244df8b0e04f45e244c98d022a321a0c4b309bd0c86156892681cf0b0c07382f0846f15d44c3400b846e002c30188b0806b0c84264400b8c0a002c0178add00690b4e12e894e82db15d42568e52806b0f54302802f006a2162005c8c7119228f40058601117e16244c38389129e05661e782331b75002e46488c7147a1ab40ac83d70f5e181440682d310b2002c0b6812b03d60a1c4448601117e03944618b0b06821b743e888f108de329411746ad8f5e092467d87f085a70f5401ac03517e5083e12e8c4682b323245fd86ad02b20b4c153820e82b32324356880d17f61f443d7860510b207640ac834100151ab61558dd5072215e41c44341848a022c09581970dea295c618888902db109450a834082b323243d78605048a007c5fd87d1011623f446181590d5a03944068889117e07ac0cb803b0a1a1bd452b816c8d5b23244618dd9191d03d664f80f48d57206c53b882880631a944a781630c0a20bc3da86ab0c9a19c433281d90062335a355c6a5124a325c20c8c95129e181447086db005e33a2352c1630c0a090412e885f0f6a00bc00f88e08d4710644234323801e0c8a34cc54d07d11a5e04589fe87370a341cd41978536065a34ac42507dd1a4e20b8400891b022c51043118eda0c361b2836d06de0c3426a86e6861b003c43686930ee60c441868605005e1cf4246846f013230d2349c5fd0eb11a2e20b8046891b18ac1b2836d06de1d6426a87670722199413e848d0eca333c007801f10da1a2c1748781084a100c21180990e0a1dec6ac803b01f21e1c392448d8cca1864246468b86de) (ReplayFast.packedGroup 6 0xf5430c85e50a2e14b429882830c6a0024235844507e20d4c04c80c10abd19a630e861b0bca008c003846b07e118d61b286348abf192c24181950abd18d60b2861d0c36185e1888765032a2c0a2a3c61d0c36161c31a8009000e111420b870489bf2c041fcc009000e0c420b2c61b0c3a366c2f285e307f2132c26789dd0b0e15ec31a817107e22d14188816502190fe630d861d1b3617942f183f909a2161c31a8009000e0fc4188876502ca2d121fcc533028a04f41fc44d58bee2e9a1fcc4d50ecd05960b282ed817202620cac1650c3618746cd858f0c160bb430b863a82cb186c30e8d9b0bc606542c782ed0a8e137c159861b0c3a366c2f283f907e206542c7860b05da059404188fd0c3e0484263864b0bee0f5c3fc87b712760b9c2cb81b5050e18460f687e3045d137e30d861d1b3606542c782ed093b17dc3ec41958c3618746cd85e507f20fc42f1849d032a161c26f84d100461d4a24ec61b0c3a366c2f182b3093a132c3178944893b186c30e8d9b0bca0fe41f885e305da12742a3c61109a1127609e85f71275059630d861d1b3617941fc83f10bc612e45d684d10996008c0b2852f027a0d9445141658c36187425c8bad1b36178c26582ed02ca12742a3463b8bee1eda30bc0b90c76185c2fb87f88c77186c30e8d9b0bca178c1cc825f07e232c4002858709a2192c01182b10291185e30d861d1b36187c2f180ef0c2e13440908c5f07c5151e30d861d1b360f542f285e30af613442a383f11296008c2e3c00502910bb6305861b0c3a366c29585330a320bb42e3873708d607f2305c8af0c3618746cd85e50c160fc42fb8b9e8c17178c30d861d1b36182c05c863b058e134231dc61b0c3a366c2f285870c6a001c04c83f08c17182c31d85f7112118ee30d83f90295185e30e86118bee32e2305c61b0c3a366c2f283f907e219f429887c9012e0acc3828de90c95171e124860b0c3e0f5c30d861d1b3623f42f1803b0b8e18441fc81fc8c23103c01d82490512126c1de86c7024204ac38e84d11022156463b460b87320d2c22245c78c3e0f5c30d861d1b36178c2c48a0d09a20fe41cc81210512103c1de45a38b46187430d861f0bc62b8441f87ef0b0e092421f852b0cfa14c445b8d37110e1f3c01d8095051216a44058a0d070a109c268840f02420ef22d4c24903da04ac3f181968b471eb4176c61d0c36366c2cd82ed03f9166e18487b68b1f187430d85e30996133c2c385890ad700246ce455f8c3a186c581882708d6111432586090d02052c23c45478a8e17dc455454788d610fe2fb88b8860f0804183443d887a10fc2f7453b8f3a003c40145398cea086418041e38b36078c2e5451f9c3a124a21bc2550d810fae217843707d5146e1e78c0889eb0f144a944e78a2e12ac4e244dd86761a4a25fc47f00fa11a2254c45f17c102be14180af0ae2190a252c3510c25128e0fa848a89432a9418044538cfa114a043c087104511b657d83ed09020e6222dc3990c8d06161468184818311b406043e38492116a14bc2430a75047e1b3811e802f0a5c00b438981ca0f8a141c2210711039e14180e6893709246204039881e00e2069c2dd01a501fe315807e891f096437b441b84ae106a072c67901c90b2633382c8815f088405742d98cea0b62244c52f156d121e1cc8d7681af1a0406b42718c5609c2083c489020d042e244810a88eb122423a4473891211ca241c4890d1d0f2624483c8879712241e544818912121a005c4a5001511fe251800a88d3128400544658952002a081c1030015118e23f800a88af115c005445588aa002a20ac41500150f161e2800a87830f0400544618902002a22fc48300150eee1dd800a8897117c005442788ca002a211c67300151086231800a81ff03fc005441d88d2002a204c49b00150ff6342800a8733118400543978cfe002a1cac66900150e4e344800a86f319dc005434b8846002a080c10100150d1e33d800a868b19bc005425f8d06002a110c4210015035e333867f01ad07962ba89c482cf161c2c740af8bca186c30e838881130cec2734087810e17dc4524087810e097c3f587a90112059c429800f112e16a4441803b015e020c1a281e50e421b941a3849104410d1e04487a902ce214c0078a61112d0d162778a6083cb0e541c9834b068e100c4a640af8f52097c3f58089010e059c429800f112e16a4441803b0c0a00bc45681e5072a0e4c057872106f22274286834b068e100c2078315068a002a1bcc00f112e146453040af8112021c3d4816710a6003c44b85a91106097c3f586a70dca332c00583fd015e088628c88a11ab622720b3c25903c902260f282590c0a02241bc88a10f5215ac4548167112e002c0f2860b04be1fac124839707320e4c429829303ea12fc11085f90e1a220c44e871d19fe1a8a1bcc66d0d0e035a0f2c7a904be1fac3028087072a0de4044800b0ad622a40f284ef0922146c28c88a1110622742af89f316222f4a0f2c7a906f21814044856b115207940b3c6050112059c0054383884e002a1bcc08708a622742ff894f112d097e043851f04be22a403f83790f5101fe66d8a4b0c2219ec03f437982c61814120825d10a600bc00f88ac84bf096c04387a904be168a1a8c41d0015097e302808900161bb444b8167880e059a0f2c925112d059e30280890016))) (q (q (ReplayFast.packedGroup 6 0x28022eec67d0c25171e417852f105516a62fb882e874710541e783a2856f068415b45a3897e168654c865e829f187c0a743bf905e2eac1df4597828a1b3a2c7c001176d0fae2bd86488603095c12f83eb060115ae47388fd067e12e41a382308abf1824306807e8a8f093c207803b12e108c61a5823087bb1a1c1ee421184ae056c3f64051842201440e2451f82e620d2137c26f01ae20d2137c51f04de219228fc51f0ae223f4159864484df151c237826e8a3f147c2a3c835184e29b228fc45d1c251236353848c8a2f2a94556806484630e6411844dd8732190a26bc45f06a21002262c235034d03fe07f8064891f115c2138ae0890f109c321441b87b61eb21f5caa50206106a1b1c0ab015a135a180ca9d06010a061408362874f0b0c60e43a388be10021c2c10300c90dfe28f860685c3118c2344195832a2eda084c667021105a6413846702d109d61f187ce8357273c0328103091d069e22f865e823b181442b802f117a3704332860510ae00bc45e8dc1051e0a44669880b023a1f3a0acc07500c9053e2438646821f115c21384de81ab0f4422a88e88133180c45e4085811616a2031c52304e9012e1e784dc8027090404a80130096156430280990002018c33289870c8a110c237839904fa23ec07c8bdf0cbe1c3c23b87490929018e02585590c0a02640178001102e0a3c0318347021e03e45ef889506721c3c2078c5c80c700bc000808480971564302802f0002012c031881706fe0216321846f07320b843ee40638c0a02640178665003e261c125815908de0e6409583ab0f15012e2ac86050132003c017862b117a35a4405801f130e04ac253848707562d62009c6050482025404c800f005e18ac06a814f117a1e544358d691016007c147812b070a221c1d383ab075e2c2c36e86e911e2018c0d5822f0026022c04284870f9e012c0d386b319020f5a1c2c605005e003c3158d6915f1053e302802f029e007c3fe853306fe183c1a584251a790dfe0008384829f181404c802f000205640a7837f070b0d1c0878d3c86ff0e8c000824b112a0eac1cc834b08d2190c30785870aea13141f585b2829f1064332824b02560e8c4cf814f01f20eac27684a70f92020c43d414f9b2e0e640a74159874618ac67a88170496365c40383ab07320d2c0a7c23708d2118417440d58482025400080d5029e19941c2876b0e221b941bf8d9704960ce4607848502b208cc282437f8c0a0264007880b051e04ac5ef8b0b06fd0e161208605013217321bfc88702cb0e0c50a414f81aa181404c802f102e0a3c095814f0ed617320a7c605005e003c45e87110dca2f7c585834b068e285444a40d58c0a0264007802f003e22f43fe88170a660a3c2e6876b0e222f7c1a583470c1d026601781f503de007c40b4095806a215c20c8138806b180c40d40018c5623f40ca8605000200d4299816504b601fa01ac1950c0a23f4000809901aa209c3f788570b4602640a7862b032a181447e800119be215c30d861d15c234dc3e78035110e178c2658a4b070a0dfc571864b0f5a025440582fb0b52178445b40d58a2e151c06a8147032a181447e800116a1151e30181950a2e0ac4377814f141a19f447e8ba70fc220bc01a8d37084e20843e0879f003a29e228bc1950c0a23f4000814f01aa187430d862b0ad600d4301896310361ffc3f08d370f822d5441084ef0a56146441781ed0f3e166430280011036096458e86aa830b0d445f94035832a053c2f18034810f021c0c24151810e054226bc08711ed13360438c828617021c185448b810e2c62222c08712a10eee043869086a7021c34f4277810e09da16dc0870d6d0b2e043891682c304440b041e1877611920e6c15b0c81060e28787e8829f18745a2861d0c36161c04c860315c103560a786030306065447e80d5005e026430e861b0bc618ac5708cdf12a9060e0c1814f11fa035401780990bc618dc26681cd0b46215a0e6c603029d065604c8e62830702640c1831b1cc5060e47e80d5005e187430d85e30305053e47e80d5005e18ac0b2814e830721845808533141105964b1881b041e20c20a7c8fd01aa00bc04c861d0c36178c3158963104e2d14581881b10621f8469b84d1099a14ac298851904b21f041c284ef105e208450685990ffe07b43558b1d0f3d035604c8e288183060c0f0814f059616840e640998c3a186c2f18d9b02ca026426885870012001c1888b01032a2d1204cc16509ae145c5e883530c3618746cd866906ca186c30e8d9b06a611ac0b280d5032a030426382db0c961a0441781210132165c3ff81ed09161e7a06ac35308d6111420180c109de0b6c30d861d1b3617941f880d504a2181c3bc87110bee0d4c30d861d1b3619a447e861f10322e743ff859706c90b6e26b861b0c3a366c2f2835308d60fc4041844508060304263812109de23f430f827d0c66145c2a382db1a9a181c3b7877912661c4437c822f10320b145ce833d05e2194c1778e3d105e164c0ef87c10bba03cc1dd45478c3618746cd85e506a611ac1f8866902ca0acc15885c68a2f059447e8831005e065443044d786a611ac26b43538c3618746cd866902ca002430b428383da122a060c1650c3618746cd858e8133059430d861d1b36163c2a3809911fa208430582cd10a1026630d861d1b36178c268866902ca) (ReplayFast.packedGroup 6 0x206c008813b04821e8c37e886103b2219400e8347129d04ee10b86fd10c1004600882b310360834043c715103500460a78011010e036e010846f0cfa034c32589a30c3605bc2c84087829e00440108595027600fc05b80870002249c2ac8831106a20bc1d5850f0c0e1dd438e85cd18ee170c0f68593039a1f8205bc40f081a1eda043c37d106100862378681160900460a7846f067e004401089270bca187c000861d010d0086237833f02ae06c401083e716ba02dc6cd878107a218bc27040b788de0f9c5ae89e11a620fc2010c33f02ae1a04103846f0b222a1c2a6833f02ae18bc237802101b60fa405b415788de034c325829d134500460a7846f002219f4069864b1346186c30e8157001205be1c381fc82af025c300874a8023025c00885f70ecd00460a7813b007e180400885f7119e0f5c00084af044e24b2008c0830b2a0a1c2fb8015119e055c46e80010756249c2ac8011025607b4375822e82af005446e85130021053e40d809b08de034c106855f027104ee080813b12860d1c089414d875e173209dc0010415040623780b904be0404044814f0c36187409d800905d2001c1a587670f0217dc181413b88de192c524838f15a6002a09ac3cf082a0fb2083c4230951035611080d481f703ec1794103872a365a06ec4af044e17ba06cc0d70329034e00086468177000436440a787d2088c48a81d312e500fe01f87fe809f105c027408984be116a043c3f10042289a03ec67505b20e14005407782ba12cc278808880eb108c0d3403f8bee00fa027c33b0902247201fc03f102a17f43ff404984b21464492403f902618ac02780770a76202c3ff8049100e092c01f40498ffe1e7403b880300921f7c315804f005e23f440988170a76202c03a807d10220e2401f407d881e00ec12780f9174a144c08b876b0ec61c441148c6c80ef204c315804f17e601dc40785ff0832202a03bc62b009e204c10787df102618ac02780770f7e01d43ce825916aa119c2988811100e1ffc124894f14f2202a03bc00105661914323845d00ed01e61c98bf280ef15d40f44075902601d45f78259102501d603a84b9007e1ffa03ac813100600bc40b83450a76202c1a5880f00e3092c035c5270672019e1e784d680bf116430e83d10a6d014e22c89d6809f204c40a81b519e90126409802f07b6205a01fc601101d00a63fc805303f6147403b87b71c3222e4033806b02ae019412b883100520f346a54029906200a41588d4a8053095c16b805f007e2374418804902a6055c03a866b06f2238c01482bb00f2088c3128a7303ae01c2014c03f1276013c0148d4680f3204c471856710621f643bf889107fe0fec300899080eb095c16b805f106215441828485122a02d406982bb0c0218644678977028a0cbc65c84eb0a9e1342035c83104ae386445c867505ae14e40ab8adb122a0f3c032807d00ea062429781c90bc205fc2bd84c31b0e0aea033c7f903f6014c70c88b902a600440d2852f047a019c12b805f0a2e17ac4ee406784ae14bc1ce876680a3105c1af401581ae0272008c7f900ee14740fd80531c3222e412b87b704e2238c00882b10602005454582ff079e017c41887f900a607ec03b851d1c3222e40a980510bd6180430588ce80a3050415882570a2e01cc028806b0c5e07cc2f7401182ae386413888e30976237447288b91062095c3db8067002a0044159891505fd004670c88b91062054c00880790c0217a41e888cf0ece377465c89348023088c30f82a7002101e64188e191172054c0ab825703321804467800100f20bfc05380870175029e00080d90c9101e60008e191172054c0ab825700f20bf405380bb0c8603667198b9e8177000465c80bb0bde130c0ac817e814f00040b7805f065e0a2c5cf8643010f12f411d40798fb21edc00e8e1911721664418814d04ae0c1431e807909de14d4448840f09b212343aa40799bba134c197805e80cf055c12b825f0732019c1c28239154a180403c88cf0002190c65c83d10bde12f4261817e80e3307c1b884ea80cf019c032405380a6398a035c2b10409014e3fc81fb04ae147403b87b704e2238c0298071010e08946c286af00d61ab423781070731021e12b823e80e31edc02988310312095c11f82571b0a37740db40678206097c182405391c620c412b8aa502ea005406b8601119e14bc2bd8aaf0bc1005641882cf07ae0b5c4728aa5057e238c1ea88dd003a14843c786f90e02005440982b100e20a243ec856101fa014c06e80671276029c09d8db880e30ac413182650302029c03387d9011608bc3008121119e16240de4067856211bc07e8d0e802b0b3c1eb8aa500ce0afc47183d504ae1e5c43c82870c02099446780a7010e1f642b082b301fa036400a80710a8a24ea043c287011604d40434175954a095c081825f00f205d40be8601119e000426384dc80f30e6403c841508c9148615f82d71626239228ec7f9153a07ee0fd87b680ef1edc03b81fb90c21834418406b9b0a1f1c011806a80ef1fe40d2825702b607ec28e8aa51bba01da10cc43d088105de3fc88dd0a42056c3db88310c1a218412b821902ee37740c4460d805e091400f88e4867b118422b800a84a3094419e4029865e051401440a9815a02a42224609904e017441a41d783ae1822305c5891bc518263318a730c42)) (q (ReplayFast.packedGroup 6 0x3ae01e88310be220cc32680eb09f2140427f84f3105e2eac3f088211056199c7318bb90a7a07cc58140eb807a20c42f888331cc613bc01e88310be60df407584ab0b7a144428787e11042165c273856302ce07940b8875883f700f441882530f3d07ce235844c81d718644178bab0cce03aa0e9c599121224cc32884fd0b320eac1d8847b0615071e2a085af112606f406b8820837b169c0ca8e4d00f106e60b488b6836f238401782168363234c017885a806f12cc20b803716e506ae45b8513110d05ee1a88526827f04fc01f40098012001c187415b801e1ec20a1c4b3062504be0a1803e8237103c12780f90235049e00f879a823707d42aa41178b76170a07ac3251362019a072c03d106210442058413104e2084040839902960df2057c3c105c202ba051c3990e06117c1ca891d069e11a2040c1c7007b005c41a8605005e206c12c8081007a20bc08d8d26811b0d443074081807a20bc3028017106a00bc233881a80f30004198403d807a0d443028017106a00bc40d8079007b00f43cf405582b605ea01ec081104e17ec01e87c10c0a005c41a802f103620cc4b182b3011a20ac010800101a632fc02a408d81020baa01ec081104e005c41a801d025e103c1d5803c810304bc2078017106a0eac19f8605005e206c20c83cf0102049c12c859f06721664607847712b2120422188248103106400b81b11069019e2558320807b03bc046803d0855005e3cf806709b6005a033c0170ce210644138de119cd005e40d81b701ca206c30283db1a7e1f840078827010220bc00b851300ce049c3328345081e0eac07c81ab01ea14642b7870d18da24c41c682bf014503d607c8017081e18141ed87e100760cfc072800f104e02044178339181e11dc54b8c6480cf005c19f80e5103618141ed8d3f0fc2003c413882f0c1e03d428c833900ce00ec289800f104e020420780f9035625c408b41ab8bca189430c86210c460e346cd8c710aa903d600b860510360f6c072882b01ea06f430c81d281eb005c4158ce30371039607a80bf19c603d43cf866d1066039461c40f58cda07cc644882b036e206c20f882103f620cc30c879f16ca03d40d541fb83e619b46448ce083e709640db881a83af0cdc01f41b7883206dc41341578cda195a096c46108aa168a072c8330c32039425c81d702ae209c1a5812d09ba017c0edc5711c21055e007815683af03d4097c821083e005a072c6190b7a20ac5d5852b017e03944d2808f104e003c40d82f905f60acc32f84330bc210241c0847281eb04bc3f080f505d504be302872307b6206a07ac8330c3203d425c812f1036076c0eb81e988d613220edc33f03b504be07a833f007614344198619097203e4040812f03ae076e20c805e83af2c0c2d2865d046a253a0dec7e10a1a020407c882f1a7e151c08b412f8c0a00bc41a8cc108d609f44c3858d025e00fa0dcc0f5097220cc19f86050372206c01788fd0f3e003c118882683730d4407a8bf2836318140178bf31035049e41585f901e9046e30286870cda206c017883481eb20cc302866512c600bc52f40dd8406046a00bc6050362206c0178835002e2f9c4cf8821037a1e7c00788270e3626c40b540a3801e209c41982df18da1f0407a8998802f18140d8881b005e20d405183450cca20cc41081d7105614c430a879f04820724417800f104e06f40b5814b0886005c01f8325079e1a543f08d3f01ba2c245ef8709121618b42ac84d315ce2a9a06ec00f104e052c22183cf1066088c312812701ba1f040dc82df0e12242c316830f0ab22b9a0ebc6050362206c0178835014619940e9c5f91065028e4108a150e36184c11a80a30c0a06c440d802f0f3e003c4138613106a0f3c119838a814718140d8881b005e23f43cf800f104e208441a81c903a613ac0ed865f090a028c581846b0e05074e30281b1103600bc3098835046a31220e6cdd5007d072633689a8837b18141ed879e836f003c3cf41b5842a00fa0d8c82104b2177441981b10a62338a0d8c2590c29066654a819903a613a20bfc5fb0f9d037e06f87d282fb0ac401f417586a21772080c34b0c25037e30087c0816b095c1e6883502c602d418d8100816b095c1e68a64814f095c11182cf0c3e0fa411f80b502ea086c25680a6816b187c1f4821101be029e111861f13d2029c21e80b482eb14fc11182cf13d2029c55580b482df137430d861d09bd053e20a891c81d7138c6e940db9ba20f2204ac09501b60acc14240db812a004406d80ea81ef17cc44540eb8bee208206dc095029e11bc06d80eb1286034c325861b0b2217dc58240eb829e11bc0b7881b01ae052c0a780db176a249c2c8854b14fa03ac07b416f81b602540a78a7d057213543408097124e16442a5836f01d7089449640db99b2053a04ac14f0022036c04a889108de18040a588ce812b036c0a78011012a03ac42884250dfd03ae23782b30cfa034c2ee84251a5d025612c8094813710940754095812a026a06dc14f002220c406d815784b2206a06dc157084a214415980da82af177440d40118022053e42b82b30c56398c66f89950002034c10f80211ae504ee21f8826814f095c05382cf09f5008630d8a1880230044120813b004225d40a782e715621eda0a7c163020317dc0144021856604042ca8021106a20bc00e879e8277) (ReplayFast.packedGroup 6 0x23412e80e8811b18143e2802f0fba0f6c3cc4073862a377a019c8350666005e2de8605002e00cc0848217005e284c00b86050b7a042410b802f011a1f7403987bb01f209ec01e8291024e04dc44a83e3024204cc06281b0826f042400b86050b7a085c017803d0d1a09ea093c0170c0a16f40848217005e02343ee87bb007a022c03980f909d9023600b86050b7a042410b802f04de0814473407387fa005c30285bd00e602340848217036200bc13d856b191e2252084c259006502360398033002e181412c821280e70ff4295808c806716f403982170d0e04242fd85bd00e6085c3438033110a16f403982170bba00ce1a8812702c205a40198dcd0fe500ce093813702c205a42de8073042e1a1c01987d30f6206e4527888b02b6055416f415b8f6200ec2de868700661f4c203836102b60f5c30d861d1bae0684146803d025609241de403385660b841ab86451a6e00ca0b4c5bd00e627ac10b41618b7a01cc10b812708ce234209bc5bd00e604dc10b415b839e055601e80cf8256033a09bc687129d049e2de8073042e1a1c2ff8109929e05a2067c0ef05360f8a039c0170c0a00bc172807314be06c2039c0170c0a14ac492827a80bf080c1718193037d005e02f801700e6266c413407380e616f410b805f002e17ec08c40c583ae0cd461040178cda031402f8733002d017e0e885bd00e6085c336864d02c20f5c084805f019d042630c82ad0212003c10f40cf80e6069c0ad85bd042e07440aa866d02c20f5c13380cf039201cc0d3815b0b7a085c0e881550cda05841eb8267019e18146e680170032076409b81b5024d079600780be839309043028017003204dc0da801f017d06d605f80f9001e09d20d3c16107ae14ac0f241618c3216f403982170cda098405f800f02c22654644852b176e26942bd8dd31afa16940d38ae1036a0b2415b41a7846a10ca0b0c1d10cda193402fc3890c32253c1e7841900be14dc119823508d62b0c28241198f72003c45d40cf819e04620abc2350cbd04660ab8161046a04620abc35102ad0586336833909ae17940d341558f4e003c44341198cda1292067c383039101ce12c81190cda01cc30c80ce80e70f743368119190e177403941198cda0e72067c155092201ce0aa8259139e2b6c65780cf0b56173c032891500e60462067c2591a42033a08cc2d704b2046464386128233179c312823f057604640b081be873b0964483438f80621fda1c6c8510cfa224a0adc15b11650dde5378bf91969056e0ad885a85b3186c1bb42138bf206c201fc2d9007d0686109803e81bb037401f419983420662103c1a1040d02560d080948023068400840138342004a1c5ce69007d0e1e6f1803e84cf099c01f43818dc200fa1bcc553007d0c1e183803e86ef0f8401f437587ea00fa19ac335007d02c6058803e8323064401f41cf839e00fa048c091007d010e021803e86df122401f436b8dae00fa1afcd53007d0d3e1b5803e8687101401f433783422682198cd91007d0c8e4d7803e864325ac01f4313874200fa100c201007d0c16368803e8407080c01f4303958e00fa0c5c18b007d06be0d7803e8327064c01f43018af200fa17ec577007d0bee0d0859080af015c01f42b5856a00fa0a4c1a102910be6488803e8387070c01f41bf837e00fa0e0c1c1007d016602c803e85e7162c01f42eb8b1a00fa0cec1a1033907160e2803e8577068415d42e38ae600fa16fc583007d0abe2c4803e85570aac01f4141828200fa0a3c147007d09ce157803e836f187c1394191896a0642018c0310b522372018c03110be18140db83db0f6900c6018860505be0b8c50d88cc85c717fc01842e18c3a369a018c1b90d4a294401842df91ba0c8c3da42d9800237b20c6c18d007d06ee0dd803e859f02fc3dc406d8762172c036849485730eec3ad856c856303943cf42a988fa125a11ec5590b1208f42e240af87320f3c057423d83da00fa109c58d05621a041098343129502fe18487b703e602fa117c3ab0a2607d407982970e1a1c3c38e87491b8e16c42c985590cb6190c23b8d5683e7199433e823c817f0aa418487b7017e1e8c12c894f045e1eb205fc79f1a0a0c6447e87bb05520c243db80bf03e63212154cd0906121edc17183090f6e0ae412c87a3063223f43dd879f0f6a0aa43cd81f50462090411a8c490b26371c3b587110df20fdc3cc8d61007e180c71287ad010614a215cc3090f6e1e7c4a78cfc85530aa43dd83090f6e096c3328c471a110aa618487b704b60c643d185dd06361ec420c82a8853b1934027424f8a7e00fa053c2a7014d08f63dd823b86321e8a118c79f0c760d4411887a3068e0c6447e87bb098a30e2118c351068e2fca117c467163508a613e87790eee1c443a482f703be08420f9c1f30f6208a42f987b6845307cc3d882278c0200f20f9c3090f6e14ac0f9417988be01f2059c3d3016605e210fc3c70cce31a4738421b971e00fa10ac3cf0c510846221863f06ed082e2bf803e840b17f401e41f3846a336a0f2c665133e00046b84171884a0cca07ac3990c9103ae0fd803d1062181c07584ef007a20c42f8883306fa398c0b8882f0a1e13e407a882082e300f4418837d0af6398c2778171104213fc28a84ab0b5a1f845498a7a82e315ec277803d1062139c192843b0a02134c25783750fc1)))) (q (q (q (ReplayFast.packedGroup 6 0x36419d86270ece12ac2e4833b0652019c2dc84cf0ba60d6206cc07709de005c19d80670c4e2f9203bc04b004a13f41da804904b22cda031c3c3043901267318037809613bc0248063006e13dc27e88cf11ba0c944e9816104e2238c5cf80d8808305846a5845901b100de08280630092012c277833b082e00dc2e4852500ca0f0c1ae804100ee1d9a082c0630096012427788dd0a12233c192833b00cd03fe08a893b058d018e024804b004a13bc63e806304b20ed2031c4ef009231f4012850904b2018a03ec16b0ac604fc0a3830e80c7109442d81390286206a024c06300fa012c06880c5004a03fc02483b481ff012c062806300fa034401285130092214207bc2fd070d0346448851311b9018e02580c500c6005c13840c599da005c448850d119d01f60b185030d52223a031c06300960094277807d0a262244428838d16a901f61da88dd19d62d52031c04b004a13bc2de8017076a0e7c471868100c602ba025c02509de181428a85010a220df4714807d0be203146c1889300961a04031c5a70af606f4195852301b6018a062c0c5064a169c5e540c58c72237a03ec8510ac604340aa405d88ba0062027c2230f85012e28a8d83015e224a012c013005e1404288850b0a2a181417284ef018a18ac012804b1b06071c2d385ad02223332025c02f0a02144431c8e28804b004c03e888b119a0f3c02e8417009601dc027846d00a600941b640c5802600bc28580c50be22342062c013005e1404277816301a2031419d868a818b004c017851501890346714802e816702cc062c5f1112502ce0598bd7079e104420183990a362ea400084e103a902ce5eb83cf0822100c07b844b13c500ce041808b006604d2057c01700ba398a030c19d03b901761cb801700ba115c0ca8367082a02bc28d400b8016005c059806100ba115c231861d07a611041cb847f0192191a030c01300c2056a059c05d08ae118c0058013002e056c1cb806108fe12fc0824061882a17dc304881a80bb005c1cb805d032a0e64731405d802e01841cb805d09be043c2c0864b016604ec26e85e5082a04d40f080d10d7102ce030800b00260f54059807c80bb002c0098017072e0da42b8816f0276017414c40b38016004c00b85f302b501f642d805d1165018600b80610ae2186c0748e6280c3005c03086e7002e0e5c2138195034901861cb801700c2109c0ca837c80eb179c32140618bee2c0a005c45f00c2002c1cb807d09ea26e2030c061020e005c22b8cb7073217d424740618016186403083c512a601d2030c00b002e18640388107072e01841c2833d02f2109c24785f50dcd01861048ac88017117c30c839700160f142d0400b8c3201d41cb8107153201840628169001603fc16e8397020e05a42de898701662eca062c0c5001e08c2062c619072e1afc00b80c5027505a622b84271601058601e883082b700bc4304155879e0ee20a1c0130c0a00bc6724091812e024209bc30107f104ce13980188133000410d4095851e0a6c04a80188027147c41a8a6d00261ff441a8a6b00ff096c299807e8067108400c4013906a026400c81330f7604dc52f88d302e620d43dd800f117a0b9423785f711ca00cc041801309d900ce41a828f001e22f401988e104860b943d588950076144c0cf801381f20d2c0094137906a29b400788bd106a00640b982b5000211bc10d413394d6026400c851f10ca0acc58388fd0c8a32fc6bc82e10b6615d46bd409994ba239404c8d4111ce04cc4328b0702fa1eec00b88e1106a291c04288948267026413e88e5002e238441a824303ea055409984030f7609ec076834b02e2155444a413391ca04cc4698155106a090c17288e7002e23843dd827b011603b40098109026e0ddc0a14133802e23840fa813310690556472801711c207d441a88e702aa234c099c133094e1eea0aac44311ca005c47081f5106a00040aa855f0c861eec157812b094d0556472827b0886005c470883505ca004c14b87090e1623c436287bb106a090c0458a0f1c4a050e44a82af0765004e000801711c220d41a384dd0c26183c29382af0f7613bc009412784b216d204cc51f11ca20d43158a65000202640938b07147a03cc09b821b08921eea09bc835002e238414b870b0d8a36940b6889509361eea093c0010c8e00846d24099813220d2084c0f309d904062b382a10efd006600c87c081d3097c26e40df84a6104407c8228818b0e8c20a80a30671027e4998d03161d02361d5840d069901c61ca84dc8033006424e405b8286139200cc0710032011c4a787ce808f180c01e401980321f6c302867d0cca1f7401787c4803300f4315805b00e218143cc80470f8a00bc00787dd0f9e00641a28100803318143e2802f0fba02343de879904920062023c071008e19c44a7817e808f01c4062809f00e202342fd87cf01d214c421280df008d03a600b87d70fba16643cc87c906720eac2078419123a0f3c23b86b90886256206fc5d50c29027e28c80710bf624943e74071807a027c3cc82590f8a003c3e780df048200641a2834b00e100663cc87c5001e1f3c01e82270fa60064074824b0cca17f43ed40e9811a1ef400b87d701f207d454087c8803300f413e8c8d0032334c332832081bf18143ee802f04b21f12062c3930949023606f808d018a0c6c3ed40c582fe) (ReplayFast.packedGroup 6 0xfe4015846106e603541e883950c32116c1cc812b11ba006c448803b010a2c2c00c86e30192033438f847f067a0fc42018072805b17dc0c4802d000a00942fb802f0026003c0498051048a007c095834b0c0200cc37a8a571862028c44540338bee09140178013003e0094002800f012601440198e24805b001401282e5001623ba012c0f90bee00bc009800500a2091400f81eb025600944dd8083001e024c016846f14ce019c2fb818880cf03e42fb802f002600140288245003e10b438586df0256003c049802d08de023c033866511ba30c40a5889080cf00142fb802f0026003c049802d08de091400f805103d604ac01280f91376020c4c38d97046e0fe41e889e109820cbc627402d8bee09140178013003e0014028801901160422002c5fd000900ae311802c800b1ccc2fb88e3002e237c017800f01260914009801f004a001418a8325112600ac01d851318da103c1d58afc80570c94009834b147a01aa002c5f711c6005c46f800f012609140178013003e00940338443000a00ac449811b06962a12015c005001e0554049400580ce17dc122802f0026007c471801711be07d40b1800f0126009404183e5000a224c1258531147a185407c8c6d09da26ec386807d02421c7427e84d30ab200ac2e28593046a3792002c00f0126110c2fb88e3002e237c01782450026007c012811b0842112c22a8019000a2f0404284ad01ee0c32033c5f711c6003c0fe809280af11840094051801e024c30c800280570bcc17e83f8800717dc05f824500061164012802f0026007c02883791772113403880190cca00aa028c2af017e09140178013003e000c22c83d1004a0b94300806713da233c15a863d003206cc38586c5005a126c445842515f62ea4002874a805b0d2c096400380ae000c1fc82eb08d6190c01681f30b3500b63218019005a01c4028402d8bee091406b8025005e004c332801f0057237463686010e16233c362849b029608aa001c09100ae02942fb83d7003202fc180802f002601c40798245003e18040018017089a169446784ad0876155c44881af0936103c36287450421000e180802f002601c43008245003e150c012800305820b0c015802f002601c43158443088e113c32186650f2e21e446e88cf088a0ae4636801b182a2732015c07b0055000e0178013048a007c1808543004a156c0c7812502621c1c385870d0df62424362871d04c6099424d8181015602c42be84fd005a01b400183630752079a036c87910ce05b4438402b805e004c122801f01e60afc16186310cbe197423b85930056126c20782bc805700bc0098245003e009405881f518da13f401587070e1a1c3c484871d0e9201b418540b191ba23340b6888e814b0c0402b801901ea192432284430bee01ee06b8025005e004c33287b711ba091400f811b03ea180444884a700f6233a048c2ab00be0fe42fb802f018a004a03dc121064a0a2a02fc46b0715015e1bc8343026d00960128051859a004a012c02505220064149827f051e09f40ff805106020bac1fc845d0722015c1eb832318a602c202bc093001e03643db4051924e024c00780d90f6e19943224041872a004a012c27d052200641728bd905260a3c1918119004a1dcc02b80a5133a0f3c020837507e204d4013832d0216001c03d805f0646009413e877300ae0dd446f8051037602440c6815880a3299c4718773024233340a083f31bea105c251889280830a3c1728bd9052604641ea82910862064c4ce8019084203e4221827d064600943b983cf0082234402b80a5048a0344666814107de014406e88de81a303e41e78057038606ec2ac82e303be237c0288cd5112629bc1d58507187d014620c841711c6174444940418032015c1978147070236c41f84025812e1dca00dc02502c2006c46e80d109fa0c94255856300820f4431185ef01fe27842db40418036034446e84fd0ac6010408884b90a261f9a020c1630036034446e84fd09ce158c11681490046055200dc4ef01f60c944e980db095e010437383b70252014400d836481b713bc07d832513a600940b180db08761b64373820b0c460f442f781150292188c1e8801b004601441f885d30bae35ba07dc02509de0e7c255865909c6167406d83cf01f61b9c4e98dbb065e2b9207dc95b0472379206dc369023d03662fa80928143091c0fd40938276181404980a112c226540bd89950126004c050860512c2059419c835109ae117c30985e502ad02863d68017116e04143f781f505ca0284413811d0126004c4ca886b0f2a03e42fe8c6d117635a406c80db0e121c3c30c82af06be129c04588870da61d2432183d70262049450a8443080603ec47f40db820a1fbc0508827002e22dc0498013132a22ec6b480d90c3208ba06cc0131ad2358a050c0930026181406c8093014235a4413812b0c0a2654083870b0dbe036c5ac410785ca209c08e8017116e31b43d641058126004c302841a81b722e400b88b70126004c17287ad03b230c400f40d988361fba062c2dd0605024e5de802e8023022c0498011003101de045819680cf233c1c881b080972efc5af404981b6176201bcc79003100960258037004a01245af4025809601240628163002e177c0938049004a217c284885a8093012401e803700ce012400b86030355019e277804b00ee)) (q (ReplayFast.packedGroup 6 0x187c06686991bad01c613e807910560b641758dd70c3a191c0388435051227a41eb407986fa20ac46780790c36190c32280d105b2005c466837106d21ec404d80fd0146222c04287f304ba05d2051c38317e5026e3d888cf00f2186c32280d101361144445409b9056005c46680a305b101e641580791bae045403e88b308d6192c321817d0bca35144678017013623343d8888b0147021416987f2813f3514467407d8c0620aa03dc61d176101e630e882b0c8611644c14075860e037c10084a080e319143238cbf060201746eb406b87a22c0a026c37d06e20da407e80fb0ae212b421d806b0d020c5c40c804d0c36150c03880ab014a02ca038c02b088601c4077879e80e320842068791103a01c421b879e80e31ddc49187490932124c0608b1e80d70dc41b480fb0ae203f422185430f22207440d8d4d01e60df4256843b104210344fa87790eee1c443a483ad0932124c1d2806b013a02f458f84cd1bf101ae22187770e92124c3b785710c36150c322804900fa027c052404d8d020b62013c3df065e300c6e5400d81de0dfa003c00502c201c405180070bce003432182af06f90036003800505ca088c40c807101ca03ac3bb87490ef21c440fd800f0036179c221839901ba03e45198b5b09260afc0814007844a00140b082e5004e16a40518223103201c407280eb0eea1c743bb87490ef21b543888791103a07ec007801b00ea03b45198b5b07b206cc07880e70582010417b87e105b623ac03586b10eb200340268079088611ac22c84990186001c2e085bf015a150c08b4079800a089411181fb02c20b9401385a91032039407587790e2201d45198759001a0b043c883d901e2039c1a9873f00e22d6c02081b301da1ddc3a486a7001e006c03c833f064e0b2c64e87c680f320841d582a880eb00140b082e5014601c4007801b01ba006404c878c804f028c0028223103201c407280eb0ef21c440fd82e5001e006c05782df00ea02745ad802680eb01c405182df000a088c40c80e501d61de438881fb02c20b94007801b00f201d400c807b08d611645ad80a509bd028e0028223103201c407280eb0ef21c440fd816105ca003c00d8337014616a405780f905e20b1404e822500f20c4405c809701ba326c3c640a384460cdc002881900e2039407587790e2207ec0b082e5001e006c2f685e70b7a07bc6b380cb01260e6411282bf058a0c4402080970166137464d8549109e0bea049c00501ca03ac3bc871103f60a543794071800a0202036c03b00e21af421b4065805e028406e8319004e01645dd82c51032187c084405984fa0b4419b402781ba00bc050860505ca0064031864910322e9c162805901ba006432482e5005e1814031831901f20bd40ef806d038207140c5802706c9018e155834f00c60192036c6490c360be2032c61f00be0734574830109bd018e16f80c880c3003c049405b8156004a015c681005623f40518053815602ca025c3d7050e0582015c68100da13c402582a702fa014c6bf806109e2161401580070012016a015c4b1033200aa030c053009605f4153806d0d020dc44e7811100ca057c2c282d500c1014e29181190096034403680630b02031c20b82e915f6014c19382ec80c7149403684f10d02018a08cc06d015e031c22c829c818f005c731404b80da1a041a48017018e012a031c06300c9031e03680af0d022ba414e4079960a11ac22c8ba703b61912036c06d02c21a04024837c80db17dc03c8015002e05f40688891015e16f40bb80cf0f6d0126057800100da15ec25b80c70a46012203cc0170d0201e4025411581a20334325411189e20c72087c6810b1d036601780d906f9042606d864881b30364255869b0126013e1e8804e81b310a430f881d0f2200bc050811110420ce427f80d90d3616640f7809308b204242e585c5075e0dec2ae8a7f099a09f435041098d36024c017875f0ec624cc49180eb081a2dc423b814e81b300bc088882109fe12e430f882f015e0364206845901d60fac3bc827d01b61c440798e030fc2171c3cf810906da05140874111805e274406c410f897211641e8832f1752134c4f084031756025c039879e808704bc19880431606043c22c836a821f386c017410d81ca024c2f881ef00e620cc2e280dd01b6187c53f410b805e1814172835f06d603241cc4109801e024c09e815315e612bc2678d9b063e0f442704035893e00d2083c20d020b00d413c404586b60d5402283ca810f03bc1bb4035806a021c00d40b18b2602c2081c477002502e605c82b681fb02e423940fb817211d200cc2b5003103de20e8018812f025c00c40df81fa006206ec46f0031036e156801881af0a9400c40d18566006202cc0590031033623880188193193424140c58c9a1202009c65f002502ce32e80128163198400940ab85ae004a052c5a50025028e2718012813b199c00940918cd6004a047c67100250236311801281071894009407d845202ba03dc0df015d01de208828080e703b435d40718a1e0232036c017037901ae151816080cf00041354051849201da00ac0170029009e01386688067005c04e402d8002093a015c5710d69009620980b2803f06e400dc09310ad002e0028d0b017e0016172800f048a024c2fb802f0026007c00280510c3207ac012800b00e20e5401681030aea) (ReplayFast.packedGroup 6 0x2ca013c5f70022029c12b8001001220743c888210f3e206427f80270b320eac00e83cf02ce181c3b787790eee1dd449189330d4e1d2438e89c116da270c2e5855903be00ec3ac80ef023e04e401c88eb02fa061c0654027800200c408181290d02043c04a807b004d01ce06480970f0100260448d330011015638e80228057000406886470c8a01740964023802216640114009801200ac73140458002191c02a86448057022412f8069000203541108399031203a2004ce630112002407d8001079e04f40aa8b9f028603fc0934009811202fc0448009004a02ec2d480910002016c23b8011082213e409e8045088601ac00640258122034401285f7005500260048e628047074c0f685ca8013022407d8001079e04f40aa841708b211ac0668073001217bc0a1802315c902ee07d8089023a025205cc45900e501160b980ed01f604f420b845908d60024022409580021a0407e81e9022e01ec039408b823e1d62044c089010101ce2f185eb02121412008c01100e6022c04a80b902090256039808b04b2054a046c8bb110e04043d6408b80e600444cd803c8113096409a408782f60582015c02b01a501ce0088e6280d70b9c558879e80d3000408d848680ab115c098404984be000407b80d10c8d00be12f803e8057008414f40258002034465f800101a20084323805d1605006606e801901310046008817f0296247a008c3d50022020400080bf02ea00940028107005602440c5802f011a028c061402f8bee00960088081017e00bc0128160805f053c03440258022020405f8025005e046c0928054805f004404080bf004a00040ba814f02ca012441081810fc2206c4178315022a128a012c41100d600040ba8091031a1f84173805303da14442c986070eea1c745a6817102ca2082008c01110f217dc40e401187aa020400080bf02ea0094014802f02b60234015889102c20b9c46e804f002202540958610809f18ac0b6802d01c600ec221808b010d00962fb80248077000406e80d10c91009604080bf0232013c012811b024a00ec02ac4df07a202ec003881a8077048412a8559015e00040ba815702ee0b9404481830252208413e81ed007610dc141876f0ef21dd409186fb12661b9438e81cb01c207e40728150804b02bc000817502ae05dc012811901ea03a43f0881b105e09f4039825101b6035a027c081017e04640a7841100aa048412a85590f2204a409881ed0a2210a4027860710321dbc3ba89330e3a27045b6848a824300040ba87e080ab02fc2088119000205d40b2812100aa1f84410881b0a2a03e40f58a4d12fa016606e8058824302fc0a7802b0fc220840c0882f062a0a0c08ac121022904662fb806b8002046409d822502ba04fc0c8806b068104660a7816d02d61d62040cd4b0101025e08c8097150d030e00080d10185023607d8165029a04dc1e889e101fe02ea034c0010082137422d813100ae02340098373000e09b440d806901a1012604e8048831b00ac417418b812200fa0abc39902ca035411081570313049417441838002206440d82a7011106063f0879f104201b44174103820600c20bfc1050017002c01e417b8f6e001443040b7804a02dc3d341779b0605dc1c74179825621020bbcd83030501561208055033500d62f8807c804f009c01a4049809200d2087c10f0069010e02180348217042c01a407f80fe00d20bac215006905560aa8034825f04bc01a4173873600d20b8c23d006905b61578034807f00fc01a416b870e00d209fc13f006905a61b58034805b00b401a4099813200d202ac0550069034e069803482cf138401a40bb817600d20b2c4e70069008601080348003000401a40d581aa00d2073c0e7077d057e18d803482b3083c01a415782ce00d20a9c4530069053e2558034829b158c01a414b8a3200d20a4cdcb0069051e1b7803480cf019c01a41458d3a00d20a1c28b006905066aa8034827b052c01a413b862600d209ccc3b006904de65c8034826b2cdc01a41338b1e00d2098cb45006904b652a80348253039c5d5412790e600d2092c5750069047e0a28034823b14b401a411b8b0e00d208cc32f0069045e2658034822b134401a411189a600d2084c4ad0069040e297803481fb15ec01a40fb864a00d2076c53500690236046805708aa0f4410c40e7897200d2071c8e302fa097c07140e583ee053203ec02f00f9038e1cc830481bf30a442a870281af2064162881a819b2aa4062c0c50801032e58784450caa125c65682bf01c6034417f403391ba22e434080328193025c3b34075811e01d200bc8e3002e237a063c24d017d030e31585610c8d00d61be80348183176c03d80a5160502f606b864e806b00d40b040b983ca006a01ac601006901be47e85a905be027403d864300de11ac059c04d160502b6001879e80df0064322864700ba01ba051c7f911ba05840428890813f08c43dc409b8bea006a03ec10510c101d6099825900e900d601a88d10bfa20aa01ac82b006a216c00287b0806b00d433e809e806b351401a88cf04ba01f44a788b280e32fcc1fd805a806b0df43f9882b0f6209240388aa3006a0b944678017119a07b45f9807d116610944458b0b00f300443664071905605f403c830105d6375c5748982806b0df4467801704fa01e4172882b00e2012c103829b006a))) (q (q (ReplayFast.packedGroup 5 0x5c52680591c05005e004807d015e104400280eb0ef21c44129860500322d6c40c8063009a11ac00b4021801208ec00e8013015e007c07e85bd0206002411d807d0822001407587790e220084129800700020f3c032816716b6206406c814901160442010c00900fa094c002801900862d6c40c401f80120a1403e401d801200d200bc45909bd004e0048833000a218a006c009104200144284009801a004c0478b5504b2007c004894f002e000469187b8802f0034009808f00e1002600f80090042007400b800d0026023c0ac803d0c0a0b9412c8023129e012c167812b0492180c0bc8079117500260068013011e0024014889280430034009808f02b21fec00080d10c8e008465f805d0e6d007e102800c802f00341028016803b00340098074802f1814172801719d600aa009c00d00260e4c0c24013801a00f42fe82cf0026007c0168027001a00f4004801d0c060214046815f0fdd0076006803d0bfa007402388ba803b004400e800d007a000433e80d10c8a191c0108cbf0ab2017463b876b0dca057c0bc87368027009c006803d0026266a016c011003e009c006803d00120b943d38793110e00b42fd8893071a01fc35487e90052014437880550de900a6000800901a200a2016c00d001200f400985fd112500a63238021197e01740d4401f804e003401e8603003d009e008800d00120ce412c8c0f079e106449280c5019a10e406f8144802719f401f400d8012004c4488161001a1edc014827111c602bc0178049010a2372012c2bf0161005641980af105d004e0068013001a386c731841507320f3c5d482ed07d9004e0248e1a801b009c004800d1122058400a87b70026062c01280850051004e6a4800d8022005470d80010122014c2c980ab002611dc01384f9001202dc01280bf01de00b40358607001a1ddc3ba84430e921c743218c6502e21fa2016c011017e03bc000809100a6164c055801308ee062c27c8009016a029c13e802d018e1a5a016c01109f220743c8882110320eac63287410e8e1bec38e81e30b86172c2b4855d03e2068c0548268804700440558022804f005400480810002024401681611122237407e86450052009c05f402d8102005404880010b52043c029805b014a10bc2fb810f160611ac4ea4023810602f200ace191cc60204000800900461edc0b08891005209240b180270066005402781ad0146059c06e8072804f0344067817c804717dc0088009016e0204013856500d6181c3ba871d0ede00043c888210f3e1f8401885bd0b3201b4011847902e20c540be802d022e017c05c40318002039c094882f01a21a0408781e900f6) (ReplayFast.packedGroup 4 0x4c0038309003a005c00780050126077c0f581ef0fc216a40948103013a002423580c0800f006c0098017003a000c00780dd001216a405f801103de13e40028007082203e407587790e2201dc6b382f5103209f415f803700cd002604e81328007002400780030036004c020806902da05ba001c0090032007400b80f30036004c000816d000602b415880eb000e1de438880210046003400f87e1036625b413e83d9057e017c04c81b708b2064c26f401f825e007a011c017056203cc07587770e921de43888791001e29bc1d5844302d20f6440c80f105e20e9c16082770e760aa200fc0fb003d008600b8001015a001c001816d003a003c2d4806f013a1f840998bb9025e051c0a08148803f03b408840198032006c009c0130f71007600480170016021a00dc017001609c200bc009020a044a007c0090476005c007801b001201f42d4801f03de024a00dc009002e01f42d48009002208ec00f807d00c2001400b82b101d61dbc4998b811032042c70d400f8012004403e801b002e08ec2d4859909f2007c007800504a60ac4303876f0eea24cc38e8b81021a206200dc00900fa026c00480191c3601f200bc009002e006c00485f500f9005e0048011047601f400e8013015e03f4208801f000a03e412980eb0ef21c4401087e10a02)) (q (ReplayFast.packedGroup 1 0x1c001801d002e003c04f8013000a00040208045056203ac00a84dd04fa1de43ba84f903de156409887110e3a0bbc2e280570049001e001801d0036) (ReplayFast.packedGroup 0 0x5c00e80a1002e002c731801b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456849 : (runProg 6 (evenMask 217) (s2456849,get4 s2456849 0) p2456849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h64 h75 h90 h91 h107
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2456849 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4001,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1210,(R (R u107 Z2217 107) u123 123),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z386,Z4102,Z386,Z386⟩,Z1502,Z2411,Z3305⟩,⟨Z800,Z1654,Z2656,Z3596⟩,⟨Z1023,(R u101 Z1933 101),Z2793,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1232,Z2260,(R u121 Z3142 121)⟩,⟨⟨(R Z570 u11 11),Z4124,(R Z570 u11 11),(R Z570 u11 11)⟩,Z1520,Z2482,Z3331⟩,⟨Z864,Z1750,Z2679,Z3660⟩,⟨Z1076,(R u101 (R u71 Z2000 71) 101),Z2824,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,Z1394,Z2325,Z3204⟩,⟨⟨Z675,Z4148,Z675,Z675⟩,Z1555,Z2573,Z3432⟩,⟨Z902,Z1825,Z2698,Z3758⟩,⟨Z1126,Z2054,Z2875,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4076,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,Z2367,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z720 7),Z4164,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u91 Z1597 91),Z2623,Z3512⟩,⟨(R Z966 u67 67),(R u37 (R Z1888 u5 5) 37),Z2765,Z3827⟩,⟨Z1183,Z2150,Z2911,(R Z3981 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1217,Z2238,Z3095⟩,⟨⟨Z451,Z4107,Z451,Z451⟩,Z1506,Z2435,Z3309⟩,⟨(R (R Z807 u76 76) u79 79),(R u37 (R u1 Z1666 1) 37),Z2660,Z3615⟩,⟨(R Z1046 u5 5),(R u101 Z1938 101),Z2797,Z3883⟩⟩,⟨⟨⟨Z87,(R Z4027 u90 90),Z87,Z87⟩,Z1305,Z2276,(R u121 Z3150 121)⟩,⟨⟨Z602,Z4128,Z602,Z602⟩,Z1534,Z2487,Z3341⟩,⟨Z871,Z1754,Z2683,Z3666⟩,⟨Z1098,Z2025,Z2839,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4062,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1408,Z2340,(R Z3209 u122 122)⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,Z1563,Z2583,Z3437⟩,⟨(R Z911 u90 90),Z1842,(R u101 Z2729 101),Z3762⟩,⟨(R u7 Z1139 7),Z2059,(R Z2883 u64 64),Z3968⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4080,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1472 u25 25) u61 61),Z2371,Z3293⟩,⟨Z764,Z1608,(R Z2642 u123 123),Z3528⟩,⟨Z992,(R u101 Z1892 101),Z2769,Z3831⟩,⟨Z1191,Z2161,(R u121 Z2942 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1222,Z2242,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,Z1512,Z2457,Z3318⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),Z2665,Z3619⟩,⟨Z1056,Z1957,Z2802,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4031 u90 90),Z141,Z141⟩,(R u91 Z1369 91),(R u101 Z2307 101),Z3187⟩,⟨⟨Z635,Z4133,Z635,Z635⟩,Z1541,(R u121 Z2525 121),Z3373⟩,⟨Z878,Z1760,Z2687,Z3696⟩,⟨Z1106,Z2031,Z2850,(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z285,Z4067,Z285,Z285⟩,Z1412,Z2345,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z690,Z4156,Z690,Z690⟩,Z1581,(R Z2592 u122 122),Z3446⟩,⟨(R Z943 u27 27),Z1847,(R u101 Z2740 101),Z3787⟩,⟨(R u71 Z1165 71),(R u121 Z2096 121),Z2887,Z3973⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1494,Z2375,Z3297⟩,⟨Z772,(R Z1629 u64 64),Z2648,Z3563⟩,⟨Z1014,(R u101 Z1901 101),Z2781,Z3860⟩,⟨Z1198,(R Z2168 u122 122),(R u58 (R u57 Z2947 57) 58),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4018 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1226,(R u107 Z2252 107),(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z487 u73 73) u76 76) u90 90),Z4115,(R (R (R Z487 u73 73) u76 76) u90 90),(R (R (R Z487 u73 73) u76 76) u90 90)⟩,Z1516,(R Z2461 u64 64),Z3324⟩,⟨(R u65 Z849 65),Z1724,Z2675,Z3652⟩,⟨(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),Z2811,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z159,Z4052,Z159,Z159⟩,(R u91 Z1378 91),(R u101 Z2316 101),Z3194⟩,⟨⟨Z652,Z4137,Z652,Z652⟩,(R Z1548 u90 90),Z2541,Z3385⟩,⟨Z890,(R Z1787 u43 43),Z2691,Z3746⟩,⟨Z1120,Z2050,Z2857,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,(R u91 Z1427 91),Z2361,Z3246⟩,⟨⟨Z702,Z4160,Z702,Z702⟩,Z1588,(R (R Z2616 u49 49) u59 59),Z3501⟩,⟨Z950,Z1867,Z2753,Z3805⟩,⟨(R u71 Z1174 71),(R u58 Z2136 58),Z2906,Z3977⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4097,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1498,Z2385,Z3301⟩,⟨Z777,Z1633,Z2652,Z3570⟩,⟨Z1019,(R u37 Z1907 37),Z2788,Z3864⟩,⟨Z1202,(R u107 (R u75 Z2200 75) 107),(R u58 (R u57 Z2951 57) 58),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1212,Z2223,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z440,Z4103,Z440,Z440⟩,Z1503,(R u107 Z2414 107),Z3306⟩,⟨Z804,Z1655,Z2657,Z3599⟩,⟨Z1025,(R u101 Z1934 101),Z2794,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2261,(R u121 Z3143 121)⟩,⟨⟨(R Z571 u11 11),Z4125,(R Z571 u11 11),(R Z571 u11 11)⟩,Z1525,Z2484,Z3333⟩,⟨Z865,Z1751,Z2680,Z3661⟩,⟨Z1080,Z2011,Z2833,(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z183,Z4059,Z183,Z183⟩,Z1405,Z2329,(R Z3205 u122 122)⟩,⟨⟨Z676,Z4149,Z676,Z676⟩,Z1556,Z2574,Z3433⟩,⟨Z903,Z1831,Z2700,Z3759⟩,⟨Z1127,Z2056,(R Z2880 u64 64),Z3964⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4077,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1469 u25 25) u61 61),Z2368,(R Z3263 u123 123)⟩,⟨⟨Z758,Z4165,Z758,Z758⟩,(R Z1603 u79 79),Z2626,Z3514⟩,⟨Z970,(R u101 Z1889 101),Z2766,Z3828⟩,⟨Z1186,Z2154,(R u121 Z2939 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4008,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1219,Z2239,Z3096⟩,⟨⟨Z452,Z4108,Z452,Z452⟩,Z1507,Z2437,Z3311⟩,⟨(R (R Z809 u76 76) u79 79),(R u37 (R u1 Z1672 1) 37),Z2662,Z3616⟩,⟨Z1050,(R u101 Z1939 101),Z2798,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4028 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u58 Z1306 58),(R u37 Z2278 37),Z3158⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,Z1535,(R u121 Z2516 121),Z3351⟩,⟨Z875,Z1755,Z2684,Z3670⟩,⟨Z1102,Z2028,Z2841,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4063,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1409,Z2341,(R Z3210 u122 122)⟩,⟨⟨Z682,Z4153,Z682,Z682⟩,Z1568,(R Z2588 u122 122),Z3439⟩,⟨(R Z914 u90 90),Z1843,(R u101 Z2732 101),Z3763⟩,⟨(R u7 Z1145 7),Z2061,(R Z2884 u64 64),Z3969⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4085,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1473 u25 25) u61 61),Z2372,Z3294⟩,⟨Z768,Z1611,(R Z2644 u123 123),Z3539⟩,⟨Z995,(R u101 Z1896 101),Z2771,Z3832⟩,⟨Z1193,(R Z2164 u122 122),(R u121 Z2943 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4014,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1223,Z2243,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z456,Z4112,Z456,Z456⟩,Z1513,(R Z2458 u64 64),Z3319⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),Z2666,Z3620⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),Z2806,Z3915⟩⟩,⟨⟨⟨Z155,(R Z4032 u90 90),Z155,Z155⟩,(R u91 (R u75 Z1370 75) 91),(R u101 Z2310 101),Z3188⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4134,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1542,(R u121 Z2529 121),Z3375⟩,⟨Z879,Z1761,Z2688,Z3708⟩,⟨Z1107,Z2033,Z2853,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,Z1413,Z2354,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z695,Z4157,Z695,Z695⟩,Z1583,(R Z2593 u122 122),Z3452⟩,⟨(R u91 Z945 91),Z1861,(R u101 Z2742 101),Z3789⟩,⟨(R u71 Z1167 71),(R u121 (R u107 Z2102 107) 121),Z2888,Z3974⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4092,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1495,Z2377,Z3298⟩,⟨Z774,(R Z1630 u64 64),Z2649,Z3564⟩,⟨Z1016,(R u101 (R Z1904 u69 69) 101),Z2783,Z3861⟩,⟨Z1199,(R Z2169 u122 122),(R u58 (R u57 Z2948 57) 58),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4019 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1227,(R u107 Z2254 107),(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),Z4119,(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,Z1517,Z2462,Z3325⟩,⟨(R u65 Z853 65),Z1726,Z2676,Z3654⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2813,(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z161,Z4053,Z161,Z161⟩,(R u91 (R u75 Z1381 75) 91),(R u101 Z2317 101),Z3198⟩,⟨⟨Z664,Z4138,Z664,Z664⟩,(R Z1551 u90 90),Z2560,Z3386⟩,⟨Z891,(R u107 Z1799 107),Z2693,Z3754⟩,⟨Z1123,Z2051,Z2858,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4073,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1429 91),Z2362,(R Z3258 u123 123)⟩,⟨⟨Z703,Z4161,Z703,Z703⟩,(R u91 Z1590 91),(R (R Z2618 u49 49) u59 59),Z3508⟩,⟨(R u91 Z952 91),Z1868,Z2754,Z3810⟩,⟨(R u71 Z1175 71),(R Z2139 u41 41),Z2907,Z3978⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4098,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1499,Z2392,Z3302⟩,⟨Z778,Z1643,Z2653,Z3589⟩,⟨Z1020,(R u37 Z1908 37),Z2790,Z3866⟩,⟨Z1203,(R u107 (R u75 Z2203 75) 107),(R u58 (R u57 Z2952 57) 58),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1213,Z2234,Z3052⟩,⟨⟨Z443,Z4104,Z443,Z443⟩,Z1504,(R u107 Z2420 107),Z3307⟩,⟨(R (R Z805 u76 76) u79 79),Z1657,Z2658,Z3613⟩,⟨Z1028,(R u101 Z1936 101),Z2795,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 (R u91 Z1276 91) 121),Z2263,(R u121 Z3144 121)⟩,⟨⟨Z572,Z4126,Z572,Z572⟩,Z1529,Z2485,Z3335⟩,⟨Z866,Z1752,Z2681,Z3663⟩,⟨Z1087,Z2022,Z2834,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,Z1406,Z2330,(R Z3206 u122 122)⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,Z1557,Z2579,Z3434⟩,⟨Z906,Z1839,(R u37 Z2716 37),Z3760⟩,⟨Z1128,Z2057,(R Z2881 u64 64),Z3965⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4078,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R (R Z1470 u25 25) u61 61),Z2369,Z3291⟩,⟨⟨Z759,Z4166,Z759,Z759⟩,Z1606,Z2632,Z3515⟩,⟨Z986,(R u101 Z1890 101),Z2767,Z3829⟩,⟨Z1187,Z2156,(R u121 Z2940 121),Z3984⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,Z1220,Z2240,Z3097⟩,⟨⟨Z453,Z4109,Z453,Z453⟩,Z1508,Z2440,Z3314⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2663,Z3617⟩,⟨Z1051,(R u101 Z1940 101),Z2799,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4029 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u58 Z1307 58),(R (R Z2299 u41 41) u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z609,Z4130,Z609,Z609⟩,Z1536,(R u121 Z2519 121),Z3359⟩,⟨Z876,Z1756,Z2685,Z3689⟩,⟨Z1103,Z2029,Z2843,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4064,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1410,Z2342,Z3211⟩,⟨⟨Z684,Z4154,Z684,Z684⟩,Z1569,(R Z2589 u122 122),Z3443⟩,⟨Z917,Z1844,(R u101 Z2736 101),Z3764⟩,⟨Z1151,Z2062,(R Z2885 u64 64),Z3970⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1474,Z2373,Z3295⟩,⟨Z770,Z1627,(R Z2645 u123 123),Z3545⟩,⟨Z996,(R u101 Z1898 101),Z2778,Z3854⟩,⟨Z1195,(R Z2166 u122 122),(R u121 Z2944 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4015,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1224,(R u107 Z2250 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,Z1514,(R Z2459 u64 64),Z3321⟩,⟨(R u65 Z845 65),Z1712,Z2667,Z3635⟩,⟨Z1064,(R u37 (R u7 Z1971 7) 37),Z2807,Z3921⟩⟩,⟨⟨⟨Z156,(R Z4033 u90 90),Z156,Z156⟩,(R u91 (R u75 Z1373 75) 91),(R u101 Z2311 101),Z3192⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4135,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1546,(R u121 Z2532 121),Z3382⟩,⟨Z881,Z1762,Z2689,Z3715⟩,⟨Z1109,Z2034,Z2855,(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z289,Z4069,Z289,Z289⟩,Z1414,Z2356,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z697,Z4158,Z697,Z697⟩,(R u91 Z1584 91),Z2594,Z3458⟩,⟨Z947,Z1865,(R u101 Z2745 101),Z3792⟩,⟨(R u71 Z1169 71),Z2117,Z2894,Z3975⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4094,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1496,Z2379,Z3299⟩,⟨Z775,(R Z1631 u64 64),Z2650,Z3568⟩,⟨Z1017,Z1905,Z2784,Z3862⟩,⟨Z1200,(R u107 Z2197 107),(R u58 (R u57 Z2949 57) 58),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4020 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1228,(R u107 Z2255 107),(R u121 Z3137 121)⟩,⟨⟨Z563,Z4120,Z563,Z563⟩,Z1518,Z2464,Z3327⟩,⟨(R u65 Z856 65),Z1735,Z2677,Z3656⟩,⟨(R Z1074 u69 69),(R u101 (R u71 Z1997 71) 101),Z2815,(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,(R u91 (R u75 Z1384 75) 91),(R u101 Z2320 101),Z3199⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,(R Z1552 u90 90),Z2568,Z3388⟩,⟨Z894,(R Z1814 u67 67),Z2694,Z3756⟩,⟨Z1124,Z2052,Z2859,Z3960⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1438,Z2365,(R Z3259 u123 123)⟩,⟨⟨Z704,Z4162,Z704,Z704⟩,(R u91 Z1592 91),(R Z2619 u59 59),Z3509⟩,⟨(R u91 Z958 91),Z1869,Z2757,Z3823⟩,⟨Z1177,Z2145,Z2909,Z3979⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4099,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1500,(R Z2408 u43 43),Z3303⟩,⟨Z798,Z1648,Z2654,Z3591⟩,⟨Z1021,(R u37 Z1912 37),Z2791,Z3868⟩,⟨Z1205,(R u107 (R u75 Z2205 75) 107),(R u58 (R u57 Z2953 57) 58),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1215,Z2236,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z444,Z4105,Z444,Z444⟩,Z1505,(R Z2432 u79 79),Z3308⟩,⟨(R (R Z806 u76 76) u79 79),Z1658,Z2659,Z3614⟩,⟨Z1032,(R u101 Z1937 101),Z2796,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4025 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1279 121),Z2266,(R u121 Z3149 121)⟩,⟨⟨Z599,Z4127,Z599,Z599⟩,Z1530,Z2486,Z3339⟩,⟨Z868,Z1753,Z2682,Z3665⟩,⟨Z1097,Z2023,Z2837,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4061,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1407,Z2333,(R Z3207 u122 122)⟩,⟨⟨Z679,Z4151,Z679,Z679⟩,Z1562,Z2580,Z3436⟩,⟨Z909,Z1841,(R (R Z2722 u49 49) u61 61),Z3761⟩,⟨(R u7 Z1135 7),Z2058,Z2882,Z3967⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,(R Z1471 u61 61),Z2370,Z3292⟩,⟨⟨Z761,Z4167,Z761,Z761⟩,Z1607,(R Z2641 u123 123),Z3524⟩,⟨Z991,(R u101 Z1891 101),Z2768,Z3830⟩,⟨Z1189,Z2158,(R u121 Z2941 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1221,Z2241,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z454,Z4110,Z454,Z454⟩,Z1511,(R Z2456 u64 64),Z3315⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),Z2664,Z3618⟩,⟨Z1054,(R u101 Z1941 101),Z2800,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4030 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1309 u25 25),(R u101 Z2304 101),Z3186⟩,⟨⟨(R Z621 u5 5),Z4131,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1540,(R u121 Z2523 121),Z3372⟩,⟨Z877,Z1758,Z2686,Z3690⟩,⟨Z1104,Z2030,Z2847,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,Z1411,Z2344,Z3231⟩,⟨⟨Z687,Z4155,Z687,Z687⟩,(R u91 Z1580 91),(R Z2591 u122 122),Z3445⟩,⟨Z924,Z1845,(R u101 Z2738 101),Z3784⟩,⟨(R u71 Z1163 71),(R u121 (R u107 Z2093 107) 121),Z2886,Z3971⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4090,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1476,Z2374,Z3296⟩,⟨Z771,(R Z1628 u64 64),Z2647,Z3550⟩,⟨Z1000,(R u101 Z1899 101),Z2780,Z3858⟩,⟨Z1197,(R Z2167 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1225,(R u107 Z2251 107),(R Z3103 u123 123)⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,Z1515,(R Z2460 u64 64),Z3322⟩,⟨(R u65 Z847 65),Z1723,Z2674,Z3651⟩,⟨Z1067,(R u37 (R u7 Z1973 7) 37),Z2808,Z3933⟩⟩,⟨⟨⟨Z158,Z4050,Z158,Z158⟩,(R u91 (R u75 Z1375 75) 91),(R u101 Z2313 101),Z3193⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4136,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R Z1547 u90 90),Z2537,Z3384⟩,⟨Z882,Z1765,Z2690,Z3733⟩,⟨Z1111,Z2049,Z2856,(R Z3957 u76 76)⟩⟩,⟨⟨⟨Z290,Z4070,Z290,Z290⟩,(R u91 Z1425 91),Z2358,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z701,Z4159,Z701,Z701⟩,(R u91 Z1586 91),(R (R Z2615 u49 49) u59 59),Z3491⟩,⟨(R u91 Z948 91),Z1866,Z2748,Z3803⟩,⟨(R u71 Z1171 71),Z2135,Z2899,Z3976⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4096,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1497,Z2382,Z3300⟩,⟨Z776,(R Z1632 u64 64),Z2651,Z3569⟩,⟨Z1018,(R u37 Z1906 37),Z2786,Z3863⟩,⟨Z1201,(R u107 Z2198 107),(R u58 (R u57 Z2950 57) 58),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4021 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1231,(R u107 Z2257 107),(R u121 Z3138 121)⟩,⟨⟨(R Z569 u11 11),Z4121,(R Z569 u11 11),(R Z569 u11 11)⟩,Z1519,Z2475,Z3328⟩,⟨Z859,Z1749,Z2678,Z3658⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z2821,(R (R Z3942 u76 76) u90 90)⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,(R (R u91 Z1389 91) u123 123),(R u101 Z2322 101),Z3200⟩,⟨⟨Z674,Z4147,Z674,Z674⟩,Z1553,Z2570,Z3390⟩,⟨Z897,Z1818,Z2696,Z3757⟩,⟨Z1125,Z2053,Z2869,Z3961⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4075,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1446 u76 76) u90 90),Z2366,(R Z3260 u123 123)⟩,⟨⟨(R u7 Z719 7),Z4163,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1594,Z2621,Z3510⟩,⟨(R u91 Z961 91),Z1870,Z2764,Z3826⟩,⟨Z1182,Z2148,Z2910,Z3980⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4100,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1501,(R u107 Z2409 107),Z3304⟩,⟨Z799,Z1653,Z2655,Z3595⟩,⟨Z1022,(R u101 Z1932 101),Z2792,Z3874⟩,⟨Z1209,(R u107 (R u75 Z2214 75) 107),(R u58 (R u57 Z2954 57) 58),(R Z3999 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456849 ok2456849)
