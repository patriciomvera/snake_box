import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 286725) (lf 286725)) (lf 2886000675) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 24740957921293) (lf 109962706092076) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 12544200349672429617172) (lf 140754468831452)) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (lf 97318323159184) (lf 9150593986187708924056) (lf 3457321)) (node (lf 32437539397651) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3440993))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 876635) (lf 139104127393965)) (node (node (lf 1187975) (lf 13893009460) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 122060287959238) (lf 3252619)) (node (node (lf 30238247673875) (lf 14362992726) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 51132995575837) (lf 3506487)) (node (lf 121506572181645) (lf 105015844192414) (lf 61029942616103) (lf 3457393))) (node (node (node (lf 73735) (lf 13087506460) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 5167947789) (lf 1657385143260479568)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488437388) (lf 66526426882073) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 138552693194836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282290327) (lf 139103053717661) (lf 3178821)) (node (lf 14966595743) (lf 55531042054213) (lf 8121032807) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 13087604776) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 1958095) (lf 206716307046488)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 3288719405) (lf 136903762043081) (lf 3473689)) (node (lf 101715094462601) (lf 172627352576042) (lf 1008928926708908190) (lf 3391829)) (node (lf 6509830169) (lf 8412670170696942895236) (lf 128108608659657) (lf 12080701492)))) (node (node (node (node (lf 1106053) (lf 16643981319) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 119310502125705) (lf 8389501029)) (node (node (lf 86321394720901) (lf 117659287601196) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 121510330671253) (lf 1153060608667254972)) (node (node (lf 99516071190661) (lf 13422420040) (lf 99516071190661) (lf 99516071190661)) (lf 1482899) (lf 1558297154291458074) (lf 3244331)) (node (lf 120409073885339) (lf 103916399599773) (lf 1876069) (lf 3539297))) (node (node (node (lf 78582687194285503361908741) (lf 117657945423896) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499043) (lf 1794253) (lf 909415)) (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 24741897609229) (lf 999917878962077846) (lf 3318163)) (node (node (lf 47832447000599) (lf 15302516836) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447589) (lf 123709890977949) (lf 3506491)) (node (lf 8117414157133615939724) (lf 21475328032) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 14832738501) (lf 1657384043480219696)) (node (node (lf 11879456909) (lf 138550679928886) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 48933972287513) (lf 3260687)) (node (node (lf 18143619768329) (lf 136353804124246) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297269) (lf 9298167940976811278492) (lf 3375433)) (node (lf 8191210140627843104918) (lf 97926681079912863791333380) (lf 66527500754985) (lf 3473791))) (node (node (node (lf 92918464454789) (lf 116559507521576) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 6510223437) (lf 136904835801273)) (node (node (lf 15944596496389) (lf 1597519) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 136904298930389) (lf 3244315)) (node (lf 119307280490633) (lf 1548349) (lf 53332689952801) (lf 3539287)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 128108608430249) (lf 1105987)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 8560226109437932765320) (lf 8389500973)) (node (node (lf 918820095555379332) (lf 136350985551916) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 120960574849172) (lf 25636487262)) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (lf 1532067) (lf 122060556427418) (lf 3375405)) (node (lf 1286173) (lf 139100905971885) (lf 128108474179749) (lf 3457383))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 1794243) (lf 7449960495)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 90673421238059478307602444) (lf 48934106603593) (lf 3416479)) (node (node (lf 84023517546408279781031942) (lf 16644694136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 123709890928845) (lf 3350935)) (node (lf 2214846491) (lf 1597507) (lf 130857454854310) (lf 3473785))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 1695823) (lf 991285)) (node (node (lf 14027071633) (lf 12482895930) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 66526963769369) (lf 3490065)) (node (node (lf 48930482233353) (lf 136354475212896) (lf 48930482233353) (lf 48930482233353)) (lf 101716973658265) (lf 6510338135) (lf 3490121)) (node (lf 6509830175) (lf 125908377215173) (lf 7047258153) (lf 10201653272))) (node (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 53331750363153) (lf 136904768684216)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 3288670225) (lf 136903762026649) (lf 3178785)) (node (lf 6789122479188201341064) (lf 8389107771) (lf 12986944728738332016672) (lf 3277149)) (node (lf 725166411895472272) (lf 7896134315035445444742) (lf 136904835670185) (lf 1695751)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 647245) (lf 139104127639725)) (node (node (lf 647185) (lf 12080144436) (lf 647185) (lf 647185)) (lf 58827831861283) (lf 1540282755513507910) (lf 17249009888)) (node (node (lf 7822122132367603810436) (lf 138551887888456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 51133398294557) (lf 3359031)) (node (lf 51129237020685) (lf 1135011022429913244) (lf 127558718357668) (lf 3457387))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 1679437) (lf 7449747505)) (node (node (lf 5435957261) (lf 12214460470) (lf 5435957261) (lf 5435957261)) (lf 6936768500368374268044) (lf 66526963769431) (lf 3547567)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 170427993604118) (lf 123709890863261) (lf 3473729)) (node (lf 6375596059) (lf 1630403) (lf 130857387475110) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 909391) (lf 827477)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 136903762043093) (lf 3293463)) (node (node (lf 10330573015638421438472) (lf 138553766936676) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 833265998702641304) (lf 6376054815) (lf 3260747)) (node (lf 53328528777233) (lf 125908377182341) (lf 8121032745) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 100067101294636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929636) (lf 1008921229322190992) (lf 141304224653533)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 9150593986187843240136) (lf 3309863)) (node (lf 7969822190145161576584) (lf 8389107765) (lf 141302345474209) (lf 3318163)) (node (lf 1008894837687255184) (lf 57729796874311) (lf 1630363545496281130) (lf 14228185172))))) (node (node (node (node (node (lf 548883) (lf 15301640199) (lf 548883) (lf 548883)) (lf 11208532131) (lf 99135754527527676485861384) (lf 7315742821)) (node (node (lf 24740957888517) (lf 11543371820) (lf 24740957888517) (lf 24740957888517)) (lf 101716168319113) (lf 121510599237829) (lf 140754468831420)) (node (node (lf 86321931657349) (lf 16644595832) (lf 86321931657349) (lf 86321931657349)) (lf 1499317) (lf 1794139) (lf 3506473)) (node (lf 50031738724379) (lf 103916399665325) (lf 9445746397716005126304) (lf 3473761))) (node (node (node (lf 4630585349) (lf 10201194520) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 1302673) (lf 116560312827956) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 999917878962077846) (lf 3260675)) (node (node (lf 47830433718291) (lf 15033172047) (lf 47830433718291) (lf 47830433718291)) (lf 12685058213) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 6936696433977169445004) (lf 105015844126878) (lf 57731273252903) (lf 3482023))) (node (node (node (lf 188423) (lf 109961632350236) (lf 188423) (lf 188423)) (lf 6641602578041397330052) (lf 14027432133) (lf 1657385143260479536)) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 53332287332425) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 139103053652125) (lf 3211591)) (node (lf 10671579287) (lf 46734143692805) (lf 7047274569) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 1712209) (lf 141303956185305)) (node (node (lf 15944596496403) (lf 13422362691) (lf 15944596496403) (lf 15944596496403)) (lf 3288719401) (lf 119311441666201) (lf 3490073)) (node (lf 119307280507017) (lf 172627352576026) (lf 1843297) (lf 3359063)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 128108608659625) (lf 12214255623)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 128107668906121) (lf 7315693645)) (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 120960776315076) (lf 25636487262)) (node (node (lf 117108257235077) (lf 13893173320) (lf 117108257235077) (lf 117108257235077)) (lf 1532087) (lf 14967087323) (lf 3260715)) (node (lf 120409073868947) (lf 139100906021037) (lf 59930162274341) (lf 3391845))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 125905692565667) (lf 1925325) (lf 7449927727)) (node (node (lf 1433735) (lf 126455917625396) (lf 1433735) (lf 1433735)) (lf 33538393350181) (lf 122060220711062) (lf 3326211)) (node (node (lf 47832446984211) (lf 15435874383) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447573) (lf 139103053766869) (lf 3522875)) (node (lf 8117414155484147122316) (lf 175925887369248) (lf 13208364209916567142438) (lf 3375481))) (node (node (node (lf 1237127) (lf 117658213859356) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 15906480325) (lf 1024121)) (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 66526426865689) (lf 3293455)) (node (node (lf 48930482233367) (lf 138552827412566) (lf 48930482233367) (lf 48930482233367)) (lf 101717107875993) (lf 1826911) (lf 3408201)) (node (lf 1318945) (lf 117111747322053) (lf 57731273269289) (lf 3506559))) (node (node (node (lf 92919001325701) (lf 117659019165736) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 53331750395921) (lf 140754200363224)) (node (node (lf 29139004497941) (lf 1695939) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 123709622493337) (lf 3277083)) (node (lf 119309428007061) (lf 4094124085) (lf 12986944728738600517712) (lf 3359067)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 136904835899593) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 8560262138234951729288) (lf 7315497005)) (node (node (lf 918828891648401540) (lf 138550008840236) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 990910679573102740) (lf 141304224751841)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 1532051) (lf 1810525) (lf 3391789)) (node (lf 18143888236565) (lf 139100905971869) (lf 130307497435301) (lf 3506535))) (node (node (node (lf 10000375941) (lf 138548666662936) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 1925315) (lf 7449927727)) (node (node (lf 927837191354318982) (lf 12214362166) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 66526426882133) (lf 3449251)) (node (node (lf 100615582834835) (lf 16912449615) (lf 100615582834835) (lf 100615582834835)) (lf 20804198438) (lf 139103322218709) (lf 3375425)) (node (lf 2214846487) (lf 565315) (lf 1071984270166769830) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 663631) (lf 1024101)) (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 66526426767385) (lf 3211543)) (node (node (lf 10330573015638421454868) (lf 138553498501216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 136901614280873) (lf 53332690001951) (lf 3162443)) (node (lf 2214830105) (lf 117111478853765) (lf 66527500738601) (lf 10469212167))) (node (node (node (lf 110511187435657) (lf 136350717116456) (lf 110511187435657) (lf 110511187435657)) (lf 57727649128487) (lf 5436416017) (lf 1153058409375531192)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 401449) (lf 136904298930377) (lf 3211559)) (node (lf 7969714099905612644488) (lf 33539064438813) (lf 12986944727638820388896) (lf 3211615)) (node (lf 1008894837821505688) (lf 8486430125394151096454) (lf 1925227) (lf 1105999)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 745549) (lf 139104127590605)) (node (node (lf 647199) (lf 13087703092) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 1540282755513507862) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 14227767375) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 53332555767885) (lf 3408183)) (node (lf 85837127663781805736230924) (lf 1135011022429847708) (lf 129757741613220) (lf 3285391))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 5436448837) (lf 7315726417)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486564) (lf 53332287348761) (lf 3383707)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (lf 12416639143) (lf 139103322218653) (lf 3506497)) (node (lf 6375596055) (lf 1613893) (lf 1908841) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 100066832859176) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707747) (lf 1712335) (lf 827445)) (node (node (lf 1220755) (lf 125356808634426) (lf 1220755) (lf 1220755)) (lf 16040583343) (lf 119311441764505) (lf 3326231)) (node (node (lf 88520954929301) (lf 136354877866086) (lf 88520954929301) (lf 88520954929301)) (lf 1116994424628740264) (lf 105784551419033653416149022) (lf 3293515)) (node (lf 6509830173) (lf 8412670172896167502018) (lf 7047028777) (lf 11543085063))) (node (node (node (lf 7379382255801213173892) (lf 102266124582956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940892388331929608) (lf 1744981) (lf 141304224653501)) (node (node (lf 117108257235091) (lf 15302418532) (lf 117108257235091) (lf 117108257235091)) (lf 97318457409704) (lf 8265118743802991411352) (lf 3375401)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 141302345441441) (lf 3342687)) (node (lf 1335331) (lf 44535120437257) (lf 16040960235) (lf 14362001415))))) (node (node (node (node (node (lf 548899) (lf 15301927012) (lf 548899) (lf 548899)) (lf 1351843) (lf 128106595147973) (lf 8389501035)) (node (node (lf 42334217805837) (lf 13892943916) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 121510599237781) (lf 140754468700348)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 1532085) (lf 6376104027) (lf 3522857)) (node (lf 10404368998033204142098) (lf 103916399665309) (lf 9445746397715736690848) (lf 3490145))) (node (node (node (lf 2483200005) (lf 13892780056) (lf 2483200005) (lf 2483200005)) (lf 99517145063587) (lf 1695949) (lf 7449960551)) (node (node (lf 1433745) (lf 117659824472116) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 122060287959190) (lf 3285391)) (node (node (lf 30238650343447) (lf 15034081376) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 123709890978005) (lf 3359035)) (node (lf 8117288054694580748428) (lf 175925887369248) (lf 1612349146718330950) (lf 3506545))) (node (node (node (lf 319495) (lf 10469629980) (lf 319495) (lf 319495)) (lf 1368103) (lf 14832771277) (lf 1657385143260282928)) (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 66526963769429) (lf 3211535)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 9298167940976811344076) (lf 3227975)) (node (lf 14966579355) (lf 55530236715013) (lf 7047274537) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 11274936360) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 53331750395977) (lf 141303956185273)) (node (node (lf 29138736029715) (lf 13423370312) (lf 29138736029715) (lf 29138736029715)) (lf 401455) (lf 136903762043033) (lf 3522841)) (node (lf 119309428007063) (lf 172627285327898) (lf 53332690051153) (lf 3424599)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 136904835915977) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 8560262142083443769540) (lf 7315693613)) (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123400) (lf 120960776315028) (lf 3129454)) (node (node (lf 117110136316053) (lf 116561655005256) (lf 117110136316053) (lf 117110136316053)) (lf 1499299) (lf 14832853147) (lf 3309867)) (node (lf 837756402579759250) (lf 139100906021021) (lf 13134568226422339960868) (lf 3359079))) (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 1794255) (lf 909359)) (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 1777753) (lf 3350935)) (node (node (lf 47832447049751) (lf 15436734566) (lf 47832447049751) (lf 47832447049751)) (lf 101716973625493) (lf 121510733455517) (lf 3195197)) (node (lf 8117414157133615890572) (lf 21475229728) (lf 128108608413863) (lf 3424633))) (node (node (node (lf 1368199) (lf 123155772080156) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 13758931085) (lf 991333)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 66526963769417) (lf 3326223)) (node (node (lf 48929945346057) (lf 125359358771296) (lf 48929945346057) (lf 48929945346057)) (lf 136901614297257) (lf 53332690034775) (lf 3424585)) (node (lf 2214846493) (lf 125907840344261) (lf 8121032805) (lf 3539327))) (node (node (node (lf 110511187370117) (lf 123156577386536) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 5436448785) (lf 140754200363192)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 3288702993) (lf 136903762026697) (lf 3326235)) (node (lf 119309428072601) (lf 4094124077) (lf 12986944728738600517664) (lf 3391835)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 136904835899561) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 8560262142083443769480) (lf 139104127639781)) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 1761367) (lf 17249042680)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (lf 837769598329962642) (lf 53332555817045) (lf 3391797)) (node (lf 18143888236557) (lf 139100905906333) (lf 129757943210180) (lf 3539303))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 1925339) (lf 131407344681134)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 130304812884133) (lf 48934106603545) (lf 3482023)) (node (node (lf 118207768879251) (lf 16913129596) (lf 118207768879251) (lf 118207768879251)) (lf 20804198422) (lf 123709890928797) (lf 3408193)) (node (lf 6375612447) (lf 581699) (lf 127558852591782) (lf 3539321))) (node (node (node (lf 22541129293829) (lf 138548935098396) (lf 22541129293829) (lf 22541129293829)) (lf 88858040197222780681601030) (lf 647239) (lf 1024085)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 123709622509781) (lf 3227927)) (node (node (lf 10330573011789929414664) (lf 126459138850916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614280857) (lf 6510338079) (lf 3195211)) (node (lf 53328528777241) (lf 125907571875973) (lf 57731139051561) (lf 10470088732))) (node (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 6510223377) (lf 2072701)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 3288670225) (lf 136904298930329) (lf 3227943)) (node (lf 7969822190145161576596) (lf 4094074925) (lf 141302345490653) (lf 3277151)) (node (lf 1008894837821505680) (lf 8486466157489704943750) (lf 7315742763) (lf 1695879)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 745551) (lf 139104127590573)) (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (lf 129204361732267) (lf 1540279456911376406) (lf 3195139)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 53332555767837) (lf 3424567)) (node (lf 88521223348365) (lf 1135011022027194524) (lf 1062977070777794724) (lf 3375473))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 6241787981) (lf 7315529777)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486540) (lf 66526426882121) (lf 3178761)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 139103053717709) (lf 3522881)) (node (lf 10805829783) (lf 46734412161093) (lf 7047274597) (lf 3391869))) (node (node (node (lf 40134925950981) (lf 102265856147496) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 1695943) (lf 696373)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 123709622509769) (lf 3375385)) (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 1116994424628641944) (lf 123710025195735) (lf 3342667)) (node (lf 2214797329) (lf 7822338331541218279556) (lf 66527500509225) (lf 11543830572))) (node (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (lf 10920940892388331913224) (lf 51132995510293) (lf 141304224522429)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 97318457409680) (lf 9150593986187843240088) (lf 3408169)) (node (lf 1269787) (lf 8389107757) (lf 9445746397716005191888) (lf 3375457)) (node (lf 2617548835) (lf 99135754527527676485877828) (lf 15906726059) (lf 14362402902))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436144742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 110514274869385) (lf 7315742765)) (node (node (lf 9887797112474236461060) (lf 116559775957036) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123428) (lf 119311307415701) (lf 139104060407996)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 1482915) (lf 6376087579) (lf 3195179)) (node (lf 102814874558611) (lf 139100906021045) (lf 9445746396616225063072) (lf 3514795))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 1679555) (lf 909419)) (node (node (lf 1695889) (lf 123157382692916) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 118761685827734) (lf 3293443)) (node (node (lf 47830836387863) (lf 15301640271) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 139103322218715) (lf 3391803)) (node (lf 8117414157133615939732) (lf 21475328048) (lf 1612349146718330918) (lf 3539313))) (node (node (node (lf 581639) (lf 13892812828) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 15906513101) (lf 1657385142991847472)) (node (node (lf 82209907429036952849055752) (lf 136351656640566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 53332287332377) (lf 3244303)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974297) (lf 8265136760400524181660) (lf 3342663)) (node (lf 14966579351) (lf 46734412128261) (lf 66527500755017) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 13892911144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707295297670) (lf 5436448841) (lf 141303956054201)) (node (node (lf 46730922074131) (lf 1695811) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 123709622493385) (lf 3195163)) (node (lf 101715094446217) (lf 855787295844155546) (lf 53332690018337) (lf 3490135)) (node (lf 88521357631641) (lf 56630687899719) (lf 136904835915945) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 7969930299079227113608) (lf 8389501005)) (node (node (lf 112710479093893) (lf 126455380754476) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034107016) (lf 118761551593620) (lf 3129438)) (node (node (lf 99516339626117) (lf 117661166649416) (lf 99516339626117) (lf 99516339626117)) (lf 1499283) (lf 14967070875) (lf 3326251)) (node (lf 981886983952621714) (lf 103915996946589) (lf 130307766132933) (lf 3424615))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 1925327) (lf 7449960551)) (node (node (lf 1695903) (lf 138550545711156) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651596) (lf 53332287348821) (lf 3391749)) (node (node (lf 84023517438318590189256710) (lf 16643981391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 139103053766813) (lf 3277117)) (node (lf 1302559) (lf 175925887369248) (lf 130857454854342) (lf 3449251))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 15906611405) (lf 991317)) (node (node (lf 11879587985) (lf 109963645616186) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 53332287234073) (lf 3457297)) (node (node (lf 18143619751945) (lf 126458870415456) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297241) (lf 6510338139) (lf 3457353)) (node (lf 2214846489) (lf 112713432342661) (lf 7047258185) (lf 10200743943))) (node (node (node (lf 110512261111941) (lf 125355600674856) (lf 110512261111941) (lf 110512261111941)) (lf 57727112241189) (lf 6510223433) (lf 140754200232120)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 401453) (lf 119311307448473) (lf 3391773)) (node (lf 119309428007049) (lf 4094124061) (lf 12986944728738600452128) (lf 3178845)) (node (lf 123705863905425) (lf 127008023060679) (lf 128108474212521) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 8560262142083443753096) (lf 130307900350637)) (node (node (lf 385041) (lf 102266661453876) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 52232775720983) (lf 17249042656)) (node (node (lf 6641530511650192507012) (lf 136352864600136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 53332555816989) (lf 3522869)) (node (lf 15944730714125) (lf 851282596235411612) (lf 129757943210148) (lf 3391851))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 1053962173398220994) (lf 7449976913)) (node (node (lf 1140957193) (lf 109963377180726) (lf 1140957193) (lf 1140957193)) (lf 130303739076749) (lf 53332287348809) (lf 3514795)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 170427993604118) (lf 139103322218701) (lf 3440961)) (node (lf 2080595991) (lf 1614019) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 94569274638376) (lf 40133315338245) (lf 40133315338245)) (lf 88859811084653856798556166) (lf 778319) (lf 1024053)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 119311441764553) (lf 3277079)) (node (node (lf 10330573015638421454856) (lf 136354743648356) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 136901614182553) (lf 6376087639) (lf 3244363)) (node (lf 2214830097) (lf 125908377247941) (lf 8121032777) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 98967589650476) (lf 110512261243017) (lf 110512261243017)) (lf 10920688686960707141640) (lf 941365585509941392) (lf 1711436585126035516)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 401425) (lf 136903761928345) (lf 3260711)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 141302345474257) (lf 3293535)) (node (lf 1008894837821472912) (lf 1646665) (lf 7449960491) (lf 14227767303)))) (node (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 29140078338053) (lf 876623) (lf 130307497500845)) (node (node (lf 9961593105864873607174) (lf 12080242740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 12617996333166656798742) (lf 3227907)) (node (node (lf 17044108140563) (lf 14362001487) (lf 17044108140563) (lf 17044108140563)) (lf 12416622757) (lf 53332555702301) (lf 3473719)) (node (lf 121508719763613) (lf 105015844192430) (lf 1892455) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 7315529805) (lf 7047094321)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 8707709974640019669132) (lf 48934106505241) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 136353669906516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819292327) (lf 121510330736797) (lf 3547567)) (node (lf 12819112095) (lf 55530505183301) (lf 57731273498665) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 11274838056) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 1827023) (lf 2039929)) (node (node (lf 1269907) (lf 136351925076026) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 136904298930391) (lf 3424537)) (node (node (lf 88520954929289) (lf 138555109113976) (lf 88520954929289) (lf 88520954929289)) (lf 1531963) (lf 122610245099679) (lf 3375445)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 136904835916005) (lf 12080021511))) (node (node (node (lf 24740152582149) (lf 13087637548) (lf 24740152582149) (lf 24740152582149)) (lf 101716168335525) (lf 6241820693) (lf 139104127525053)) (node (node (lf 117108525670547) (lf 15436636262) (lf 117108525670547) (lf 117108525670547)) (lf 97318457376912) (lf 9150593986187843141784) (lf 3424553)) (node (lf 32437673631771) (lf 8389107741) (lf 8302034753247350751392) (lf 3408225)) (node (lf 2885984291) (lf 99135754527523827993837576) (lf 130857723322538) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1430c898a944713a450e4a218f1e0df41bd89191086287e2a08684943b14cc2464a0f8bbe19b24d6c24d133326641d3478f8f1e24643298913135a195c507889c942b1cec3c2c7870f0928463318591091d27761aa89d189e219c24e7c7bf0efd26b63c789190caa243432b889d11ca1fbc32589170ca626b448949cb85e60e9a4e4c6430d1626fe4fd879c935b0c24183801b07b204542cc8663091d1e3e4e7889d13a227243f788e50f1e26b44e58a11122d1e3e4e589170c9e24344e489cf113a26fc410878f03a6210c1c9811314220cba3c7c5bb139227444e7889d0fde23944ee82370bc62454314868d0f821f1c35d86b30e661e3c1d683a90b4e0b7c1b48245050a0cbc01681c293bb272c48b85bb137e20844e7889d10c60bcc1d687330e6e1aec35987ad0cc212b44ee49cb93a226fc4108693139624440f08a14939726fc4108693122207844e7889d13a227243f788e5143a22dc4ec89ca943b273c4ea4a1b85de286631483ab142f26cc34649cf937e20844e889c90ca2245c3498911142e273c3384a1783c2194448b8a158bbe17b448a88630c520bcc3468a13875a26ce4d987c0939f26fc4108651122e1a4c48881e10cba24344e884d9121e273c4edc5510e7b1cf44ed868e941b1ebc3c749bf941a26fc4884a118ca222744e88a0f8fde23944e34a0d8d26245c3278651121a2274501c10d0a662716275848c937f27444e487ef11ca2714506889d137e245c327890d021a136c50149bf938a27444e487ef121623944df4a0d93a227243f7890b11ca194448b89bf89ca19c42ef83f3122a129c314811d02721a344df88b6940f1ae439149c593a2243c2a8868f0f821aec39989c5113a194432e8917121a13c4503848d0a82210c505c3771413076c1d44a07820e210c1bb81db07560bbc179888110c618741198a058bda165a4e2c90f0aa21a3c3e386b30ac6271434c49df8a3a076c2b649c58f1e27444e487ef11ca0c0c18488b713be27144d685df0bda2454431862912f5280e246867d1403271c19749ff82fa0d8a4fec1db075527ee3e187c093f30bcc1d649d19226193448b8659121a196c44e89c911ca27e44e8882093f313c4086848d091e19f429e83df13e700f419749d19226193448b869312221964486865b113a27243f788e503c227cc4fc88b713a21aec39983a9075a0da4177888106120c1c117801b022a0cba4e8c71913a20cd426c8129121d27e6489865b13a927de3c787af0f8d27ce489864d122e1a4c48881e110c60bcc1d689130c9a245c34989110cb2243439986bb0f8227cc26c890f13eb154434749f38e661aec489865b113a27764e889d3860622da4e4c9c9113a2774489864d122e1a4c333835506a60d24488882110c622dc17981e113a60eb24f6c9ed075d27c61d389ed932619824f4c7af0f59277647289c9113a277448b864f121a27a43f7831f13d927be35d86b30e321f043d683330d1a168433049ed8b360f640e149eb8bc616c24eec9dd116e272444e86930cca0d541a989111042218c0f089d985e627624f4c9dd116e272444e861d110227a4486864f122e1a4c332835506a62444410886303c20bbc4ecc3ad136627624f4c8e50cf2272444e87ef06420c24183849107b2006a0e1c309060e006a06ec1c301ba04fa4f3c55113cb1aec3b1849a93c715442b649e183a60eba4efc22d0482006a4eec9c913ab0c0c44e49c98ca2196c32e89171226243434986650cce24444e488b7069e0d34410886303c20bcc4ea86790c3a22041ba8213075e123439a871581c21ac438a831a93ab1fbc47285970b2a00f44ea49db8d721f324eac205061e006a4e4c65d121a196c4898651122e2754410835710c60bcc4ec86bb0e660eb41d381db06d20dd44e449d98e321f04199868d048a093431189d78b6224524eac65d121a07844e789d38e661aec4e8c7190f820cd4347811d0252152c252890e939f0eb41d482ef06d20ddc4e4c881108618742a08686938b1a4c48889c5122616ec33889c9113a197448684f109b2208448789cd8aa227024e4c5bb1391272e4318237135927263f788e5135a271e11682410612006a4d6c5990b2e19ec1978309060e26b24e2c5bb0ca6196c32c8919113a243434989110ba2218c1a9867109e21364410890f1387154418188b7138304a434789bf866a26f63e3871d8f5e1c724ddc49b13731f1c4dbc7af0ec926d60f083ac93671f0c39949b18982243a38bc6b90e2d26be07d848c935b00ec00d49ab83de02ca4d4c09f00ce1b0c3db86bc934f1d1c366c09f0d5a1b324d2c7bf0e691ef63df87bc93470d3c4d0c4f10cdd267e1a4866c933b0d4c336478d8f861e324cdc2e7049a0e944ccc333132f1ccc4cac7c30e31264e3d689918f5e1cda4c7c007013e1a743dc86c48d43001c34fc6a10d3d263635c873c931714ac29e84369313047419a49878f7e1d824c2c5270a6e10da4c1c00708461a7c3d48756930314cc340497f8e320cd24bec7bf0e2910ce219801a92f709342d349798a5e150c21b497784a618ac2d34975825a154c24d451f88d2147c2b949738a2e15342b6497192e212e4266890e92e3250c25e891092df12e4268882892db24dc25c893892d712b425c84cd121e24dc4b4c3d10915259e45f84b91181259646f889112c70db44b0c2ef074d) (ReplayFast.packedGroup 6 0x21a44378875020e150453cc3d1092529060298a79003a29040e1c7d1103e070a560c655106529e65208057003a29e447287ef038529e608e805114820d44512801d00ae007c53c864f11df23bc3fc81c2957f192c4a04abd8c9e212253cc351150a04140bb8a7909ee2aee405890303852a1642087d5038529060298a41150a2ae63288816950b290402b801d0ca2227444d87e10c9e228c32688a90bde2a1255bc65114fd2ad61ba836b10f52ace1468203051d290602b8a41113a245c029805710420d5c00f8843023a014455a81771566041c2f68a62956b014c02b882109e219744864ab386ae1e3c3394a4180a6290440b8831003e014c408865d104e13b432d8657105a20cc558c3d10a82122a557c65b1059290652085ef0be22ab64ab8aab8cb622b2553c65d0cae2502535c37506f2224a520c01f023a014400e8aa709de29d453583571482202c5428a8c94d713bc0bb810714d6214a553caa706ae29ca554c3130622006a553ca6b14e729cc4564aa594c6228c551c6591151291e113828a803f007402a8a47003e2184550c7d90385007e02a8a4710b20154523801f153f1944439401f803e015402b8a4710c628862f580bd8cb621ba00fc01d00a2007c0108055017602f408e8a4700ae218c029881314421f6443086510386216254ec64b10e92a6e11e8a4a94db194442c4a5b8c9e21a2377c7bf0ddd288643984f714da21a45108a5b10b129b632e8a6d10b12a663258832952f112c224868094fb09841454a4780a6291c3e8881f003a29f40e18816952b297c1d74a938cba209a548c65b12252a3e27a8a3c951b196c4ab4a47948e29f605e80bb0042007c52d4a738cba24fa531c65b0cba24ea523c057148e298c539889d0bde2a22539ca47023a015c028835114fa01343f7898514e529f602b801d14fa23940e14a7d86a2298c523811d00a217bc5394a63948e047402b805114c61f843f78351144a193c3fc4a6380ae007453e8a62950f193c4864a7d948e0474028801d14fa193444d8a8711512a2e1f784a694fb0d445128a7d03852a2632688a8950f193c4518a8589de0f443c5822700362a0e07d848e94ff193c4514a7d8c9e23ba53dc64f1275291e02b805114fa29ec520811d0bde17c4523895694fb047402b8051003a29f453d8a7f1206070c4564a818cb2255a53fca4114d529f652087eb009a013c3f087ef1016261451284f707c5298e4728a62948f19645234a7b913a29e627d891694ef006c53ac3b70772104a539c64d0c9e22a4512893a94e30b4c0df80b294df116c22e84148f170f442cc46d98f7e1e2a354c6a90db129b64398a0114d713dc33843e3882a104c22183e294d30f442cd4a678ae61ace359878094cb264c1d649cf8da61b9e3dc86e68e271efc3894761939e1d824d2c9a50f15298e0e1889c94c318743414a5b86ee296c52fc31b12fa1cd252ec4ef01f605da52dc3770749296636987078f721c1a52bc4ef14ab0f44086848e94a708cc2cc4a518c9e20c2527c391149b18743434a4b8c3a165a524c22f1119291e4568a25127d2916477801a94830d5c1a888ac947b1a4c3394a3989ee13bc49f4a2b8ff2247405948cd919a1f9c00d470b8dd61e6c3854a25821a13bc0bb4a21940204340bb4a0186aa0d4443949d989ee138c4a449858bde0d4411b828a8def1e6c37b4979942e0e9a27dc78f12f213ec45b86b1869219ba27dc78f0d62243432c891312f2271c48a8655123213ec1c88881130a218c17383691359271e2ef866a930b0d4c2f6867292f31ac44868655123213ec1c98843130a0e4444083690cb2244c3c78979141e19b448a85ed10c60b9c50c498583a6076c41084f5122125e618e84fb8d62243432c89130caa24644e384fb06aa0d4c1a486691042218c45b878f1216239434286830c2a26144bc8911108607544ec44fb938e1ac4486865912261e3c3f7890b11ca283c33683f3122a17b443184fb1401274e4fd877c89f7038447287ef121a196448984ad0caa24643c7890b0d0a1a0c30a844f130a25e421b89111086142c1818309060e22dc00d824d0212208427d81d50956047451b8336938f1e3c4e383210cdd271e358890d0cb2244c3f788e5138e1ac448686591226195448c878f121623941978303060a0d541a9866b0d0a1a0c45b88cf1042218c2ef86150c3a24544c2888112220db40f0899a8d631e3c3f7890b11ca0c244e98a3906aa0d4c1a4882110c622dc51e8a41060e28ac247801b07b2244c3298919144a220451086b0948328e41a488b706a6218c1aa88210fde242c47284ad0cd213a426c8911121e0fc45204a4387b21662520c12914820cdc35bc7210d6e1d9c2a8849a9483091412685b5122928fe4ca86fa947b0c8451cc78f1476243c51c89a1104128ee26c866e94730c0c51c88b68e47152c391849b0d721da251cc129066a1c8435b8767147212b4274849b0aa2244251cc78f0cdd274e19289d2946f054c38cc7190f861b7251ac62b0c4a28ce04f84230d8a1ee43aa49d393a60da43c7831d0cde268426c8821121e28ac5194a2d945a1c62358c2e70f1e266c1d289150e6a1ac4335878b0b76177c48982170c1a16341dd848e946704a4518c3a9145f265c19a4a2d8d761ccc1d44a2b83a60784421891109d228a629a848c944f112c3444a258d06)) (q (ReplayFast.packedGroup 6 0x1cc63f987308773013c1dc43b18fd20ec21fac45d07e90fc622e83f087e711741f947678fea1d9a1f6c45507d90fae22a83ea87d311541f443ed876a0fb21f5c3b507d50fa61da83e8886f1fac21b4019803210da007c00f086d005e00b8436803723dc00d47a9920e006a3d1c81f00351e86481801a8f3722d400d47999136006a3cbc8f300351e4647f801a8f0f210400d477991f6006a3bbc86100351db643f801a8ed7239400d476791d6006a398c8e9003510c6218801a87730ee400d43b18762006a213c42700350ede1db801a8d571cc435546ed8e621bb236dc7310db5108e3bc8422813f1de404f40078ef2001a3aac7790eed1a8e3cd86a28deb1ea437a46d58f521b523a2c7a90e891cfe3dc87548d3b1ee434e472d8f721cb2357c7b70d5d1c1639f87048e9b1ebc3a646cb8f7e1b2a363c7bf0d8d00a63df80288e4f1efc39346c38f0e1b0a3adc7870ecd1d463c387508bf31e8c2fc40c78f46031a3a7c7a30f411b463d187908d9f1e8c3a745098f8614222fcc7990bf11b2e3cb85f88a131dac28446c78eda1422211c75b0845031e36780c68d871b44063409f8d96027a357c6c3013d1a9e363809e80531abc01440078d4e001a351c6a3000d1aae35580069647176c5914b4980862d22590c5db164126ae00789aa9667130c5994a678bae299a59fc37b167d29d61b6899a87c729d41f149a9808226a24b5c4c512d52e6e25a8b9697131384545475389de1d4a57ec61915f9261603b898484b3011412c4255808a095212bc04504ad0f261d983c88ab7115c2ad40678082019a1f6c04707d90fae02383ea87d3011c1f44131808604c2097c043025d111622d844495cf117c57343dd876e0f7203cc04900f101ee024807a88ef116c23b447988b611e20a0c04b0281050e0258142827f012c09f4265809a0992133c04d04cd25b65c4896c8ac3117c2b043db876e0f6a1efc3b707bd0f861db83e08c6b118431a43f587720fd21f8c3b907e10fce1dc83f2838b117c0e240dd809603725ccc3ef0b5d2e5e094849a8d931b2404f497b825e001c4bd86d28d3b1a740034b9580d20a125c9c0e1034d2e461e083fe8e571cfc39547258f861c92538c0cf14e11a7e2a5805487430614003869f0dd10e7e1d080ad073d1c3e4fd87aa8d5b0a6c21186ad0e1d15662ac855714651bc604f86c30f6e1bc25c7c2330b392e3622f845b0b092e2e122833289530fbc25446c98f361b22222c44508f12e2626284b312852e1e46c855111ad2e1609a84a4970704e42524b8188c211742db4b7f8b82175c48a4b7d8a1612825bdc11d09352de65bc85dd0b8e21c25bcc8630b9224525bbc46f0c912ba60378ae896eb04742524b73823a2dc62a584a496df08e42cb4b6d8a9a12623d6c7ad0f5e1e7a35fc7a90d7d2dae2e183e707fa12643b187488ecb15b4359c6b30ec92da61a9832e8f7716a43c687ba96cf1504248475d8eba108a5b2c3530ce12d8e34b866e96c3086c2e8827c96bf055c5aecb01075d2d6e300868696b3135c2464b578a5614425aac53509ce124a533c46f0cc2299c3d64b538f0215ca5a8c4f70be201dc2094b4f874a2d364cb8b10969713cc3394b45882a16dc0288b4496930494090898e968f137c3374b45848a09ea588c12906691b962678b108dbf1ebc36f46b98d721b925a1c2ef13d91b16362809e96830c6c4be874a967f13441778b36967b0f9c2d2497f86ae268235dc6bb025225fa59dc7370e3a2bd2380c5e50cd51ad635a8700967326341d54b3783b627b259ac99104f91bfe3d786fe966703b45884b31942a15ca597c27d165b0eb44c8c9910dfd2cae23781e108060eb4594c9910e992c9e2378572964b0dbc59247578eae108a592c1d307512c8e0f08b2185e6019413e81590e021e8c3704b1f8272129a58ec5d100a209f258dc4c703c2054a58cc4c307821202588c1d516212c5e2798b158bd619aa589c4c9162301940ac4b0f869e2c3627a866e9617178c2cb4b09842a09f23acc36d074d1a9621186a50eb12c1e1248332960b19840a987b30dc71e1c3714b0387aa1662580c9910dbd2bfe32383fd0c460f942dc4afd87160a8c15f4adf8bc62b7a4d5ca4304720a2c2cb8599089600c41ee41e983d226aa57dc5db08de100257cc4d30cc12bde1f785e10b692bd6126833295e7010c022833695e316fc126827893330dd44cc4aef8a561242576c53309d2124a3b1c7c30ec52bae2f68ae984720a2a573c1c1019e02ca572c4cd0cc1262e32788490c9a213c32588550ca220e4423884115ca0f6412081150b3618544c5849095cb1944542ca8510712b8e2f0878a948708e45214ae183960ea256fc2270b2d2b76085848e8ea701b41e984128d371a6c3a9842295b718a42a8869092f71ee434e450f85ee11d432441f98c5217144bd41f383e6028c0fc41c5838a143c2b04ad987fe02fc1fe4ad7915a086c4ab4ad585b20b541464ad38caa21a2568c65710e92b3e1e88594959b18a432047558eaa108a565c64d10592b261b688e0958f192c4574ac58d321a12561c7330d761c941b14aa9820e2a862a0848c8d5b1ab43ae4a4191361f8455447c18ca220e202bc38d0d09015635d87c10d1d007e02a8a41003e2164430801d1541007e5208055153e0154520805710c6007c41a8053102613dc32e865b0cae) (ReplayFast.packedGroup 6 0x2064458883b17770dcc07684ad05ce074c1d787370e761b7c3c2815900ca22dc27984e111822eec45f49e3849e23a45e6881b102220c44d8c37305ce0e9c39d8785095a26c427984e1105620a428e81db13c526c61b982e7074e1ccc4ca8af5105e1cec3c284ad104226c441584df07e20ccc1228bd0805303d404183c300ba08540144bd193f61a3431185b8979f19644164bcd979623a25dec24917792f2e2568ba105ce2f24480892f10a603b40e983a70e661cdc36f8159177e054a5e4c2e7174212b45e484f309c22f2c426884b03c22d3a5e5c2e701da074c1d787330e6e1b7c0ac8153025223c448f8bbe97930b9c5d084ad173e20f43e9883f108601941d387330e6e265439289fb0dbe2c4442584df109a07845ce815701ce03c40928bc786c20d8c34782950a0e0e825e2c6e903092f0e00c80170f412f063af877d090215cc1dd8463082d2efe02f8059132a2c8a5dec24716912e962dd827b049a2e925dcc7210eb612725a9c46f0dbe2d4a5dbc455134e0fb2127c8e91742093c43c88c71192216c40c883b176e132426388b711821a4c5da4bb785ce074c1d7873b0f0a1cdc36f873313f603b40a9815900ca22dc5db8bb90d2623045ddc51d13c52ee6347854b0aa216044604bb7823a22fc5da8693118214745b8856c976b2c545d8c6591185093e5d0824f176220dc4298811106a215417384c9098e0e9c421884d0e661a4c4ca866b15ea17944284bb194ea215c42e881310ea21cc59284c9098e1ce4431886d0e9e1a4c3358b150b0e16ec43784630c1a2e9e177864894eb29d4448889310f6205459284c9098e1ccc440888b132a1a4c578caf50cd617944474a7585ce29d44198831074e1ccc39c89950e9e2bd4417896f1056130c257882111f620a253ac2e703a6132426383af0e6e1bfc48388df11c2233c46c86930cd62c542f288db11ba085c578490785ce074c1d787390e9e1cdc37f873313f6265426384b5099229d44838ba71292256c1f78baf1312128a5d7c54b0d1d2e9e25a8ba7129623ec4ae4ba7896a131c19a811d029a2e94335869312862a2c4a74ba58b7617942f5827d042e2552483c9171232244448a86930b0e19ac4e384630b76241c4894ba1974e20dc1b6883c849f2e84127883710a6204441a82e7074e1ccc4ca8b1115ea212c47d8850849f0fdc5d7885710ba219442f881310ea21cc59280ed03a61ccc39a87370e72265439286ef0dbe1d3c0a98159024a2ec45da8ba51352093c1994bb58106066c28e886d0d262c545d9c65910dd2ec61768081017e066c28e886d0d2619ac58a85bb120e21ba5d7cbaf102a20cc40d881d0f9e208c41882e7074e1ccc39c873b132a1c944fd874f0f0a2bd4583882f12de20ac28e81db0a3e15cc2b683610aaa153c34684750bee28ca5d7c0ed03a62ebc43d8b250e661cdc4ca86df16222bd40a98889111e04745454baf83a603b417383af0e6e1b7c0a9811d0252299c46f894914ea2a2c4ad4a6783a603b417383af0e6e1b7c0ac805f00b2054c3998725132a2ebc482893311c2299c5d24baf81da074c17383af0e6e1b7c0a9815900be01643998995175a299c46888cb160e2d225d6c1d301da0b9c1d787370dbe056402f805902a61cec3c28735130e1ccc4ca8a75160e299c0928121175a21fc349866b0bca24ac47e8b48975b03b428e85730902114c1d98b4897432e8441b883d10a6204441a884305ce0db403283a70e661cdc4ca86ff15ea21442ed827d0412085c4278bab8bbe2ea62cc859708960f725d0cba1174f0dbc1bd887a97432e8442b885d10ca217c4318813164a03b40e987330e6e1c9436f815302b2016c0308ba5052a0d825d2cb4917470a4c1b04ba1973e20cc5228830973f03b40e98b9d87521ccc39b89950dbe054c0ac805900ca017c471890916472c1c5a48a67848e0cca522c81510420b9c1d387330e721cec4ca874f0f0a2bd4417896f105626c628e81db164d25be34985870cd6271c23185bb105a241e306864891d323544138869128224fc45e8849110e23a4472c4ad06e6246c4768b2503a60b9c39987370e762d3c4ca86df0dfe24dc58384e109be243449c80650dca055c074890311ca2d22481c08108e21b0a474c887109221a441388e911e70dcc59281d305ce1ccc39b899b169e265437f893d126e23cc47fc90d11f70cd447bc11d171123ce03284cf12721a4c33589c70b7624ec10b827c91d3221c4248869104e0dcc59281d305ce1ccc39b873b13362d3c4ca86df0dfe24f449b8b0711d22434475c989151523a603288b511cb091c1058276916b246c476806502b2055c45a80e9169122d604084730d85226e432885f131d059e1448167050d21fe47a89230ffe263a430c92509a22092420c90b099a249240fc7a309821e5a400c01b09a21e8a3fcc96f12861304415418b8316157428847f58fea26c441047f5897a134c41447f38fe620ac26989108fe7134426688208fd70c4c18884308fd320d410d884e853f247414f82a3001e1f0e00b87ae8f7f0edc2484091806e02423dcc4cf16451ede2668a668037200400d47a9901e1ea23d1c7d10f451e8640587a08f371f943cd47998fc21e623d7c7f914891e5e3fe87968f23201c3c847878faa1e1a3bcc8050ef11dde3ec87768edb1f743b6476b8fde1daa21bc7f5086d))) (q (q (ReplayFast.packedGroup 6 0x91c2fb824f800e1c3414d41a9805606a43428391114620e407681d3164a1ccc39b89950dbe2c445898bd6835300ac1988685072223a2047cb11114900ae12788b5139e00ac40a8817103a1f3c4b78393021e27fc0d68667006a0cba015c1a9110e21dc1c9810f035a02240478035005600dc19786850d26199c332888b08f22f9c20b81e1166506a600e87590e6627ec39289950e720db40c881a9066a2bcc1c98121024a22645e348f38eb21ccc4fd899503521ce245acba1116a20f443d88d51036074c5e580ed14ea23965338b9c916b2e84127801d0012266c34988b5102a209c40e87cf1046204441589b10eb229d40ed87330e762b0c4ca87250f0a06040c1833306c2147c1238297130522d63498ba1116a20dc4438be3179a29d245ac8e50d262f9c399899515ea2c444fd872517420d8419a8af3052a0474090812511e62f6c45a8937171224f24cdcba1049e0074004899b102a209c40889b10eb229d45228733132a2bd4380882e93372e844cd8837110e074c5928bcd01da29d43998b9d132a2bc2472cbc911ca21224cdc7590e6627ec392899517420d8419a8af30d1a1a3c14a8121024a11642a588f313362f24472499b8eb21ccc4ca8af50e6e1bfc17385810cd622d42f28ba511fa2efa45ac1d30eb21ccc5d08995160e1cdc36f873b133622d42638b9e91e720fc5e348b585ce212448688f31169266e5d08939109a241c5cf424f849e266c4e7c87b11aa206c44b82e70faa1a4c5f788d8933706444cd8815102e20743e7875907261ccc4ca89fb13fe1a4c4e749ff8eb21ccc4fd8725132a0db40c886890c022b0c19a8b5301ae06dc10a8bc69337266c4ff839310ee228c3ac87330e6e1cec4ca86df0e9a1e1458888a509c2137c44e8bf5114d27fe342869317ce1ccc39b87390e7626544fd86df0e9a1e145f581a9110227fc4458bf583c211f20d4cb0716220cd4579868d0d1e048409281a897e3005c00c876c9667220439b873b0dbe2c8e3a6878508f9266e4cd896f8322205440d82e706da0e9c3998739132a27ec3a78af5105e25bc4e7c82b066a1a3c56181bb0aa2153c06b8185139e04ba4cdcb230d262fc45998be710ee228c45387330e6e1cec173836d03c2265436f874d0f0a2d3c4cd833508fa2294455811d17e72e2444e4bf190f6235446c82e717df07845f6c3ad0e661cdc39d89950f1a1b7c3a6878503f2237423e88cf11ef2c4419a88f711ad11f626380650bb611bc589840308fa15ca599c39317ce1ccc39c899513f62ccc5f5caf516220cd457983330d1a1a3c08e8121024a09240d488891712223a0d4c45903220b9c561817d0a0e06a40c2807d0dd61b9c364877300be077406384750ab52cce5f38733132a0e4c59989fe97d318043244be78eb2222c5c9c1e113f12cce1c9833516220474599890f1112250c264836d158607840be8b9317392cce1c98b32975b19644464b5385ce0db456183a702fa1cd40d4871300fa0ac2599c4a5094e07140d380fd060e0ee2561c2e706da2b0c1d349ff910e24e448682e706da078426783a7173a1ccc070872513fe069a591c3310faa23a61ac866e8fbb265457a475985ce1d623eac3930d09093e19888e9049e2e843ee87e70faa1f445e58907175a2e7a542c1d50a3a131c5a98b3294b32c8c19a46e58dca296454281c3102d2f4e18487a2950b12b45e98a8510aa2384076836f03a60ea43998737132a1b7c5888b131296138448c4a85950a225c5f2c30717ab0c244664a85895a2f543498a8517c7074c5928bd98e661cd439b873b132a261c36f878517b12f565f18bd510712f8e07681d3164a1ccc39b89950dbe2c44589868507222f5e44e84e111492f4e15388d5114623b448d894110920e441b781d3164a1a14399873b0d26265439289fb0f0a24e428f836106660d8c34682cb0bee1ab612381830d591b965e986e514b32aec45646e5854e1b94419881b102e20441c8836f0d0a1a4c41582f3074e1ccc4ca872513f60cd4199836306c21a343478249048e06040bf85f70536154452c812e8dcb2f5c41e88e1112e03b40e983910d0a1a4c46c84c70a3a0bcc1d687330e6a1cdc39d878d130e1b7c3c281f909021b940ac85730ada23741dd88cf00a2118c5c383ef081d2f8600c801711992f5e5eb883910aa0e443428693109a078426382f3075a1ccc39b899513f61d345888af5066a1a3c4258851023a152c5c484a310860f940328afa97bf006400b878697af03b40e98b250e661cdc4ca86df16222bd45898bd717b62f764a5895d11f624625edc0ed03a62c9439b86df16261ccc4ca8b1115ea1cec3c28735130e1a4c3c78bd9098e250c47d894e97b303b40ac815300b2017c5ec851d0ae6120422983b316452f6647a892316452f5e337866b06b22f544ae85e512312f561c8868497a723544518827128224fc4248391164a1ccc39b899513f61d345888af5126e24f4342869312720cd4347811d0a962e24251890d07ca278e03284cf15f51f0e00c87c2849f23a412789e310ba216c41a887317a3204c07684ad03a62c9439987350e6e1cec4ca89870dbe1e14588815910d6138426f886310da14742b983fb0901278e12788e913c6224440a8879179b20dc076887b095a2e845cf8b2509e6138439b888b11121b7c0948b1a93c7093c47489e3118e) (ReplayFast.packedGroup 6 0x2c4c45b4bef85e607845a983ac964722c418188968f4f131c58d849b0ec61b723d2c46f0c8e1e9c3cf87a50d722c8a23ec00108f904f609e8561094127563c287a488fb2f0c179847d13aa0c0c5f74bf58bbe165a5f7c693114e22942a8873d17dd2d161a4867093ab27541818b4497e327ec578894e97db17ac2708670968b0bcc45586290d1a26cc5f749d585e61a4c5f68be317de2d4c4ea85e516892d4e39d87850e6e1d3436f8bf4968b2d4c1798693166613841f78349114e22a40f084c70ba2085c1d688770e6a1cdc39c89870dfe1d3c5a286010b161a1c1ca883901da14742404bed96a62fc45f689d497e30bcc03285db04fa1ad439c8bef8d260eb40f08be297db2ccc1a48aa496a71a4c2ef8beb13aa13245a982090b320eec181899b114d2fae59984e115ee0cf45454b538bbe0bcc34980650992176c13e87030dfe1d443cf8b5308de2f8e18188a688fb0bcc34988c103c20eb439987370e7627ec36f874d0f0a2bc423e88c5116e2f8c5f3c9f5117d2f8e2f28bdd17612f862d785b505b218d25a2c6430c92188c2318b4497bb0fbc57b85af05b218d413285fb0406165a5e1c65d17852f6e4dc849897b31aac5ebc5150a361d725e6c6010c46190a5e5c3a7179326cc5784bc78bbe292a5e1c819177f0c0c40b4ba588e211943724b9f8c4e1cfa5cec6cf0e9e2d4e32486470c02188c2ca85af07760f941fe4b3389c22cae2f2867095e318a43464ac38d4e1d141f54a938e9a1e7a53ac4e11629291601a81ac920f003c5f048f38bca16c2474c00f1785239604f86c90e1a1bac14d870b830a0d92372c54f0aaa28ca282c05f03be0562174c0650bb609f216bc2e901020ac215bc00f17e1025e00c8017001e1e6204ac2490c5a00ce19989bd0d190006000893f0cba000446f8831127e257c456803311220db43ac87330e6e26544fd86df16222bd44a4895b012a2f2c42981d301da241c5ce815307de04745d784a2812b0e4c47940338002257c45688df06620d74418893f07220c1c04a86e510a608ec0e980ed164a0cbc39987370e7200cc4ca86df0e9e1a1c5888af51626180430e894912b6245c4ab83ef05e6174432186230b72099416882d705710256183839100560cbc0d682b70d0d00ae08780fd0f4100060008aa70056197446a402b86d6025c549802b0cba1fdc476891b110e1d6410987330636265439289fb01d603bc04a409786d60a9c54985050056197442480eb0636086404b450595260a9c1b58191072a1a14349865d11d21ccc4ca872513f60cd4199836106c61a3c3468121024a092412385f70a0e0614385829a805725f439a89ca800300044a0883311c222bc282889306da00ac42a8bcb03a603b448388e4805720cc3ac8733132a2c444a5872506da1cdc36f89fb126624144068941032200ac25684e109be24644a9806503c2055c0ac8121148900ae0c888330eb21ccc4ca8af512ba25040158a74812b0cd4090809494eb271c533c65912b100ae3ac8733132a2c444fd802b066a2b0c3478121024a141c0c2855b0dda1dea522c0f1012b2f1c04a8a5893ff257448c89d78bca273e270866a8a0b14144a0499b80ca0bcc2ed8b2a8eeb1cf41d645059066141442a81d301da2c943998737132a1b7c5888af516262f72282c38f0a0a0e3c3ba80fd0e951dd60d380df0e970c1c3d441a98e6627ec5b8868e8057158c34b4001805606a41ca800111aa206c342869311b207841798bec80030e54000881703861416046810f03590f0e2ed846f00ba0f0c2014001872a1a143498001003a02340d680e1021e226444f88a3114e078426382f3075a1ccc39b89950dbe296402f815880031a4c00086630e96078417983ad0e6626543a581e105e60eb42828b1115ea0ccc12287330e6e1cec4fd86df0e9a1e14346862308fa275c27085b1128d1d2e4538741860e1c6e184801a8a0b23bc451441b86121eba000c693072a0a9c3a5871b0e3e1c844ca871d0e4e261c35a86cf0eb61ccc3e388e90d1a1a3c5c9800087930374252400188b21ffc47a82f30c5a18a431383ad039e0774357809f0d921b343a0870d0eea1d1c000855b0eba12d4094849d07d601942ed83bd08ce100a000c41b0a0a141c1b2829b0002091c0ff827704f201940a8814f0ba20f2424048e9972624e23a5caf516221a4c19a833315e60474092824911d2266c5c9833304920cd4092811d15e62bd458888f51246250c4a78b8905e624441d680650992176c0ee814714b21b245db83c30eea0ffc3a4874b13f6261c34784810a0a156a4cdc7330e7227ec3a7868d0d1e152c4cd854f0d0e1164300861d05e6189c25288f1128a1744324850f136311a4519499b8d2625be252894291d324e449b893d03c20bcc5c483ad121a1ccc39b8065099e27ec3a6868f15f6152c1f284a2916b2d341d641a9805606a441e88d51036225c0e983910d0a1a4c46c84c705e62f641d641a980560cc40d48817103a1f3c40883910dca0dbc00e86850d2620ac17983a70e66265439289fb066a0ccc1b1868f0376035c123855112f506a601581a90d260a9c19886e5003a025c5ed884d03c20bcc1d687330e6e1cec4ca86df0e9a1e145888af5066a11f44258851023a2e2442140978fee23b448d884906de2c9439989950e4a27ec19a8a5906660d843468121012e)) (q (ReplayFast.packedGroup 6 0x235c5c38b968b2712442c98686999b0c24183859b19970f641db4cc983a20ea2663c37906e2225a5eac37117a92ce60e58b3896cb17c45b24cc587561924661c74f0e713306181836b115d32fe26c84a0997b1b7c0ac4c9b9622326c5cd4cbb849a0eb42d386d10e7132e618188c8996f152c0e58580996b0bcc12686dd0dc226543c686b512ee09ec02f8b49066d269e2d385a50496269c1f44cb389161234658c03b07bd32be02c80e902b132b6186830f076d32ae0938123131d32a62e5824d194f16a43ca8a0715e9312e01d88cc97ab0da41bc837d06fe225c43d883d189608ec1148bd4994b16d42d782d985b20992651c4df0cd517d61b180d706c20d8c2fa81850dda1d72650c0ed03a62c4a5a5c5eb1695327e2f584f3168932765dc833699371d6c3904c99937e191a64bc32f192b0c24183823d0edb09043b64c9386121db2648c83b021e1e6a4f0c2f313c128d6324864308ea11a451a4c8f937a2c42646c89d0bca22aa645caf50ef726f45784509830614220ddc3ed080106ce0d981bb0ad91b6e097855b0db61dea0d8c1b10751322608780fd0f5d06c60d883628e1717dc3854c87824a0cd2642c7d3107e28ca641c0b91465320604681ac98ff098c2d84c4b865e0c241838c4a98fb21341c7888a98f7134c48641b7836e0d8a63cc84d01fa043c00d4c7788a6115c2b54a5b86121e6a47cc92711f2200c5194001988a296c0004c7585de215a639c1d3168531c6030815898db0ccc588824515ee252a584cc6d0d4201645844c6f830a0d8a636c20b048e09e2622c001188a31ae327894098d30774353421d80b2087413e4c67811a00fa632c27d03fa09ea624cc490b61318e12c827a98c3198462fc7b518bb26343ac4c5b81ce260a627c9350032003c00b87a8988b000462288d5104e313c2ec88270d0a315c1c88393110e21243ac8b3f03a629943998939095a2ffe4fd8bfe98a3193449d4c4f8bb223546288c5706d20e441c982f3110e21245e58759189e074c49e87330c1a29944fd893b09a61304346890d126e188c2f08b9898b307841d44c578ca2228a62ac98d18a70bcc1b583a698a3235434386010c9a24ec30e8887189f0bac32f87590d321ccc39b873913f627a43a7868f0cc219242a584ad08c615fa3e1c91d0f85313607e8c4b821e2332624c245041209e25cfc649173e11d43624a0986de2822623c0fd021e1e8a622c64f0001310e445823d1299310628a856c987f010c0208156987b0cbc181835c9877114c22c8646887710f421d848098730e441c9883694cb17641798a650cc130de22984570ae130d634e86f297bb17845ee4c338dc60562618c2e3074d30be02f81dd02b10bd62b1869883bf077c17a45098a2a153c2844c2b83761a3a0dac1b50d1d308e22c84570d150bd602f82f508ea1b0a5e8c5550d1d2e7e324864308d22e7a05cc62d0d190006000885d10d221d44398c2310b630ac409885f0fae21946168c2f17a22c9439989fb0d1e152c2c080b910d930be3ea8834985b197442c4c2b9026217c3eb88650d2621b40f0865d10b202e441a86f707260db442b8a4d176530a631185b096370cd438c8b1a81730784263836f01da147459287330e6a1cec4ca872513f61bbc3c2833306c21a3c346819b0a3e15cc16685f701721b92613c10f04760cba3d3c1290aa21e9a37bc3a90e66265439289fb066a0ccc1b0836315e21a3c3468121024a0b341008507030a095c37b86ea984711f4181885888fb19744344001800211f4464830318452d4e17981e116a60eba612c4f31655308e4a0865d115d11f6000847d183229ca610c6290d15307e2b886390d21307632385690d21306e31386030c851c0e3c28702879b0f342f085949393171431489c898330c0c46340ad815a028c17f4c178c522bc460ac9bf0c8530360288158981718543434c0586da2f2a23ec00108fa235441388bd0606228c60288d51816209a3e1c00f0f85302e4518aa505e60dac60589c71811302e1798c0b110e084c1b58c0d05d2243453a84f3126e24e40f08c1393b60eba608c9fb13e9303e23a8570981b0dac35a8739074d302e1b58685072a212407581d3152a298c104861d17ea30265e5893c980b1a4c49c836b05e607845e583af127a1ccc39b89fb0dfe27d449b8c050412084c10d8887180f2f1c49d4c0585e60ba45318beb121911f632e847c97fb0ac41568087052e1a6c3604bf98b7224b25efc00f17bd2f0e0328b60976b0e54342413d827a129a591c9fb0d211e9631487a48b0f2ad443d855784262a5223ec47d00022c8c5e182f3176a161c342836906061f844528bf90e661cdc39c89fb0dfe1d3c5fe88a717fe13cc44e83f100ca176c13e827b03fa155a601c61b0c2a025a2abc245113e22645e588ab0d1a1a3c31182cd0c4e152c2ab85b704b2160c2ef86f308c622a439f8c018c1619225ffcbaf0b012ff65fc873313f6161c5fdc9f511492fe61b489ca812f228404b4bf790860c1c07e876a8b0f0bcc342836917ee0e9c39b874d05e62f2c45589d7113a019426485db17de229c26f8587138e118c45483c108052fde1b482f306920e4c33784df09c22eec1d787370dbe2fdc488884d01da2c4a5fbcb5309f52eee0f081d310992ed644a82f30d0a0da41c8839310f220ec5dd81d301da0ebc39b86df176a) (q (ReplayFast.packedGroup 6 0x332e0e986cf91961b3c42e4cbb8caa131c25a88e111b2235c65ac69319452dae26984cf097e237c46c88d719461a4c470865715f70c1c44b48cb81be2bec46f864b0c9a193c32888e111b6235444b82370226043441e881b03a6232c54d859910f62e841e882ef119e336c66b48cb95f6237c32688db0ca2225c06f864f11aa040408a88cd021a206c089883d03a607ec07088cb11a216ec2f785e3119e23742698b050cc21eac3da878d0d720564030805b16d632a618688b096d725dc5a44afb81be2bec2f688db0cb6196444b8b6b11a92bee57d88db0cb2235432d88971897037c5b5c11502020c1c4664b0d91a614ac6694afb961a0d4c44b834d11622dac1198afa96d72c341a988970cae23841a688b10b2e187457dc87b156a0bbc4cc8afb12f12c3633680df161a225c32b865d11c2235434988d916d6166406f84870ce12dae0708209007208cc113887b156a233417780fb1036078454a4b0d846e23de06f80db060e312c2cc40df81be235432a864f0cba196447088df112e236c47b885d142308dc2f689d516d219ec2cb48f781be235432e88970b22037c46a864f11be197444b865911b6284458688f705e60d5446c8c8b11ba19c425684f709ca233c46b846f0bb627d45ce87c896bb0f9c65448f79036037c46a865d112e0c0c4588b5d11ba037c46a864f11be0bcc50888d903c22fbc1d688cf0e66265447b4b5d942223640f08b2096832bd44cbc99707592c862e282f30c5232ea3d2c5c505e607843d24b0d81be235432e88970b22037c46a864f11be196446d85df19162372508c0df11aa197444b864f11be1954470869314220c8c40d4a1181be235432788df0cba225c32c88db0caa238434989d510ba081c1c9883d072221ec46588d101da074c50885bb0bbe17ac46e88cf09923284590821504160c0c65a88b09423197444b865511c2196446d864f11be1a4c1038393107a074c076899f194622c446b84b50252054c35d86dc93ab0d4c4e0c5ed0cd9266e0e982e70e472d74650432386aa2c32103c6850d06149c59a41d58a661a4c34240df81be236c32d88970646237c391885d06a6194c4708a2311b2081c2488541107a123c278881b03aa234c577853d120e13b44678513095a1f9c1848307086608d45b483910cfa21ec33685bb08de183417787bb8ae62754324472381be236c32d88970b220c8c46f8207091e13c440d84ed119e019406f88db0ca623842488a2311b2150441e81d509b2235c2568cca840f0c8c46f80df11b6194c4708a230cb6225c10384ed091a150441e830311622d9442e88d903b61b3c40d82f306aa0eb4399899515ea2cac46e46cf85e60eb4399899513f61b3c57888dc8d9f179447b8b451161081e1dd832311be037c46d865311c2288c46c865b112e233c1038723091a144c22483df0b9e00f4367867d065e2da41aa885d10361e0e267899a8d9f11bc335866f0bce0d5442e881b00ca078426784030ae61b3c3c147238646237c06f88db0ca62384511832311be136446b84f11036037c46d865b112e2e1c4e08591860622c218ac2f305d1081e19188df01be236c32988e114461f9c46e83f3062a164410388d68b23288c26c84a1094e071c2b04207919e0eec46c8495096e081a18ac8cf01be236c1dd832311be194c4708a230a56123425684d9040d037e19188df0fce1eec44b865711c228441dd83d107b2233c2c8852b1446123425684f109b2206c46b83f101be2374103c8d711b211bc5c38b6a81bf1f9c2ef85b5048a081c65683151162037c09485110e460cda2c8ca110f76225c32b88e1166a0f44467832311be1f9c51185910b2e2fd42f683f310ba2d0428984830a82333e41e88d908de0bcc0ed8377075e1cec3c285730ade12dc2a584a111ad2d06667848c8b230c8c46f87bb112e195c4708a2314220f643f385910a82123427884d91036235c5c38cad138222c22c8c5910412236446983d7120e225c32b88e107a2233c41e8b4109e2120c40d8c0b01d60e5c3dc823310b92d0610488d903b60ddc5a0885d046621ec1778a9501d6206c1ab86709683236423785db05e60ebc39b87390dfe1d3c13c864715f7091431186290b622372508c7bb112e195c470832311be2bb457788d9166a166c2ca82090bbe17b42f588dd10ba233c2488541107a123c50884ad09e21364341881b11ae0da403280eb07ce2d0457d4ccf8cc61a0259ac8d30c2a186c48347bb8646237c3dd84e9166932761f38c9c8f771f9c46c87bb1389333634b89c6999704a40ab86dd0ec62e5a59ac309060e123c1ec88cc938b123c184830719951eee19188df199e0c0c45884f11036136446b812909da1f9c1f888cf03c22714197836906120c1c46683d9092233642cc859b0a2623842dd85df0bda180446e885d0cee09341f387ba938b12b41a9866910ba01940ab86dd132a0cdc122824d0b6a23722c9cb35075d0c8e325864d0ca2238446d8897064615041c9859319990c8e32888970c9a236c32588e1107a33441b4839110f627141918cd9892219fc2cd49c587a2233c66d82ef138a335446c49c58a66271466c4cdb8bae233a66cc81b03a6335e26989ec99ab133459b4cd199a20c7c666c8d30fce333418483070c2a186c466890707b22bba669c53d120d33461978ccf8612081412088cc972f) (ReplayFast.packedGroup 6 0x32ca68fc9310c2a186c4744d1d80ca133c0ac437386e60d8a68dc5170a9e15b268cc46f0ad5345e09c8d1589b6129a243c48710f529f61a58a7c9a270bdc1d741bd82f606f40bb4d118dea1a9a140c2810821343e26b84a0817702fc05d85709a1b13643384d0b89b21232684c1e1075d2a4e54986489a0f16f460b4d0597aa0d4c6634d038c6a029403d498f8492091c4c74c9d825212fc64e41f98d1e1f2436881f89a0331cc2ba848c99ff281c5884cfd83c227d40ab8cfb8d721f3267cc68f13a615b267bc4d9197e129c63981c7091a33d6285856099e704a41f3849c982b30543464cf181ce03c434e4cef822628a2676c379040d00ce2da85af048a188c0194ceb820e124a674c5ed0ce12f365e685b08b57177c33845538c5216aa2a6c5530a9a28ca673c34d138133962f88ce389da19c2670c62d0c4e28ca66fc3a91602055a566c02d00720a2a2fec46f0b862b32152c231011a0b0415c85fd054916de2f385b699bb0b6c1d14cdb89c233662f8867099af0ef41fe424b8c52092c2d5caf113ee16aa359c6b30931334e2de8cd18c521692667c10d13892cf63148b3c99970bcc1d7449f8d1e26e424f4cbd998e0d245ea4cbb86fa0e9a654c3dd0c3611243434c998b32165c30d83dc98ff11bc2b84a37946e0cd2639c4a70942071c06c813e989b1a444df8722989727ec5784bb5848a0bbc4cc4b978c721a325b5c7c713e92c8637f86df02b20c6413e4b0d942a15c257dc42b0c2a232e5fa86c191961652043c6af0d82021a542c61d15092ac631682e519321a42542c23317e928be17283ac93cb078c1d6472d8d8a1cb41c049b1941a1f1c57849ad8216123c0188176933714ac24648f787a62b7246fc4751361233e25d8c5913ca1cca466c9b31369232e01e83dc8fcf179c33647bb945e0eb23d2ca1507591e4e1d689b315b51c8e23785db0c8d1bf623784848dc3183432146cf8a561a12244c4ed0e0112162618572864f16943c9875b0931081e17989ac82370bcc0e9872281bf037c465885d0236122446f86cf103612146268c4b107a235432a865911c2236c1938693162e081c46783690722266c43d43278d9e206c465885d090a312c46a865911b6037c08d8c4d107a122446f88d9150a233c2f5832711ed121644b865b11b6195c470811b1196217406f84850412084c43d861d0b3600ec3704485912e196c46d848911be1eec2ef87e70bd60fcc467865d11aa195c47088cb10ba037c37e887b0c3a1e943418681072a144c2998485199d1e9624488df112e196c46d87bb0bd6233c32b88e10d9e206c465885d01be038434987a48dfb122446f88970cb6236c3dd85eb119e232c42e86cf1036037c07082eb05d21bf44be837506351eee44b865b11b6197446a811b01be036c46683d900721662370c0db11991b3e08d80df0d9e225c32e88d5021603ec46646cf8236037c08480f9119916461ec80390b39122608d80df0c9e194446a889702020454466411b8236237c3288afa8237046c24488e10ca6236c2ef88dd0caa235406f8657112e043440d8113107a232c42e81d316421642244c11b0912233c2f588db0cb62bea244c6cf11aa122434988d90236232c42e80df01c211bc37088dd0bbe236c32d8897021a206c3dcc4cf16d51b86465885d05e6046c2dd86290c8e1e743c681f91951122624486e08b0f147423784c303b61eea244c0df060e225c32d88db0b0e1ee43408489040a166a3dcc11b112e196c46d85eb119e232c42e80df01c219fc2c7861d10f6122c10984f109d2206c3d2c7b911b1161e3418615161a1a12243c6830d0a1864586411b8236206c06f86e1021a225c32d88db020e20f41bb88cb10ba121c46f84f105e6161c4e38bcb11b9161e08d881b090e237c37084f101be041c41e88cb10ba043444b865711c219c41a788b105e6196c46d80e10d2623640ed8b210b0e23741158bc68dc32354367c65d15f5121e06f864f0ca2235408688968237232c42e80df1562046c46f864b0c9a193c3288cbb11c2236c46a8897119e2a6c08985dd10f620f40aacba118e5046e55888cb10ba037c070811b11c2195432b8653090e235444b88db0ce20cb4089883d0b320dfc0e983d113c2233c39b80651979046e55888cb10ba037c07081550dc21a4c46c81e10f4a046c5b588cf0d9e0784465885d05e60514006801501be038444b81170cb6161c2a088db170f0e545264b6b83c20bcc032815914271b7c39b83ac82371a4c46c81e1028a003400a88cb10ba037c46a811b0d9e2fbc46747a5828a003400a80df09b20c1c08d46e19196217417980df01c219ac65184d909c2236446a88cf03c2196423787a50bb62c4c46d88dd173a1b820aac8cb10ba05544588b6b0d2623645c381e105e62e5c345ca130d152e5e311862918fe23725b5c145001a0054465885d01be0384335899f112e045c08d854109d20bcc5da88d903c2161a0aac8d702522ac40aa87210669055646b81291196217406f80e10dc61d6c0aa8b9700ca1a4c46784f30cd5121e06f86550cae194c46a889711b6121c116859895632dac4678cbb1562237a65dc64d0c9e194446d88d519a2225a558cb6b119e12b40a2800d002a037c65d88d51996225c08b86570cb6238455888da999732ec46a8b6b119e12b406f8113199620f2668c22d0f15))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc4508dfd0d6237f42c189250b0a24841798dbf114222ec6fd88251bff0d543374dfd8b0624942c2892105e637cc45d8df9104a37ee5a689b49bf3161449084f709e2242c48e8327125a37bc6ea4df39b7e377618188a08b0b117422f8cbf123a161427084e512162fbc412458588ba117c250458388ba117c2c1892109be12822c1cdbf1142160c1aa8825069222ec2c284f30cd2242c6ee8c9d12591616179845b08be16140e588b48b0736fc4508b471242160c0f6882517f2242c279866e8b07116c22f8b8d0b0613a429d8ded923a195449a4bf984d21174058846106060c1c45d8265193a2fe2537c40d14de0f5403c4dbf85e637b43148dbf126a374c4428df706d637ca6fbc2f3179537ce6f980de9beb0c2c06f4df387161a0c30e8b189be3330c3234def8bbe3772676cced1bdb24b46ee85df163137ae32c891c99db0bcc216842f084a1714103862919da2bd41b48377126a1c745ef8dd10f8e1e7c4924de983c61b326f3c45d08be136c2504de588ba117c19a811d0955378e299857c9bc301dc5374ddf88ba02c42308303060e16bc1334ddd88ba11842d74ddb87a210326ecc1d3169d375e2a1852f00312c6632d89288ec31d8458c4dd58cb224a26e9c37512f13746349853b0d09373e6e788889b9b35bc6e58dcc9b9f0c9c4404dcd8cb622aa6e5c65b1ae2229a6b7c9551ade2532502c2271409372627984df07e1190623786409b8f17945cc4dc58caa370e329893a81e724ec079882c9b8313cc2f284169b7f285c692449d825212726dec99513f6307619a8b730d1d1e7e39b879f183a0eb26ddca6d10e536e64af865312ad36de32888a8881f105c20785e507e936d605e88589b67194c4aa4db185e621626d7c6970cd536b6179886c9b57194c4374da9902e227417488589b4f194c4a64da59b1e173c4374d9d8c2e3672548ca911139368e193895c8f270bcc3c94da193f62b6a6cfc6210c32006224fc86d10c621ac42d8871102615441f38129093d367630f80189b37253432d88a69b3321b4431886b064e21c26cbcaf111552f9e5f388c09b2b21bc32988749b2735144578d918cb625626c7c5d10bb6244a6c6c9530cae229a6c5c3d30222123a6c4c0eb03a62a526c3c4e509ee0fc26c2c3530fcd113e341844f0d09360e27689689b031c3c4fa4c91865e0c1c6484d7f87b21242697c08d0581296e1838a5a99e70c4c3cd41318d921b5c0984ca78e7a3162596cbeb12751bc66608bca8433086410686a083cb1bc40f241bb8bb60bcc03284c9075a2cb439b824d0492091c36f874d02b2055c0788cf102522d243a18473037516fe12685bf194d1c660ab871906712cb6596827a99c3128463981c71ab6002c09f4ca9848a30a2180c1890a210556153815485f70bec05283009907308c6414a35987628d2467c551119d05560c88154878b0ecc1e24ba588ae2e921f0cca907c132ae22c8ce091bf114c46f454d88ae15324c7c045131d32660218caa8ab3115c2ac46e588ae1b92037c23900dd32160068c98854b00341524c45908a3212574c2691889240e0ec890291371f5c44d49ab95d226aa59ec5e31a5d12c62de8b3c85f312c4679423185f208c26bec34d1a45355e2f78d5682830d340a04cc186e233025dbc047176d32260898c88988f041462342b7910a0ada483c8d3120d23a649888e897cb0c145f24091889a02421fac04f07e90fce02783f29af7171417982789af304740e5817495d7047402880e102ed0b460358aeb051e0b441334143935a06f40a14d7787a2123a6bac6190d0528b651683329ae72c040a94c9d849a3272051c0a300e2050c0bc4d71913a0c9c4524d6f92260c9c4a24c9b8aa2326a037c5ef07aa01bc223859c9adb0c3c3d04b9584c2359a118c23117292ba62f78ae89ad70f446b4c5ef0b29359e2f185b49acb185434148cb8b5e2f8421585fb11950fc602783f08197032c03d828a9ac71e1463f4d618aa231fa193c5c30c520c9a6afc25d0b6135763b1849888e311c40f18572878b0efc1e289829aa3213c0878d50998b07842378cc49ab7123c246844907bd3566143802f051901a617c806904620a3a037c06f07aa104212ac20104a918ce319868c9aaf01bc683c239051d111e2238478947b13cc51e46098c12341a6aacb69044a08d45e94d53821e353a609c369182535463bc80fd109d353e11a8b689a9b144c3424d4b85de22226a4c2ef110d351e177888e9a8b195c32988a89a87144c67c4d41891a122c08083b695672acc1334d3f8c3a167269ec51d19f134ee4de89f49a7334e469d8939097624da69dc4c7096a250a69cc827105612bc4144d378d9231be3758c6e9a6b078468e4d33820e13bc2494d2d81de016c0ac4cdd89aa287256ac175005a05e2204c86910da12bc43542db861a0ee2065c28701960a2a0a0c2610bce19c4696830f1a620b6c1a1830d009616d41dc83f1081213dc145828d15aa34cc0a042db8bce19c4698826105b616d40278409051633741464d2d861e34b266ec30d06160ee466e8d338462028c17e4d3184c2179c2d84d2f8472089c1dc85b49a5b2ccc2f3867109b20c0c1308d29061a0ee44d58aa49a5724e432e88a69a530984693c5e70b69102620483f097bf211c5ef4d2586f2272a691c5e70ce10c9e1f384b70aa20c9a690c4d50a66) (ReplayFast.packedGroup 6 0x367a537c00b1b39003e005800e802f002c00b40198016006250fc00b14e107a600581e88167002c059493596320fb2498c3791191063e0d181ad0a1a063a06ec0dd038a1292496c37706f22152494c685089e1a0c6e8852717be186441b49258a820a041518836924300b4249491d8d323532485c48b00761232473c52b0a7a23a2469c48b091a2a5c65848cb98162f8245dc0cd01a60a32450c5e70bbe21ba433c3ef10cd221626b896890cf129c19e85b490c3084c44748478d0a14dc2938d7511d1209626c8dae8fe3177c46547e786d20dd43b4ca4d112119b64af895309be252a09ec13d0a1618fe245848d007632b22d3c93d0b4e24da2dbc04f14ed169e4868b2d117911864ad8949122e2bdc4ab445f910e293449d445d927e214c2a0895e88b7252c4ae894112320fbc65f443d8ada10f42b8442f89c212a2212c94110aa14fc2968c4e85031504295853d17bd09564a58d0b128105a61a687e682b70da41bc837712be287c42940a786d60ea2005c00b126210bc005893104aa029c6ed890a814f109449a8255014e14cc005893108b6117c2eb8169095a134c25e857f104a2484676815b19b905a6005893102d2198212ac00b126205a422e88250502002c49882551b7d117622e8de71241117612a800b126224940b484b90c9a24a4537845c84ab002c4988169095a095441284ef08bb242c228c5d70cc10956005893102d2095449084d70503242c133c5d715f109560a284ad001624c40b4849509fe0a0433040a7884a24d422d845f0a6615f427584e7104a242c00589310bae05a457c400b884a24d422d845f0016249434980a7123a13a46f140a79142002c49280a7084a24d4349866c81630be467f8768814f219c2f68dd48017219c053892d1bde24a40058825037637aa005c0a7125a218445d800b097604a405841bb8bce0d5c4e840b1814e24b4430886708ba11842db824500161adc42340a78016219c22e845b064e242c2f880a7104a078405884bb123a13b420a80af00a222ec094815719f62b6a058c00b064e242c053882503c218a42a881bb11ce1fc422884af01622b6c13387cd0f961f24300898d0eb61e1436883ad145e126c2b8856d018a18fc09385150d4e237c37a85f904aa169a133c00b064e242c0538825095e07842a88425126a2b6c3e687cb131a1e141d4856d06d204fe2898686816315445cd89b915b502be1a68670814f219c2f884f71bc1002e433845d08be248465f891d00160d5c2728ce91ba901ee3498b468017248422e845f110a002c33384a08017248444288d30b3e002c22f845d197e24741818e00802b37c41d6400b9176219c212893519b62094349892503c2117405880af014e117c25584a1023a04fc331800b002a01ec133828d05be1eea469c45d10ce118449685e70b5d221622e845f197e247444288a190ce0d4c700488588ba117c65f891d10ce27046ea4847866622ea3b3c4f50c171a4c337442d87161a1a152c2f705ca180c30586e482d305a449887ab13f62654433845d08c22bc449688610b6e2e2c45d41698f6a26343d58995084a24d4433845b08be19444508ddf060622ec18288d3066609144b18885072208bc21682df054a211c1b78b2514120ea4412892503960d442bf8169065d0a964338425126a0e440588309054a0c1c3b3442d8ca222843da898d1bbe0c144698963110a109449a8391085a02bc1d383ad06de072c4238309031e069c089842e9bbf194445087b5131a10bc21289350a82211c2998925060a28244694ddd8d321a0a140c5c10b9a24b414089289bb7139c6dfca6f0c9a24a2689c1db0f6d33b622e845f0946135434c4bf98d32287a5c6c37512c1102e0f18d1282d3219c0538285050e00b4205816900f52e0601089a896331aac3a34a6f90ce117422d85ef1bb50a0643385e31702117422d83d105022b8a433c1bb10cd10966fc8653125210940dd88670bda0d4c18383091bbe26ac3b34a5587ce1262430c1bb10ce09842f38b809083043c04681aa884b192c49841bb837624c43258425117606ec49886511bb910960dd893514de228458c8699037624c4212842f8c9e2472212c925037624c4216842f084a2e345ef81db14ca1934256884110c229544944b8d8726287a58cc2f308b6117c58c87b5131a0eb40e58e03123a14cc2bf84eb09ce1354412890b17f2248258cc1bb12620bcc2ec845b08be198432784ad123a14cc2bf81cb075a1ccc4ca89fb066a37943478497124129be0dd8651126106ee5c688a1037633b445d41bb971a228422e845f037632fc70241bb92422e344508b191bfa09a422e80a708b637bc4968ded037624941938df314de242a0ddcb8d114206ec3498dbe9bdb06ec70389250d2613a46f64e07971a2284193890b09da381632e891c9bfb37f4278891d1c072e34700c65d114137f61a78b8d114206ec6fe89350d2619c44928df3163137f65c68df98cae22826f9cdef0bd624b4193890a9b7f195c49a4b8d860622ec5c68c8b12591e7e3e3879e971b09a422e80b108c20c1c13285b88b0b0dc42c1c30501bd07c6084832e837737cc45d82f31b7e22840dd89250b0a24846fd882506aa37e433741bb9be622ec212842d085e160c5ef8dbf1142239c3f88451015e029c191882503e2074c5c684f309d2242c0dd891c8b07)) (q (ReplayFast.packedGroup 6 0x22ac45184db1d812f6e1f38bdb0d1d3b0644e88a51d770f9c75d4de580e207ac0b846e5931a2e32169ccfb1bca0d0a146c30b067e0e8c169828c8c6711ec3278a728c5f1a34319862f0dc9358e6b187ca9d7f195449c4ebd8c9e25423b2c3e703b614743b28e809a7b076c69e4ebb97b627d275bc64b129539ee3278e629c230c0c73d8e11114e3adc4a84eb99b5a2f2a75bc4f11c9d384673d8a7f1c2222b445584e509ee35c2708ce7b14fe384432e8eb709e22a9a75bca39127e245c4ad84db064e252275ac65512b9384673d8a7f1c2221cc27284f71b313ab64d980a69c7b214c27888489c2339ec7088e3d0cba3834755c94909e224da71ece7b1c79384653f8e110cba13c42728a39126e24f4750c3271219384634c8e11151939ee73d8ac69d2f0ed474088f09cf73a1c53f84ad1d2e0c2c5368e7b1d4213bc5bc8eab0cc13a8675387b5131a3a8273dc65f095a3ab42778b790cc21eac3da89fb131a39ec759c39517f129562a8885114aa210a758c37b05ce2cda757c65111553a7e32789369cf73a7c73d4ead895a3a9c755c7ab13f627d4754c65111493a7e3ac8e9e9d4f198432785c9127936866d087aa9d4b194443b4ea38c3a166a750ce9b0f813a7e32888969d37076c50483a9107b20f444b4e899d123a6c43b8e9d86f620e274dce9506ee20da74cc52f034d3a5e26d8ab69d2b0dd4749c2e7074d29fe1818a7e9d2308ec00d4e8f895a1984635864b0bba13bc48c4e8d93ea2512745c64f127131ae3258c6a9d130e9c1d482e703b620da73cc64b12a52b4e56988749a4f064c1b14c618f0a2c9a53fcd2718c2098473c8e8909b629fa744ca7f09de0fc46b38a8898c3349c6308e878ca2229a742c1cd03ae1a9a741c38b149931866938c6109de39e453f4e818aa21262561c455158531866308d27095a0c2c3288859113a225c41c85dd0cc2264e4c98a089cff27d442542e38d4e0b8c1d64ac78ca22b1a73ec9f5129531866308d271cf22b1a73bc08d0f5d318669384ad1cee0e541c6865110b2227444b88770bba318273dc9f5111139de73b8d270cbe39e45fc88a29cf319446934e3f820e38fa73bc64f1a4d39d6328879894d729ac457837d10ed39ce42c837910e939c634c86889cdf2ad444b836d10ed39b630a8ddc9cd707442b64e69998e38144574d9f9b3e216259acc0318a62cd2693c3031a4d399e07c81090f41161e4a8851d03b61a6417985db164e161c3c48601131a0eac1b4837f0d06257a732c3931cc719544af4e618caa254a72fc659128939762a889bb937627d272dc6590ef1396649b8e578caa252a72ac6551231393670d8dc31281386e32a8a669a4f386c1308d27115a393426d84ef07e2359c5464e4d94e6349e1308d871a4d386e7268e1a9ca71fc45d94e518cae254a727c65d127139362788d8709ee392e3f88aa498ab27d462a87cc9c9311bc3be856a9c8f03dc08187a89c7f03dc08187ae9c3738f425688ad12a221cc4a48e3f1c8e214c539865709de257c48b8e1b11220e2c7224e47929222b44fa87cd131a383c720c65712bd38fe4a88e3d129215444568873095a38fc429837703b629cc2778e41122d391606f8e4393b6282270dc1db06ee15441738e1a9c83332c6b1873a9c7f22b432b895f17f229ca706c9f51c1a1f3271ec4e509b629ca2abc2e70aad0f6e0d6803f0a860f6a71dc69914c138e630c8ddc8beb089411a87a0836f06dc2fa4e3786922d8a71ac1131541385609c84db1a2e26b41dc4def84c238546f74e298a7a37b600780191c51287e1308a1f1bd938ce2ee8ae49c630d2c130834295bb0f6456e454588921512717c3d91c5b08fc2cd4c678206319a525c233149538ae26d8aa89c53005c3d14e2785ca0e9a712c00f002e00643bc4e2387161a0a35ac2f30bb61ad43a782791952385a710c10301ee1e8270fc34b10160d0c56a8d6c99d715046754d4d8b36187c30b88e90a4a122a131c2630b69291e2778d4c84b7096c52340898472022401f4e1d814a07d270dcc7f142a0eba70cce19095e130c4874e19926e12dc486407380e607ac0bd4e1785e61c8a6acc0a508f1287e035834b04c20d0c6ac8acd143e05c270ac5e313552b560358ad502ee287c01c82849c27179c2f883f29c230da41ba8a611121383e1c6839501be1d644484e0b8272382a706c98d1395382e68b89ad05b531ee2658c7a9c1317a4703c3ef0b6938161bc8e04907b0ddc1b5883c9c0b0dac4704e0386d62352700c52f0a8623a26fec6150b35356613085b51ab20b6a6fcc36505220ae26f9c5e3148637ba6f8c53d1bc117362eb85cd122537be1308ded85b6359a6f5c47b050210926f3c3d1159e2bbc30a861b1bc5379612f80b285b70c3c16d4de3801e005c00c87968c7f14cc26a863e9bc3005c00780190035174e2ee85d31225377e00782429bb70f641eb8437002e00641db4dd787ae187c2ce4dd587a60eda6dfc4dd0a6625a212cc6f904b136761798d9c9b5f0f4c2494d6d861a35b26cfc36b10b91f9e33a837708ba1f9a6cec5d913d935362f08acf1a3e14ac4b44cff8096013c2534cfb809601341a14ced8cb22532670c9390a762122658c2ef1a112e6e1ca8a6091a714cc4694b2d922a12fc4a34b0d83c22c341d44b1999c2129a2c7c58f0d012bde29a88848017002c6eb4a718016) (q (ReplayFast.packedGroup 6 0xa36543891682c73a2c4a840f994f6255a037c16301f201bc6be828d114e0d2c4ddcce913f90a3614680f9069601bc0b18a2119b23b0a146c0f9069601bc0b18ce91376339414689de94430d2c58f89e79c2619c24efc65b1add26ee0b180f900de0d2c044cce9154901be0378088851b0d2c146830d01f63852037c06f1bca01bc56343a394ba042c1dc406f9376058c07c806f06960e8c4ef8a21115a252442981db14e6279c25b8917148e2a324f3c9490aa2098470f811d13ce1df42b68513121635b253ec2610bc62cf453e4a2182c603e41a583a313be2adc75485510972194441c81db061e0c343cc8d43121526ee0b180f900de0d2c1d189df04c23b8470f8949023a26ec554893e9377154425789ba93bf09841a58139163e0c3c718830d15aa0ee21a1c07704bf0f442f7841280df01bc32d81798c9a22b2037c0f906960e8c0b1806f13be05e41fa8a2100ee17bc20983d5195905e603b834b02c60c340bc895714f604e452e8e1482f30d2c03b813902f20e8c12f830b1c39097e1a58077027205e41a18a3904be12945738d5693bf058c1f98b1f0b6e277c2a888ad115622744b88bda93bf1944762895a8b6f3aa44a4425b956e29ca037c0f906960e8c0b189df14420d2c03b8b830bde096c53b85b702060fd403743a3815202ac67d830b07452e0e09980f702ed16de1468b1f020603dc2db4a219b6e255a4efc16307e62c7c55482d313be386455b8ebb122d277e55b89489143373c44740f98606228445380f902c60d3c4ef85ab13fb196c4a649df90da253c6fb836b061623624d6c11d135a356a450c3031141274625789de9393196442748a181f22e0c4d186971706272442c89fd01f20d3c4e8865b114127f607c8b831392058c7058859069e27445108d989393058c07c8b831c160d3c4e885bb1392167c2d589fd114a32346d888a90aa212dc2378bfb0f961f243c2874f18fe19240ed86010c1a20e4768887693fb058c07c834f1706382c4e485ab0616037c62a8ee893930d3c4e88eeb115622946d88d710aa217ac454830b01be2fec3e689c9131a180430688771da220e476b89fc9ddb0e2c43b4eeb8616037c1b58c551bee251a774c65b12893a6e42883271085382e1a78e0a9c2311f442c4b8382c603e41a78b830b562a925c1cb8305a60d3c3378671154a17ac3c78d710cba0c9c49b4b83869e19c458f83f30bd62a9207cc30301f20222536c65112a103e618180f902c622b45368e1110a6076c18580df014e1ccc4fd89f50d1e25242a58b829c2311ec4568163032238447204a6d81f229ca203c3750426297c74a40f9880e29b407c8109021a193c18387ae98af15444a34a6d880e3a6c185864f18ae041c32880df131629b45fd4ee78c461a4274dc40702c62adc0858a38880f0c0c2034a6d93662822203ca6d0606101a6f3c5e11bcd2cd646a8937110e27d43e0c9b30eb1101e3e0830b080e3a6c563864f18ae38cc328864d11562fec44e88a90f9a0f442f0898d15de2cd42ca4e9b8616058c56381390c9e315c550898b094a076c41e854b0e7a0ea23e0c3030f6a263418587c103223a6a3e0c7c1158e058c770caa9156d2e6e34c8b9a9d4317643304407880e25443288be292e710f44b98a32880f058c771830b080e037c75081070216214c51c8e4312913a8618181630b3e11ec7508de4880f3b8c0b18407021a042c51c8ee0907b0dbc41e4ee58eb22222203cee30b3e058c20383031dc319444528ee110b13b8e771893f060618ca771c64f0606315a770c5c919a13b7e3288e409dbb0c0c456428d82720a34253817700da0b6a76ac3171daa3b6e62b893e9dab0c5c3194ed18a820e543434ea1927e38440c88e9b0e6627ec4fa84071291384649f8aa910a537964af8dcb8cae22b2203c139080d334625c89f50e1f1c3c3304407894e0fcc252848d091e142c2038561038205ca620c36915890316062857094ff153c6204a3985b62c7a4e0c9f70d210a361f98b1e82c70c0c51c816309e234aa0b8c5c319a1058e1818a3914fe058c18684f105a613c427b84e5095a05c44e0828d0ec9270608180f71da105c62728eda82c705c408e8a3909ca29fc25681631cba251a0b1c171147213c427b8e1102c63a8427b83270683197444e416382c604cc27b84e506962704186879706820a2c11c8dca938317b46e54171861e05c23b2c8a5113a228c41c85510ec90a3632e8ea082e3384451c830d09e20a340358170851b1e6432e87ae82e30a34708834b14720c3427884e5095a05c41858e1d0686097c76a84f11bca27045524edb8cbe3aac76cc65d114927064e085ed051e033c34b8a4b05f938760df8e1d07453b5e1b7836b10713b563cb87af0f0e154469e4de589e208e4552428d947213c453f828d05a722ac32e893c851b28e4708830d09ee1394256828d00d61e5c75d876a851b38441a58a391bca13c40b881e705a60a34769c5ed15493b46193876a9b97372c4a24a39860628e2767c64d129928e651c80899d0e2542037c3d5011201ba51cc30314713b3611282350f5d3b2e11282350f2d3b2632689449d8f192c760c64d12b128e63198ec1127e136c7558a7f12b628e4762c327122d3aee2a88eba9d8735c44554ec18c663b042778c569d8318cc76085510ca2228c26d88a49d8318cc53f84ad0ca2) (ReplayFast.packedGroup 6 0x263c6dbc1e30ad91cf639e8ae696eb078c17683ac8e7b2dd449f8e6309f22dd412d8a21127e399401f873d0a960c1406f8e3b11221d6462fc733132a2d7239ec93f1cca0c1471d80df11221cf43ac4b7584b613e43278abf092a01bc1ee8b7518a112a64ca84a887bb246c3fb893d049a17243ee83dd1c660ccc38f89950e3a1b4439987c70b521a3c1f485550ace1d141d682f105c52dd61c98bdd060a243471d88d51c66317c4434b5d96ea0cd2254c98909511f0611682410f2102fe05f8572807f12b401f8b5d09e213bc3e0886d109a254448885dd0cc21ed44c68db712a60dfc4e54db792a212b433087b5131a19444538bad1aaf222c1c88e39158a2dae2958df08f832d7427884ef09b611ec01f84ad0f82076c5b5886b153a15444fa8db719f12dae2568b5d09e2136c277803f08f61f040ed8d5716d536de3e68513131a2b141b483a89aaf355c25681db1b4315443d2c2f30f4a31fa6abc1db095a29944a44b6b94ca245a3e0ce3d106a212c3e0884296bb01bc5ae88c110da24e46ab84f71b0e19644a68c8b16d5198e19781e50cc61a126abcb5d02c534ae17881d7075933ee2f08a9a975b0b9c1bd83a696bb00fc2568b5d10d220d428e81db15ce139467d886a96bb00fc0378bad1b0e13dc27284ad16ba34ac6ab89371b03276c4fc4d5783b6147432c8cf90aa225143f88c8b128d27e60ed89f89a57076c45e88bf0a3a15442b68789131a27e25aecd8709ee139432f883b1c7a212c4218b5d10a214344e44cd983a237a25d6c03f095a2eb449f88530a3a076c66c894919f7154467c4cd9807e2eb4429893f095a138c2c3891699772e2c2d84bad807e12b43278849163f076c53244f980de2c7a01fc03f09e213e44a88e7909f200fc278895107823a1a27cc03f09e213e45d68a9d953a21ca5d6c4f1175a32ec66c895f195b27d43e6898d060a32b406f4cd99b023a3a65dc4db09e23adc4a44cad86e2272a63ec65311852a1e1168a86975b13c45d68c67958e22b25d6c4f1158e390227cc03f09e20f0427c8dba8b6f0e4c56244f9807e13c42778541158a13e42db8651113a1f062ee8cd08b6f276c70744f989b613c42db417982f222a220dc65115190f061c98bf8834700dc1ef403f832201bc01f83c1118221b420d84f71b0e13e44a98657114e04143e081a30e66194c4ca894d15ea2dae286894e8f830c241978307003609046d344f99272393c453810507260cbc184830700360904676441b82c60f0627c8d8709ee13941e088691ca636621e0c4f9007e01bc6c384f709ca1f041e08b3d020a39645b5894113ea1f344c6841a96d72dac72a4b79860a2f525b5ce590caa2d744ae850d14cd2cf657f8aa711452bfe32e89b78caa22ba286c5df05190f063e08d8709ee13944db810507260c241978305060e037c59a850d13ea1f343e587c9131a281c3a8874f0eb20ccc57a8c97048a13ec2568bad0476363c3bc879107820bcc2378afe966b0e4c19789370f2e090472f49b7895a2cd445188ed123624dc4868b5d127a1fc46c7893b05e62dac10d86ff0e3a26dc13e897500c601740b64b359db2197444e8b5d1503392c4554a7380861adc57947c1917a1f0452ec6551191276618288948f83139445f819113b20e4c1848c91060a296c06f823b13ea1f0443c49d9917a151632e889489f32b9c01f825b09f2041449f8e65065e24fc55d8241150113e608284f909c6193c49b8abf0a1b276c13844f9820a193c48685dd15ca1ed44c682711282106e16c8887071e0cbc11d8229083509c61c98309065e0c1418388d50f5e1d6411d8886836711c40d98bb707fe0ff413883ad0ad21a3a1eec93f167a24f21edcb7912b6172c48b431d847e0f7201fc03f063a0d54695431d807e058a16cc2e719750b4e0c48e9883cb16d42d7820305b1030e06181e483470da47498c7c807f01bc01f84e509ee361c1aa86691c22068c45e8937121a2d74169893c8347068c169caa5051b32942da800d04062eaa0b2c165117d068e76c816505a62d741a0416f8c3a388a0b2c8c5064e22da062c0c1018900fe573803f092a13e4037835b02de12b40b2892f1202231c55d801d1cba27d409687cd131a281c0b682f113c905b619983350256263a0b5c2450b65059624a864f0c9a24ec1828309060e2cd453987ae807f0594037835b02de05b40b584ad063a0c1418f81a3125e24044ec88c71576037c48b801d07b6224401f8e3b05190f6e3ac836d0e661cec4ca872513f61e14199833506c62f440be80d7034e263c28984708347068c52e428d811a0f6a0d1c31f060e0c2418e816f02da05ac0d184e30bc22c0c3cb41a3860e0c24182864f121a23543d785dd15ca1ed44c68759110e38ec01fc08d035a068c01f850d0a890716325889282cb12b40b281c512b621c46c08ea6838b059403784ad15ce07144638d3b15e907166d08ea682cb059414684e31d3e27620b2c16502da05ac25683f709f20fcc0e24bdb918e192c46441c580de07141ad4baf848208b43bb4a8784821e6a0e2c31d0956152c0e281a70a262a1c7244b838c9a230a59ec7dd1d4d2c7e463864f11791f763ee87aa95cf21a43278872950f27ec5d784aa94f7356c01e848e94e70f5411f8c6680df0c0c03740f99442193407c4a5d8c9e3142510ca81127d277e25c84af127d)))) (q (q (ReplayFast.packedGroup 6 0x21cc42c8835021a076c246848f0a26193443783d10f6e218a1f4c00d007e2aa424a841b00de29043268a8705c61e7c1f488a9021a123c1828309060e037c3bc8a0907a61cdc2e9891313d22b921f4cadd134e38cc4fc810d091a123c2958ddb19fe0c24183843285c709342e487dd15ea38cc4c5871f132a1c740ed86d10e661f1c2d48d2b18461a3c02383e90aaa1d141714a87912a230c522cadd14b5290655488c7115a214c18280df0d1628224fcc8ab17ba22724d3cadd03b61ed44c68a09075a2f946d8479f9552262a3bdca091161106e76f8a9f0ef6003420d847b0ca21f9c4a489f50f9a263474a83a91122076c75988528ef71dec76f41b3849206ca3bdc41b00de003401f8aa90b0e11ec32888530fce076c3bac3a90d1736f4399466f8d32388a2c3c651118d10262ef81e517c218545fa43dd8d6e0cd21e1c62303cf177c2d8400d87ba00fc006886903ce197442c835510d214740ed87d710be10242a785550aa221ac33885bb060a037c1b783c30ad3130c23786fd0efa1e243c0872513f626343a6836115e21a3405c83ab0bee0bdc6418bb719ad11f65e48a08881321a41aa8d3d0812130c1e1c86317da2eca0f3c00d15a6003441a87d710be21941ee803f0786152c2a785550aa221ac5c2847d10b204141aa83050726161c197867101be072c0f381eb175e0c1c2dd886f19fe1ddc059823b0586215c1b6860d05de0eac6618b9e8a8b32ac34643c387ba003441a803f078621640828355060a0e4c197830901be0c1c3bb868f047600bc3e6885702f626341b682ef03960eaa1e1c47d001b0f7401f800d078615142a585510ad227e462f89368ad315142a8854b03b6147432e8c8b0ad215441aa867103b6147417983ad0e761e1437e866f121e17944a3466f83b60bcc1d685898e6626542b34569915622946d883ad0e661cec25487850dfa22722a2c1db05e61dd21e1c00d07ba01bc45e83c30a9e15542a888bf0a3a076c32e889506aa0bcc18280df06de143645987e307561ccc39d89fb0f0a2bc434680b9118a189c59988df090a22da207c62905e615442aa83ad002a1ccc23784750f1a269a1e1c06f007e197444a8355078623142d58bb08787076c17986290d221f344c683ab063b0dbc2c1428d85e618a4345400d87ba00fc2a2800d1092197441c8355191621442d589c884e3177c30e8a4d17ba165c2ca8449063900361ee803f001a09c4553873d114509c600683dd0cba00fc34b86551bfe22ba132c73d115d07e619989bd0d1d040e18289b680db271c286866e801b15141ee803f001a01b406f81030f9a1a3c4fa854b126e09940fc88a284cb04141aa8c5f04e107e662f8c528207263462988a3020a0d54138406d801a0f742a2806f00da154449b8313060a228c0818265127901b62a2800d07ba0c1401f806f03f224f41468aa5071a0584036831106261eba146c305114607e449e831304cb2a942ef8bdd051a24341e1888704263a5435a8738801b0f742a2803f00de003432e840f0aa20994452810506aa0c241838b3484cb037c04a82f30aaa153c22b854b170a09942b3871f132a1c743a787330f8e1d641d6868d02da072c0f185690c4e161c3ef8899115228cc2e88c008b0f04141aa832f02f60c1c250802f0771159e2a58b5c84cb037c64582f30a96161c5ae871f132a1ccc3ac83ad02da159c2b48265020a0d5464b4265915622742ef82648b0f2fb45ee850d86aa22aa207c65d001a0f742a2803f00de0c145528551114a36c42a58b5d0e3e265439983ad0ace15a43bd88ab0bbe2f74132889c87c71f1c6cb43cf81ae093a1e1c311047e0ee2132c5db1739040e1798af50c52171438e879e801b0f742a2803f001a040c06f416d87260e5443b41038d1e1f345038335023a2bd45838af30f961d6c3a8898d05e6314c1d681cb03a2078c1328899113e040c45284af1d0205b41e18ac2820722ac0818b8909862272132c10506aa05d2081c2f31132227c455858717e500362a283dd007e01bc32e830503f222ac0068aa5071a0c140b08a4100db177c4e3810307aa01b42ca840f0b3219e422380d1148905861f8850c801b2ac444f88990fbe0bcc0fc8a871156227464683ef15161624599816107c61054209800d079e35641324ab1913e22643ef8db103f222ac5ee889d150f130c2c3c5db0f4a11bc62681d103c62ac431386cd17ae161c68c4a7394e61fea11fc38d149a14bc2a1808d047e2bf4007454587ba01bc45e85451075274631488c492db04141c9832f060a296c06f823b005e1a3c43c817b05e61f341b68b388e7b0d545b145898bca381a2a2c06f0a8a2ec22c3c0550ef915160378a5d0a8a04141aa8393065e0c2454343dd95ce0f74510873d09f20f7449f858913f21ccc39d89950f0a1d1c1998af5048a118426185868e8f15444e843dd8e7a13e4037874712da0f74628496d83b625b453243dd83b612541ee8bdd121a133453247478e7a131458f473d8e7a2af4429473d95ce1cf427c8cd91cf61d1a6ddc2650b61336639e84f91b761d1e3fb891b126e24fc4fa84b90aa21f343e587c7131a281c3ad89e91d4e38cc330859f09320ccc1f5824904e61d1c66c83ac9b771cf412d84f90c9e25242578551120224bc1c989f50f9a1f2c503875b0f0a25d424d812b15760ccc562801d0a26) (ReplayFast.packedGroup 6 0xa4c14a8297025e1b4c36b873f0d3a1b24042846b003e0bb406347dd86a2193c27c479b8aaa39aa169c2d3075907c61a8830706121ebc76681f08e7b08d419744f9860e399c27c45f586a20e4c08283091d960cba286c393020a13e618485f5065d108643b826510710b4e5cb857283d70e3416940f7801a01bc45e84f906ae108444a830504d6037c07b82ef10f208bc1c88a5b02122da207bc36f0a3a076c1d5873313f614245e8850d17cd028e32d88c280e707ac03980f70145108603784208a7f09742da44218cba22f21f4c2ef0756318439d426b807e0c24112c225046a1e6a132c1db03cf0dec1d4403f90760e4c1848c90801b00fc00681e7114e09944a9864b0e7a2542132c265001a079c453810d10da01bc460803f07d20d5418288d90572222c173835504d625343ac82170e661cdc4ca86ff066a047458e817685730e4418382b887d3099400681e7114e355c006895104ca079c453886d00de230401f83c1109a2eb43998737132a27ec4f483350d1e152c08e886d0bb2198424b896e8787322c46041e7801a39441e18265001a21b403788c1007e322c4a78dad03ce222c32d894d0c3a177c2048ed1159e21341f883770d160e9a0f3c9991ba6196c122862303ce25321e1c00d14d90996006893904ca33b216ccc7905730c24748832e84cb0994006886d00de230401f8e4f114e0d54135c5ab1916253a132c00d02c509264ca89888367342c24783d107e632fc25381c719e9035653d832e801b003412481b310ea00fc39e865710b1003612481b3001a00fc03780d5057209ac13283c305b20fa441c884b021a0d544fa83050f9a2f5450383351af20ea216cc94b115e2154721858284cb01bc135868b04ca0fa439e88388573035412481b3007e0ae416c83c38e6627ec4fa873d11490b6601f81b304920354037800d04d60ae4132819105b20f0c06f837118620e9c66482f10e7a22943ef889f17f6154436287cd03f21b9c3838a070e56091c19a836106c604ac21043c3860a22944fa87cd140e351457a8ccd11550ae6037803f001a06cc12480d504d61cf4457868b1396041c2478cff198e0c4c18883b715ba3512135c7e5119222546678c7c81ab01bc12480d50e3e06cc01f826b0e6636f41e1426b9416195c42a40d58572003412481b3007e01bc29f80d507861cca06ac1911d2a195c406893312961f742a880df1c0a39f40fc8c31014e0e9c66487cd048e09ac0f18717140e1cac18d86c9013e0cd41b0836301aa1bac3868421830a108414d47dd8622041c407848f06260edc56e8d908a7f24c470688be8573003408381b31a1614b429f803f049201bc38f88030572037c6de87dc8573041c2478cff06260e2418883b715ba0234007803d05460ae416f80ad0ac22d744ca8733074e0de46c848038d163a5432b88928e3f195c464424980de092442d800d036600fc38f886b1006216418280df1c862aa441a4803955220d43cfc9db1415024e22680928e3f2aa438f883510b21dee3458a0a849309240d9800d007e01bc3bd879f01be200c554885d12da390c41c810d06aa0e44183832f061208ec3c3496d914a04341aa8391060e0cbc184823b0f2d217642e896d13ea390c3e68c5d106d25b645288891096251c1aa89dd05ce2eb42d585bb0bca1ce44a2890f0e9e18345bb485d849a2bd40fc89950aa21ccc7724803917e22542a88e4306aa25b441d479f860a229455489db08351dee12481b3001a00fc3bd879f01be0f0c3eec73318a51e7e18b8aa907861ccc74a8e8914161e7a1e1c65b132a27ec1998af513ea1a341228947078625123cfc84b0aa20bcc188879f091a242c07d87868f3f0c4414089250c3217fc18986230f0e313447b88428ef7092400681b3007e01bc554883b03b60ddc3bd88c505e6196c46184090bbe271c1f8878b159e0f4410486790926038454a477b83b60ddc665873313f62b6c45f42498366003401f82490e3f33fc08683551bfe342c247867d065e0c2401e85d3860e0eda124c00d007e2aa40378249112a1a2c20dc83903b636c41d64249801a00fc0d9806f049236f43998e951416106c62980de88372aa441b8311083603ec085878688370c44685848f05020c4c3c38037007a2bf2124caa91076196c4618add04921dec39989fb0d1a1a3c311854b094a2e143cd8af1118a16ac2ef89c702ba16c468582030cf2165a171c5eb159d092656e831119e506ce037841b03660b8c54e824912be252465688ac87d3076c1bf83a884932f6c325880d0492252a171c1b30836003401f82e310e621ac42c855109722aa441a81db1c8621741c3891d19f10b8e0d9800d007e0b8c4a48aa91b02214a171c5d30366106c006864d05c6251440182498aa212e44fa87cd0f961f1c4c68a070eb627a41998af512ea1264719866104922b0c13989e485c70fa408683c113160b8c18280df14121ccc39b89fb13d227d471989471bce243a171caf51a760b8a1f4c8a509720fa44fa45d3836601bc463885b117e259c4fa88c707d31f1c4f48ea083670fa454e83e9001a125420d803f00de2f6c0d9895f115a194c4ab8add157506ce5638ec70c960434246848f0a260eec1e88919099a177471987dd0f561ed43d9899513f626343a88785066a06cc19945a985b21d6447043e9801a106c01f8aa907d2)) (q (ReplayFast.packedGroup 6 0x4741ee84b701122462228c07100de1c7a1e5c697147507060388c671dbe01c600f800d00de01c40e084f106ae06ec4f3809301123b0c086897f19d2123453d867d065d0f065048e430795089674d884a8383114400f810d001a0d442b4806f00e2161c11281c100ee28940bd811d039628c2147c99506690706228801f001a0c142b480cf00de01c42c382250782057c0e08e45129107060ed83a90e6e27a439989fb132a0fc44b886610ef616ec487868d0666171c31182450b66251a0afc98b10a5033e1a8810d1552123c246852b082a07045c283070942129467f83b702be08d447b80cf050a0fcc2d6828e838307042b0441586a204340bd8175009201ac09a85d2844b0d444638225117e259c5f38551082a1f2c03b8a250eb62dea112c22511ee296a112c10d091a144c1a8826b03b622dc2668cf90a962e14112832f07220fa443c4451801a007c03885690b0e22b43b2883903b617d41d488a50e6e27a4228889d0c9a22a41e888851ad214ac6014451899a11423b2c01f0ad22aa2372c98d12c5161e1b48587021a0d44197822f060a2aa45d0458786d22fe441c883d06f621dc620852b0a7a161c04b456980e2007c23d800d09b613bc2b486e503b61d942fa477b83b617d23b2c6e5001a007c23d807109b613bc256856903b615446a18c408dcb007c23d86e5131638f2372c01f0782007c006847b00e2136c2778569115a22742eb8cd08beb276c1d44569895a3aac452890f0bea212c0ed8569075219be39b89e908a115a6425836f060a235a20ac895117e22dc1a8855104d603de0ed809f9ac627d2038c01f001a01bc03884f106ae06ec4f38093011203dc04f8a0b0e6627ec4fa8a0b07971ccc4fd81a595e2251a04fc1bb1d36027a07bc4f11551027e2788aa9109502261ab84f100ee17c45a8841507960222049c9e719b632fc2538ce9038e1584214852b196501c600f809f00e2024c3288949096e245c3cf885319d60f445464093813e03dc337801e80e315a404f80f7003e0034337865112920f7408e879f0cea11ec429845d020e33ac7598ac5071a037c4fa87cd131a1cac1d48363039605f40b981a500d601c4049466f955219443bd88528ad315a400f45878c3219ba04fc0f70cea007c23d800d04d212b426d84ef14e615a4328892f1d56245c2a883dd025a1e7c71e845d0cb627d44ab87cd0f962e6c562898d140e1cac3ad8891071a0e9c5ba83330932037c162809f07ce0d8437c829504ad15a633a847b06d20ddc32881bd88ba2b1207bc06f0b0d007e07b801f1282003455f893f037a228c32984af127503de07b801f037a195400688af0cb22564257c69713a911e63768bd6837b007c55340cf82f606f406781f485c30c44723817700d60c4c3d440f7803e39ea069c0e1065d01ce327895e803f003400f835700e6034c2568d23127a03dc0f8839307220da42b440f781a612b425740d381ee01cc006801f06ae034c1b482e11a4624f44f3847911460e4c1c88569909235240ed8a1888f318a423c884914161ccc4ca89fb066a1a4456d811d0a96128c49b447986d20e546a48bca85c30da448d88ed0fee139449b855108f2228c1c983870722212406f888703b627d460987cd0f960bb4170872b0f0a0d841b1829702fe25ca23cc479072a221c4fa86e50f99034e039800d003e034c0f884af801a200c00f44798f3e2122069c4f7121a139449b8d8703e20c9c725893c814b01dc2f88b51082a110c044c479014a034c55988ba80e7007c006835700de1f941b48089095a12bc2618d2300e6076c32e89310722217466d867119d2245444085bb131101ce26184af06ae0d041c9807281131f941b4800d003e0d5c4ba81db0cba1d9469180890ad234f41c8855110bb222450d89468ad3229442e88aa81130d5c1b4849519b602243388ce91a7a0e1c1c885bb0a9e155406f8569122a22044c4c913130b0bbc3edc60d182d15a628e81db07d221f43ed85688ecb076c32e851d06d2139427b87651a7a0e442a8888907d2243a4bac00d003e0d5c3f2897519d227241c9880292eb139427b8d870cba25d41c98c391086212c73f87cb0f921d6c3a78a550fe225bc42749759072229444e816d17f61f2c3e4875b0e9e3a041f388ab0fe222a44b7c5cf0c1a11bc5d347e5803e00341ab87e5095e130c32e8931060e0c244b6879719b61daa498c8a519b622721a0c84319b6212a039c357098601cc66d834080e712b41ab8e1907ea01ca3f2c01f001a1f94183830912da0ee449887871a7a152c2a8879709ca12824b6c1091a9d24c61848307020a354c5b482371cb5217656d89d30e8d1d960c884e509ee361c3b28a808fcb003400f87e510070d5c044407380ee17c45a88415088601cc23c47e589ca13dc6c3865d1c963b0a3eec73317191b5e2f6861d046608fc369c3e10b39007e07b800d003e24fc36984cd121a1b5c0f88393070e212446a8a090e6626541998245130a3142369c01f01ee24fc369800c8daf007c76d46d3956e07c41c983871092235450487330e6e26544fd89e906661a3433082450c461684326893d13d624ea235c6150b2d007e07b801f0c650216578895a803f00340a287dd06d20e4c1c383910c9e24bc480880910a6037c44881db1c8628243998739132a1c944fd8509066a0dcc1b08bd10302) (q (ReplayFast.packedGroup 6 0x12b469c84c310422d945e7881317da0d2440c8bdd08f3322c41743e181e6117c00f882b102e1f3c40e847901c20f844098353096e20440ed8d3d0a9e15542a8882919b62084593877d0f121dfc4fd898d130e0eb424082f7077a151225bc307188d0f8623c845f003e2f3c134801f105603cc40b8675096e0f841b48393070e07cc0008df7057319fc15c43e184d203841818819191620bc2ef840907ca16641dd803b09020f843af8bdd0ec63a0441444b7803e20ac3e78823047a0cb41168815188e20440ed837b1a7a0fa42a8840f104220a4599882e88f3007c5e780f308be007c40b84791422204a23cc0f308be007c415881708d711ac1818819060a0c241838c8b01be1e8c4178bf50bbe18742cc88150eb21ce41ea86b5104111ae120822d17a5117e00f8a5088a30c2c40d443d8c4e1d5a1eec61b0d0d0af62f68d3e84e317b423541f7830a17dc23c41ab8d1a0af4347410980b20562079caa70cba24e400f882703c20c5c76a810903ee037c053873313f62bc4346893d0c4603cc1cb81ab154a2a1443440f39272209c0f080a70e6627ec4fa893715e21cdc37f836903220e544438d4901e507de1c681f68213197449c801f104e078418b8ed502122124075837704e2037c504847d1c862a9439987350e7624f449b85df0e4a27ec4be878506c61a34347831b02fa188c2a582091b8e2fd44868bab15f6186c2678b27001e144c28842719272209c0fbc84906ee03ac0f0831714161ccc39a89fb12fa0c6c13881f710d22a945788a85127907de48d87f703ee24f414fc40f051909c618b884914161ccc4fd837701d607844438d490aae21a418588bd145a091425b410989ee064432e8939003e209c0f08ed50212037c70180a70e6627ec578868d127a188c0d588690dee34c445e41ab92720784053873313f62bc449e89f5126e1cdc37f899503ee0c5447f81aa83ef082410d8c06835724e40f080a70e6627ec57887370dfe1142084c65d1272007c413830b117a042469c8937031304a41ee4109803e3b5432e893909ee0c2c13888bd047e209c21e82df0a7e2434270829f02121a1c30c87c3031214442a5855f011631cc1f283ef127a18a44e08cd2811706240f581ab011607da084c31102120c4c73b429f854e24ec22f861d046614bc14f82ba8a7f3b5432e801f09ee0c2c49c827107ee1b5c531443d927207841d687bb0e661ce439d811d132a27ec3a78785087a243447d84e1127a142e3148b710d2110f60f083f7099e11bc59386d70a2624ec34385cf17d109c645e882703c20c5c434835905e626d45a087bb0e6e24f409486ff126e09c4599893b17862432207c5c5081d05d639d87850e6627ec21e81750ad913de00f865d104e221c1ba893919621cdc37f873313f635240c881e11daa13dc06f8bcb13ea1a3449b862301e7142c45e80f304d21bda285c93906ea32c439989fb127a1cdc37f83311a6221a41098451862a114227bc01f0cba209c18b888706ea24e465887370dfe1ccc4fd89951a92078418588bd162228b449b824501e612de552897915e2188c4f5893c81e722f441388690426101c18a8b410cb6243449e8bdd01e5114649c865b13ea169a224cbc71299105630c82a305750f2e2f880ae86cf173c2e889a885c3146c234857285a30eb42a28555183d0af62aa8caa85732fd441742b38c4634c211fc5430463188434341bf862208fc18987a2833f06240f581ab01160acc0fb81bf06cd05d606785230ee21a94347868d0aaa18c436441438c3a39c2084c5430a5e1f0c14f86190579033e2a7868e80e30424120832e80df179c29f4069849a35ea031c063131d007e037800d003e01c44a980cf02ea229c034864b12a213c40a14175803e01c472840cf803e01c475f895280e3007c006806f00e205d44538351019e254427880930285033e037801f001a05d44538071033e033c0a14223823a28c20a1c351021a0c24183801b00d6050a0cfc30506a2043415c888b11b212b427789110cde258a0bac071003e00340ba84f106ae26ea0bac01f14d90296111825d051101c600f806f001a067c038835713ce348c4a780a51222170c11888a705a205d41c8894d130a222a052c3570149067e00f800d00e213dc6c38231114e0b441b48391033e222a0bac5ed046e1fc464281750e35067e49c819f19d90b46183896d0e3508c600f8e4e838317b430e82330da5067e3f8894f05de2f2a0bac5ed06ae0b420b1c61516dd01c600f816280ab178c2cc401f803e0034037807100aa01a40ba869712fd05d6086835101122f6c0cf81750c9606ee329880b138a255a0cfc10d06a2022423d84ad09de05d432586531d56245c4ab855113ea1f2c3ad8abb0932290c1f385e312b505d61a8895f1296154473e87cd19a207e44c685bb048a0e9c76382df046e0a1a044c36916f20cbc1848307046a1ea2034c351021a136c247848d082a1124044819f0a92142c5c28305060e1284252839b077204dc47b81f507e608c42d680688113123c1978309060e08d467f83b680ab01c400f800d00de07041ab81bb07960fd402a808903763b0a02ac01f038200340388357079601bc22882e10cae06ec1fa835709e202244a58551123212dc3cf83dd00aa215408e8733020e2b840ba42e183760fd41ab84f106f224b470282e11296) (ReplayFast.packedGroup 6 0xc75e42ad860e0b62001c1c107c2000c1c380df053302fc043c51d01da07842638087164902fe1c987d3107e211461c838701be0da40f084c707521ccc39d89950e4a27ec3c28bd10d1a29fc181883b066a0ccc090836106c60b341008297030a1ba437586ed0d421b245eb80f1017d08a628e80ed03c2131c11440398c9e214a001c2ad07c2070401c81e1098e000c076851d04530994043c0bf0339000e18280df06060784263836d07521cec3c28a7f0e6e1b7c61f873313f61a345e88c230e4a02e417080870006049437b885b06a609aa001ccab0d92000c6374087898e07841b683a90e761e1417082ef0e6e1b7c61f87350e2603c423f82c70ae6021c31b82b0833b1cec3c281e10875019e6118a5880730ab41f081c100ce014401c412583c214141788a1280a314740f084c705ee0eb4399873713f61b7c4fa8af10d1e152c23f815902a61414030811d0946218c438842f10d500e600f83e103820ab403385150a36147428983bd0b0600160f084c7053200140f084c70cea0eb451782df05e60c0c092830706a609ac02080fd03561f3435c8a0702b20ccc0288245050a00e42fa40fd907e03f408783b0824b0d7c00087d710b620d442b885f10ca067458d8125024203f408781ab0d921ddc3e686eb04521cac0c28df8853307842638303046a0a64002c7330e6e1c944fd86df18462f4434680b9187e1514313800300090a660f083ad145e0bcc3eb885b10be219458d812502420c1c0d58a330d921a9c3e686eb0e5606141b282990d4200741848776877b0f840e082ad08fe019e1de8066817f1cdc39d86df0f0a02fc0ac43bd898e0784163c2f708ea2cc41d6406783c2131c033804106061f8a033c30501be078431883ad098e33e42aa854f08ae18f4337877d0f121dfc4fd86b9130e1a340ac8481058e1a9c35f80238766008c1798cab077a019a337c3050c7a037c0f08631164a131c67c85510a9615cc3378353060609ac58d811d08de128e11a8353060e0d046a9830907722fdc3cb84e1094519be0f083050c7a037c318830303c20eb426382f310b60b4c58d87cd0f8a048435c89870c72056401184808c7b037c0f08631164a0eb42638cf90aaa153c22b80e101e2039c18182350c7a1df44ca872513f61a3416386c905e61bac42d889b030a0ccc10083648c7b131c0f080e701e2037c31886398ae60eb467c85550a9e115c17282f305c218e431e86cd1136217c169875d0f8a0a643654631898e1ccc39b873b0e4a27ec36f8785187e10ec07680e70b0d08d61838b69046a17d61178c928b0f1a3467c85550a9e115c31682e10c4e06ac002c00511c910ee263857314fe1ccc39a873713f6261c36f843a8083010c02080450e3111ae0f085a688830bcc42d443b898e30fc240843b076606aa156c2ad0c9e214c28e83e101da202448081e1098e11ac1bd82650e661cd439d89fb0dde261c3c2819b090229fc2208081035511ae32786991122298451042ad87c21a64327892f1202202405b889105de078426383ad0e661cd439b873b13f61c4c36f878514fe0b84156851300ae1a2406f860103560db403f42ad898e078439d878505c229fc39989fb0f3615cc23a8544816f1a146ba8e0080ff0ac4156807f016e0a5c14a8c5b02b11086327880883830f8407988a708d6096c0e082b386d221640f082b31072161c50a83a885670da442c81e103220e340b680df05de32c437b8bcb0e66225445589fb05661a320e0c0f3114e0f84235885904b6131c0e0883901da14742c387890efe26344c3842109020eec55285ad8bda18745c745878a3a03b40f084c714fe1d1c3cd857305c22c9c4528475113a13842f885690dba30345e041c181e6229c1f0846b10b2096c0f088990fbe070428d85150b0e1df43c489fb131a0eb417b81aa8b0f03cc45383e108d6216412d81c10a26161c44e85ad1549174e66d84e1069a2254124c249151516b642c85f1114e07842638a4d02c621dc17783ad0e661d8c4fd86910c5222ac27b88ca8b0f03cc45383e108d6216412d81c10a2607842638c7f154a058e453854b032221640f0816301be293443b8e6f05de1bdc5e5889511560d346f741638bda0c442a48162838307842c3877d0f1227ec4c683ad05be0bbc43b81c107ee14fa2d3c55519f1070655281c10c3a08cc697458783c2131c44c87df14fe1e6c2b6857305c22c9c2a5855108ea227449888a509c20d3444a85690e660b443e68a0716b915a644c87df13f615122b2c1e118b20eb451782ef0e59058e60186870a86025c0b1855f86261e62168c3ad05ee0b422a4c52f060111ae1f080f3114e0784134825b08d60da46d883af16a61ccc4fd853f913a2fec578868d1b2e32343118b98881f03cc45381e1098e103a235c25b07c203cc453846b0a2609a46d881e1098e227c3ef89b517de1ccc39b889d0ec627ec37f829f1156323427b88cb1152174413c82450b66188c00a85650d2113de1f283ef1d022292235c0f304b60f8413488a703c2131c00f846b081f2a941fb8269114e227c3ef8cf90aa2103c45288ab17d627e2235cdb1113a36a438186fc88bf0da41c883a705ce20521f0c01f105603cc40b845f07c2147440884b708d6204a25bc393096e3552235c01f01e6205c415845f08d62f3a1f0c0f308be007c415881707c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c26381e1000a0d241a9807f060a037c0438307007e010464d81b700a21ccc39b873b132a1c944fd86df0e9a1e1419a8b0706662bd4346810914fe0484123826f04da188c0ac80bf015a11fc2b940bf876a0ecc47888fd07fe371c27d40ad8d46237c375870a80a32e4c005403f83c222e43f1803f17de0a7c39988b7118a27ec2f28ca507de2f9a01fc4411369002e002834906a6195403f8209003e11ec41988131032002c1c3845f07220e4c399881503e6265410b8ae915ea0ae4416400b803e00141a4881906a6204c32a883300fe082423d803f10220bcc18280df00160c2418380510f460eb43ac81cb102a2ba411f808d0a5e063c6f680ad0c320b02005c0df10660bcc104847b188e01441d687590396205457481a10a5e002c53882a1057d014604a8c8b105e20743e787330e6e26544fd874d066a0ccc4fa8bd10d1a1a3c08e824504de09b441486230c4e153c5c485b911be20841f284c3080100fe00f8005069220641a98813103a1f3c0ed851d060a037c1b78a091c861ccc39d8829132a1c944fd85090f0a0cd45838af506c22f44346811d105e17dc5c488df090a2082002c65500fe082400f830501be02fc07e81e1098e021c081814706060cbc1848307007e038464d8b1b023a0014087877707721e5c2558cdb0a961dac6b1868e800b007c32a830501be02fc07e808700fe08240818147060600fc64d832f01c20c1c18481e108f620d41a0811900761bdc1b68ba1057a35440fb851300a2145428d800483ef1d8437e414780fe082432a830501be02fc00f80fd0532040e0438905126621d418188c9193606dc4a58cdb1232051c1b48c5902061ccc28a89950e4a27ec19a836106c61a3409081f6828f0c241978307051d03f64198813096e20445048e4303b6147439d83bd105102fe18280df0caa01fc19c81e1098e021c18180fd06d2316439b873b0dbe1e1461f810914fe02fc1b48c590e6627ec5e887370dfe1c944ca890510aa2324178838f066a0ccc4498363024209bc5848bc481fb0c1419c830301be021c03f8209065e0c2418380e1192203f458d87a7023a051c08783b90f2e129c2708bef0ed5051e0f084c7074a30dc07081250caa01fc00f847b03e60464574801d0a2629640a38c330e410a3e147885486730c1406f865500fe082400f847b10660c0c40c833907220e4c40a881103e60b9c10b81db15d22d04416867d141e20ba19cc81d0f9e0cbc1848307188e1e8c408801d06de28247218733132a1c944fd8333066a0d8c5e8824701ae25ea13ac383070a224c1148854828f131c0928275033a26d203fc47b01e6000c0a389b70caa01fc1a9833880ff11ec00186551266241400f8833101a051c07989b700fe21d41848305060e0c0c06f87a91192021c00e8c9b10aa252c6a983b106d20e3c48c8c591126040c39989950e4a0cd41b08121052e0a545ec410398b21ccc4fd868d0c460784263873b0f0a29fc3478bd10e4a26540438933120a20342b9847108ca067431780e712ba34c44648333059a34da03fc01f08f6000c07989b70caa20cc08180df010e21541f085150a3601fc449838f07b901fe06f84c703c224cc482880d00fe32e21f0c47b0006195400f8833028e131c0f08cf90aa2252c1d88bef12310f761848307184e1ea2081c47b000603cc0814131860a2382021c04302610ef666d87850dfa20821d8c4e116c50e06092819d17250ce60a380f3000626dc1a4833910ea232464d894b07022fbc64589fe874b0784263877d0f1226544fd898d0d7226d408482f08703000c34b41b7990e26f45e8407f85ce16a41b687330e6a1cdc4ca87250e261b7c19a81b7021201fc5fe42f185e2019a084c0f102110ce6001801f15810ac609d84a4851f043c3d441478006051a0e0c0650bba09f20a3c65518d6257a02cc37101bd000e00f83e10382000c1588059028e0544177830311820dec0e983a90e6627ec392899504d20c1446c8333190e0d846ec8af101720d8c34782950306095c126c55b0eaa1be20a8c30311820d4c0c8888b07220c14117823511b20c2408c802d164a1ccc4ca89fb06662bc4122894f0bce0a2a0a3c86d03a60c0c460815111160dec17383a503a603b439b86df16261ccc4ca88f51246051c6178caf14b1054643681d31b5a10ba0a3c1471a7101661588003038221341c98059029f0c1c6a9871a829b0c0c46040598006070415883e101e6007c0a78303118221b417380591a7213244888147075a052c0a8828f0df6322c13e894f0ba22f744a6414792221ccc39b86ff051e04740a68277049a2e244a74059918221b4173884d0ffe23d4491867500b2072c0ee81cf028e0c1446c800106da1d64289852f0a861ccc39a8de1132a1c944fd89870be62c1c52c83630d1e12043668507078e1d72156c54307b9016647a8923075a1ccc39b89950dbe1bfc156805f00b22962156c15704ee0474094824d1286253c5c482e912210a766b983ac829f21b4426888b07260ab41a488c11916253c6d6842f039607740e7814f053a0ef41d3429d909a222c3ff89230cea1a34311862d0d921cbc1c0835f000214bc2a18de10c321a0c2ff866505420a746dd414f8f9a1c141d8414781e2039c0a78147131e0ce451f8276885f322c4a783ad077b1cdc37f83b185d2244467d8cec8563) (ReplayFast.packedGroup 6 0x113c30a852717be0dec15b406d89ea01b20d5c0030342000c27a869300db322c03640298e6627ec34686270e6a176c04580290c26260a0d0c693064622520cfc479103105860b084df138d067600180bb0d262f3c1918aa2831f374476b418590ee388c342844f0c3206120c3c53b00ad0616293809682e3322c4554163800602ec3498b0f177d051e0e78c688177197405d412598ca318a05dc1250caa02ec32f80030ac611ec4578147119219644ac81630e6626544fd8c6d0d1e2c440b0854b0cda2d720b1c959028a21d417983ad0396074c42a83050b52000444985290a7208f4627861717e905465a683a6828f11ec1a4810f14cd049632a88330cba0492093cbcd17e904960018655017622bc1aa807f14cd047e1b081198402095a087c5ab017e04266e487f082070c440d681a7011a061c3cc40fd8bbe31245fa40f1984626fc61d40bb81761954073c87512ba037664588c881a707740308b5e817f13cc2f5867081770c0c57f40b788f62a92056c36f1431022e60a87330e721c944fd874f06e61a3c3248183037211cc2338caa810f0bbc370407f89ea16aa039c4f519d1014627a860b0b562572020c37b03ae0bb41d5403f8b8e172c43940398412034a00ec3e702e1002e11b8bae80070014005847b01e6229c32a8953070e236400f882b07262eec4268003003a222c1b488f5124601043998735132a1c944fd86ef0d1e05340768c8706e62c441b081830ab60a5c15487730336148439f400b800a002c436847b01e6229c00f80390caa254c0018209007e3af2020c84d1776079a01fc82b054e0d4c0a7830316d20c145dd8ba111820c2408c82ef17960ea44a787330bce26545c58acc8073001475e847b01e60014453800b10da222c00f882b06a60c1c16c865502a2254a00ec3911cc1002e0028ebd000a002c00e8217129a11ec07988a706062304645894f0bbe0c1406f802b8eb2008e3998021932a27ec1998ca90d190076002865512a6222c23d80f3114e002c10483031182322c4a786590891002e23d800500063982002c47b000a096c00f847b01e6001440b84c703c222643ef8655115e01fc00588590566008405682ef0e661cdc39c873b13f61b7c3a7878514fe0b84011851316b600740ac81ab08ea018405d8645113a154431488a50ba622aa00ec01f08f603cc002881701e2039c0f084c70caa01fc457800b0566008405687330e761e1401185130e721d3c177801d1072227c44c87df005611d432285710c4e058c5eb88a904221aaa015c01f08f603cc002881703c2131c03f8021015a1ccc39d878505c229fc4fd88990fbe06aa011c2e114fe0b1c0154021800a11ec079801f0caa22bc40b800b00fe0acc26381e1113e22643ef8877004600e428985150a36293445480210e661cdc4fd86df0a7e31c40d5402190b2078444f88990fbe0eb451782f703561f343e587c90d72281c3c2874f02a60564010803f0aaa321c0938c7f112a0d34498403f946632ac4d483670c06190201cc4c700a1008e002847b01e621dc03f801f102e002c00e889f11321f7c070802301be11fc07384c703c20b1c01c87330e761c944fd87850b0d00e626381e119f2153c2aa82c701ce28bc36286e719e206140ff83650e521c9c3c287c505a5008e002847b01e601fc00f88170caa22bc00582b3003a20e411f80230a261a1c30c819f012d008e32a847b01e60014457807f003e205c00582b3003a20e411f84c703c2082416380230e661cec3c28a7f05c200ae3cd856880470d7c41c881703c2227c3ef88af075a159416f81af082a025c297808a803b131c0f0889f11321f7c076851d0b4e008a005c01f08f603cc03f80050caa22bc40b84c703c222643ef800b107200740b68369071a085410580ad01be1ccc39b873b0e4a27ec36f878517a229fc0158d1d0a7d00ae07383a106c50076002847b01e61954457801f102e01fc13484c703c2227c44c87df1b622fbc14f89b5113a22ac64687330e6e1ce4207876313f61b7c3a785130a2a146c27b81090d0e232c30088a9041e174460d850f17ae151435580e7023e0a72005c269098e0644076851d083604940ce40058caa001400580730072193c03f820900561954002800b003e01cc1828c3d065e0d140f08421098e240455d88c701be007404381b710a6010444880ad06da1ccc39d89950e4a1e1419a833306c629fc0fe8121074100ae327803f000a214c183802a815b078462c82ab0759010634c80b6807f193c00584c703c2038428e85a700fe001401f8421120224bc011403f8016001432a8073007e00e61c883930c9e22441148038807f01fc002800b003e108413484c7041230f40708125007e145428d8b930e6627ec3278901035500fe26383808017007c52880058caa00141a9800b007e21d405680410726037c0438834815b00fc002835300160d2442d8c9b10d6195443a81e100fe007c18280df010e20d418483070eee1bdc00e836d10ae02b428986851082199c06e40ad83c2021c37b836d036e219442f87d7098e008c16380e70c6218e4517877d113626540fe833280a311ac011c4c703c20b1c0ce8a2f0d5e1af41d68cf90a9e01443be87890efe27ec35c89870d1a0564011848080a3078426382c7033a28bc37e82e105a21f3435c8b8102b101061c38274807f)) (q (ReplayFast.packedGroup 6 0x26344b28a2107262932076c05712b600a418280df15e226cc59240c78606015c4638029007221cc058847b129204a40638305066a2654399896501930f6c51040c780ae25241818057118e00a411f895a8073193c001830300520bcc13480b10cea051423d8057118e0d74645895b019225240768853072614ec1828ae903960eb43998737132a27ec36f86ff06661a341228623018e245c589803905d103b602b8c8b12b600a417981d3075a1ccc39b89950dbe328448b84dd11d503261818057118e00a417980b10cea051423d84b5025203b4429853b060a2ba419a81cb132d031e1f785b8811b283c03f86968053023401480b100ae193c06340c381861922063c83110a621cc1a28632811b193c16380290162015c00180df1062214c0f6853b018e1ccc39282bd072604140d3817d06c60db40468890818f037c4b28e0f18a622b4046c3070612388404640298c9e00a2059c3350172024461586f90d520d8c06b812e8123047c1994029858e0ef402b88c701be2024480892f06de00a404887330e6a265439289fb0dde0ccc19a836106c602e4578868d0402035c2fb818304ae1bcc37a87070d3a1cfc742829b0106148407a819a812300a416380570162259432e88ad07220ce2014c2c701be0dbc02b83bd118e24bc480880905e602541d387330e6a1ce44ca872513f61c4c199833506c20d8c34682471856035c2fb8183005203d40cb8193131e1aac003875d0e1a11b414d80c70c2609b416b402980ae0ef446382c701be0dbc17983a70e6627ec34682bd0e4a0d8c0c1817d06c217dc1488995066a035c1998095191620c41cf80b1000619640c88957005222441c8823d0c3a166c15f82bb01920242014c73313f61a34311868f0a9630ac08e8247048a1cd44c38269125e24044058809054e00a417d846105ba125c0f481c9016602d44c7855907ba0f1c24043e1932a2c1a1eec5190a42151219cc87310620ce445643db8bc6292a0f5c0e103d50ef6327865d00ae3b721dac22b1d450ece25d8cfc8713135c43340c388a6030a0d5c16f0355040e1c481028127136404943b186ea155a1d2c00915a90e0e2f18a1e87030b9c6e9436786ee3622125c5c504950d161a8850c86730d4427c42f986de376217bc38b0829011e0238ac285e3064441e42ed8bc6294a170c26907b50b662998b6a85a70fdc6d241a3889a068a168c3871dd90b1e18282bd88f6015c12d42b98c02190a155c3a706e20a72046c1ad011a1e8214ec58311590a661b88df6816f21ac64588be816339ec02bc0b100ae02dc001847b0532197415b8693053a22ac1fb81088533197402b8003016e02c4155847b021e3ad2058c65d01610a1e1ab8a8e8163015c05b85ed00060a1c3498cb519ce02c414c8275056e08fc44a42b78d26275213ac6930bda275413a40b18d26339c2f68cb513aa229444a80b104eb09d45478816850f015c05b85ed00060a1c26f82ab0ce10a1e0018057016e0a1c15b82b91cae08fc52e42b984ea01cc56042b784523952143c057016e000c14384df19d20aae1a989b6850f0a1c0a283f7016e015c1558e57056e032c12282b2856f167c44a82f91372365a065c5ed06a608dc4d580ca8567170c1f3855285570c0c4db428780ae02dc2f6800304ea0a1c154c4df0ce10a1e02b8275016e17b400182a907ce01cc419881716f208dc2e1855318960914399828705be0e9a154c27500e620a205bc659055202dc4aa42a98cb2000c70d869300ae361432e88a8816f02dc32c80031c361a4c02b8353168e0a3c4a28913055220b418180b111850aa63498322853b1a4c14e889d115613cc380429d8d260d4c6c2828f122903b60e980ed05390a7e3998960830b3bb40c24299914a243c1a9828f8be228f213ac35706a6205a137c82106462272114c4f3079508566438caa82c7194c41640bb8ca6213a02bc057000602ec0b1847b185a1a4c1148813042a13cc3808a75193e21c4435885b047f323c57842158d26075c084821510e108a634984f5138e21c40eb821597960bbc42b839114c1084657889f70961058e5d98057800602ec3498057162e02ec001869300ae11ec0ee80df02c6000c34984f30e0219640fe420f8692182a0fecdf712a907de10388aa82c70da41b78dd102c5079e6fb888e82c337dc0b041dd860a2a920b0cc8d0cd5015e32e8161000602ec349847b00ae046c0848db111562f2c1b481a114c239ba08dc69308f6075c084811b1bee24520ebc69306d229840d58dd1174106be30d82b683570da40c381ae823711ec349810903ae046c06f81ab1ba2073a08dc1870d061a1422786150a4e046c5ef41d787260e1c06f81ab039f37dc428405780ae13ec44e40579b1e058405d8003039e015c45441cf800602ec3498659039e0da40eb80df06de374442741d786d2061c3428683089e213c293837b1c4a186444641cf8006046c42781b7872637420b1c369174206dc34281630d0506de29b86210d1106ae6508b011649063e18188c280af1a4c6d8805706d206840c780de83430da40c38e9d0309015e03281450cea11ec08d88390a76015c00081cb0b26085c0b6868482c319740b041098212271a0cec69306d20ddc1ba892882c718642938bde82c3000c05d869308f6058c0ce81610356067a036c69300da06820d7c6830d0a) (q (ReplayFast.packedGroup 6 0x23442c81e9115612240c2826e83db0da434241858ba20bcc00f889f11320e9c3998739034e265439289fb07c21d3c0c28c1b112e0ccc1b183610d1e091c2a58507053616042be870d03de108c21c847683d3007c34989a3037706ec42c41c98d2628ec66e815d094d040e663837f107207b40838535020506ee6458894829700c4039808d0296007c02b81bb117a2a9432b89410d26271c49e81c90bda0a1a0e4cc8b10d106ee00f834f0ece2a9a0a5c03101fb03d4451408d89ea007a039c031102e015c4138073102603f40468833029620640dd81c9105207a441783db138e205434982ef171a20ac4cc87330aa209144fd8ee713d507a62f68a4b102a2f245c641c98bda015c413814b103232d43358cf7037e0fcc1ed881503871a2c5c641bf910a0f4433c8d68837700c45578816833f18a46698795141a281c3e38197866a2dcc348416399ba32d47098c7282970f2c6be834d0c16072441040fd80e6204c40b808d1066196c4168057104e03f440c84e9105613b426c83f1029620bc1ed8d67176a205207ec4ed09b20fc4274882b029634a44174073902e09a4039808d106603f41ac8aaf0b56067a07ec057104e065c4158aaf05e606ec0b1853d0a5615046f688110c2a076c1d787370e721bfc3a782e31042385c2ed86230c5203f44174163955e06ec02b882705e6065c4158df7105e16ac0b18c5308a1058e39c874f0bbe058c311833b0b6106ee1b5837506ee206c40a81bf1021058e3918162832f0674349866b155e177c6fb882e82f71a5c58a41639b062082046c657102d01ce40b8057104e2abc274882b09b220a42a884ed10420fc4179814b189a20bc31185df0b5d00c607a803100e624fc418834706a228040cb88c7003e04340b18957011a04346bb89170bb60bcc00f83170cea1a540bd8853055607b429a8bff0e6505ee33a869505e624bc480837f074e1ccc39a8739132a1c944fd83e10f7a1d3c347868d0a96189c0bd860f0c220c1406f833306c21ab41b1417b8cee192428984630af9058e00f810d0ca6023206ac5d1042e18345d689a50b1901ce1aa882702c60d5406a882b00e620cc1a98813069205ec0cf8409138e0c846bb83f11a1619e418f8bf482c70d54416832101aa20ac039883302f6058c550881082c70d54039883306420354415817b13360d241a98813033e0bcc0ed83ad0e661c940b1881507220c1c246848f0a7a37b430c8309060a0c7c3d1881b006e0dbc1b08291057d05ee1aa834906a6204c0cf82f30cd21364276882910420fc42a88c4d0c4616ba0b1c7390e9e1cdc37f85d105e6085c0d3808704f22084311824511e503561aa807310661a4c29986850656288a039c34906aa0d4c409807301aa0dc4182881a81ab206417983a7033e1ccc4bc85df132a188c65d407386aa058a018c0f501aa00c449f810d003e13ac039808d943a257a039c0d501ea00c449f810d003e13ac0dd403181aa01cc018817b003e13c4086876710ea33a4046417b803e13c40bd8ce90fb2333a0bdcdab09e20434046c48d011a05ec2bc8322811b01dc0358d5a80630354039830304d2023400684f1021a1d9c4648c8b12ba01fc61280311341069e30682170e6a1cdc39c86d90dfe1d3c2c6827d07f61922046c26901aa003406a8073021a19d42788303034e070c0468807138900c6246848f1ab615e401841c3821a2de427882f318fa194c1d389550e6630944ca89ad066900c6018817a834f03540398b7909e20c0c0d382071489069e1818147840e0bcc30488c280e703d406a8303003e13d40a3886903e201cc691893b127a16f432989410722221c6a487da828f007c0a387671281051e00f80f7127a01fc6e140f7991622f206ac303062e03d4413883101aa204c07b8d23105e051c41984b7060a204440d81a71056024c1e041a78d2609d41478a3b105a20841088828828f03dc06a81a7102503de06a8813095a13a426c84ed105620a44108551028e20cc25b80f71021051e329882d0bda290c0e140d5828e20cc0f4882f05e6083c2d586710c1620b42dd85e5105620842378e351022076c1d687390e9e1924306881507220c1c0c980d4841f051c41981e9105e09a425684e909b213b4415882907e220842a887a503b6204408985410726198a0a3c67516f2051c4158b6309b23834414414789d207a40a3882e83d3167c0cf41c99056024c41783271051069e6748162832f13ac0064193822a04043d1414b89b213b4414832710410526274820e828f16ac0b1411f96761d62064c3690716032207ac057007218ca076c8ad10e60ec444840c983a6278463a83ae8073193c01c40b186d2258461c4039807202c423d805710e603b407a82ef019103d601480b10606015c01c8873118e000c06380ed01ea214c182853b023e1f343e5898d140e1d444b283ad066a0ccc1ed8149023a052c1228957028e186431088e90aba3824255891707ca173c5c8414787261a1a08fc02901620c0c02b803910e6231c07680f5060a167c23d80b9023e03260648890823f037c4978809054e0db44b286f70e66051c4ca87250dea024207ac0ed0b3e031c24a830300ae231c0018563005200e418280df164a0dbc39989950e4a27ec643836301721a3c0c1824d012103b6058805701da214c001853b12b611ec1828af10f9a) (ReplayFast.packedGroup 6 0x14412b80df06e203d44518869060609d212ac3031179043e028801d04de037c1b88aa7021e095407a886904eb09b445e425581ea0954434426f954e095a087c5ed028a03d448688a301960d4c122810f055224f4159893684db0bcc10381851279095e07a83051145095645183491bee043c49e424d81ea22f2125c0f510d108ae07a82f313c224344c882e883f7015c45141699296254c48c869702d2368a069c3770111014602880d31b2103fe07f848c831f203c0e440d38cae0142046c3bb091502260e980eb14be0ea2028ce4d003a05140c788af00a21364181808d07e6022443a83531a45022600e81451c9a01440c788af060602341f288c9123202240a589528113007426c8cef10aa0bcc0e9868b075901460c7891912b222bc726801d1296014443a83530456232409480d312a6233c044830703f5034e2748d2304222572028c18f123200744a588af1c9a019411588c901a601444a940d39232252c0948065097e2414499895909d20bcc06983690486072c0e98855022614d40d681a30925090e509815681a717541d380d30e661cdc4ca86ff043a2962115c18f060622ba10fc2e70b2507ee18481150f51063e726801d028a194c454818f03f621bc1a98d0d1c260c0c04641fb9c9a063c489801d028a0c0c461808d07ca07ec0a5894c83f7007426c8cef109e0dfc34589e0831f39340c7886f03f608661828d0483f7251400e8e4d031e21bc0fd894d0407154465341fb86a625142748d2312aa0c0c11f88c2831f1614489801d00ca25140fd894d00a2063a0fdc913003a01944a284bf03f6213c2748cee83f7074c18188c30252337a0f4c6b71621079618887e109d204ba0e4c311025d05764858d4082970bcc4f18b29136904be29a8a2901ff122c48580ff076d04ae436886b0166216a06ec8a5112a229c059c129119d024647888b300a223d2046c4d9163101ce26784bf1285018e19783071911014609483b2806303d449e401d81ba08240288831006222b400f806309d600740398533135e02343d0809110e601fc5464091915a2b5c10983d1076a224203fc5ef0f1500760288831006222b400f806309d611ec4978809122e01fc03985330fce01b40ae88730392037c0a588c701220f6c30e895b1da22bc45e588530f9a1f24172898d140e1cac36883a903620cd41b18e8503021b5400e812e81230144018806308f622b403f80730fce0574418801f09d614cc095806d0392052c46380df03f6037440489011122259410f82ef0e662f2c4ca872513f602cc19a80b901210726028807f1062018c00f84eb00e614cc188812a82bb01444188063006222b400f84eb00fe01cc299812b03f611ec3f380dd1012240410988910c3a3a0c76880df10a6314c399872513f60d841b180b90d1a17dc14d818104321c220a5c0511ad904ae03689af0f410246048812b186903760188051115a2a3406e803100a222b44188063003e01cc299847b0fce052c44883db0c3a3a0c4ad8ed101be2bc442987cd131a1c5c39583a91a4e0c6a0a5c05101ba01cc01888ad1062007c031853309d626bc03687a108f61f9c5c682ef0e6a25e44be86290636256c0708adf1336347a06ec0510296231c0318031115a20c4039847b10e6057406e8957148e1f9c103895a82bb052c028803106b621cc4638063115a20c400f807309d611ec48b807f0fce0bcc2ed89cb0e661cd439b899512fa1bfc19a831b15d609f206ec05101b9052e028883100c6007c039853309d601fc0368d6c81bb00c4555408d821636ba036c3d900d901fe0288031155901ce01880511bc901b60858492807b00f41db406380a2017607a893e80a301cc046806300a20d5c674405180c6052c0188073011a01b400f80dd00a2017443889c70d262b4202ec06d003e023403f819d0d26040c4e3892b11fa23141f9891505e60e9c0e485db0e661cdc4a389950dfe0ccc19a812b025a017413e821303d2223a03fc06d003e0234179807f0bd60f4432b895d138e2b8c2ca820902ba14942988577189e105c30b85fb005e090c10185b082bb34cc249892d01c2297c1d3407f85e6007c03f8535125a195c4ae88c9138e177c1d385750e6626541998335048a04742da84a507e101fe00f865712ba177c03f849507e2079203fc07f101e26bc23d894b04aa122c070810b02ba0edc20384a5112615741158a6f17e9091e2ef81e597c216bc0f2820f8bf62fd20f7c2f3128e061445f405180da007c1a7865700a1037601880730296018c036801f01ba06743498df718961ccc5c6885703d318744c041038d262c5a06ec10310ea037417986f11be9040e01880730296018c32b806d811a007c03688ab00fe271c1a786931b6222544578185020629aa0c2c5df00460e9a036c01f10b206144578693134601b20c2c8590b3e007c44c87df0c520bcc64585c5112a0d3c05f83f3113a345c45283e704961694314878d141a1e743e386430c8e3084302860f08e61562031c073011a007c0f4806312b2061443783570c15061603180730296007c0f489590d2602340c289550912234a0c2c03100e6052c0c28063003e07a44ac86931346230c0ce820680c700c4039814b0cb6061202ec05d00c507a601880730296195c0c2c8a9003e194c457869312fe007c32988af0d2614cc0f689a3112a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc4fd86df0d1e05642a580e10b0215f4576844301a211da0bac2fb02ea01cc171431980ae24e2171c05710d20b8c49b42fb80ae24320bac05710d224dc0ba81dd836e21220bac2f305f20952069c89d1226210c10d80d2814b0774182820f00e611ec33a80a510c6227448488e30fda244c48789111b1e0bcc10d855103c226d41b38b2f00be05d2052c0a51b6a0b4c17d85410d0e1804170831903c227f218cc06505e60eb4597873704362c84662894c85c3229417088a685f7019417982d317760eb459787370e761b7c3c2815905d20c6413c42e9914a358445340a586d20e345dd80a504f202f2052c369014a0b42172c2f31bf50a3e0398d99051e322c0f08c570f490b8e49c82e183c2368216ec8bd01e61a4c67342d78b560fcc67b42bd80ae21a445180f30d26061c0b78849110e074c07583b084430bbc110836685672284445429f909620ec42681411d350a7667f80fe853728ec185835884f30b4c179806517760ebc2c9873704361fa436f894d01d634d207fc541062203fa115c0fd01e6015c3498187127621a4424821b0455083e34984e911a505c644489430716075205bc8c30cb62252052c8591152175403280a480a301444af8dcb016e01440b888c704f2083c731893f12be082c13f8733132a27ec3468623066609144f5808484ff007462c83a912a2074c13f420f80a2257c4398e63127e0a6c456820f0e66349214dc05110e6398c49f8279003a257c105830501be083c3998c59164a254413fc85309aa33ba107c05102e2231c4fd868d0c46265413c801d122e2bd41998dbd12b6091426a85b9041e254213cc05102e2231c00e895f0416252409488cf12a2195c4568e63127e09e444886bb0e660ea40e581d310a614d4089838f19022aea13cc01d04162c444ca829e84170dc4105421f97920ea2105c379053905c6028816b92be0c0c6e541698416319413b85bb02d60b8205bc0511b71029610b821e80a3007402880b7014a05a40b8418f80ae25020b4c5ed031e24644a984cf129605a40c488c882e302dc0528953123200740a2887502e209fc06f8279123201944a984cf03c233041d48cdf0e6604744fd8303115e03cc34784d916e109fe43a895312320514185827980ae250467b820f87ca052a0c7c057104a25020b8c01d016e02944a98051129605c406f8e7d139a1f34464898d198231620b8c95312960fc448c8065099e07840b8895d0bbe16d4122830b119204a438c417192960c9c48c40a5816e203c028801d028a03d44a084e902e217b405788c9031e34340f2835307e622bc521828701be39a46de8733164a2e341d3885511260b7c0978a051abe029430b8d02831f02dc028817101ea250400e83f11296083c0c7895c841f17b42748d231ace2f842d7827f041d063e07a894109d217b40578919097e23241f3812917720cd20b8c0b701ea25042748051003a051443a81711192063c645895d0b560d641828cef01be2154123cdbd0535063e464887512320fc44a58c9d048e25720b8c0b71232014400e8df505e633046fb83a712ba04ae39b87390dfe1d3c093410f831e24b205bc051003a043c0b880b70bda04ac6828279104a051403982b318b2329c32b87330aa20aa44ca88bf1716032a159c5ed0cae229c5218740825717b4412827900e604ac32b84af055322540c488a48257195c18288a6816f05c40878051003a051405b82bd01be0aa409582d719ed00ae460886d0056222a095c3710256333415942a9855204f416bcccd07e50b1e44e84cf114d04f667f813d197d0af60a2830b16c60c141ac407380e6244403984bb121d02de0b8810f00a2007426c83f1016e037c1b882a90256091c159c371051e316465387330aa2265445f8af5128d027e436886b03c2154404f42a986e20fc415485df0b5e188c32b8be3142e3162154c3710cae0aa4653855105570c0c45242a986e20a6675c894e816f195c26c83f106160a642568145016e127a14cc5df0622329205bc30b09b20a3c05b89f50f9a281c58889d8816f136418580b7128d0a3e4888943118232744a741718cae05c2143c31306220ee20f7c06f19e507962748cbf1a02328a0b8c10f09d2014400e81710bda02bc0f280df1a0a07bc3f08895050e008439983a7164a0ea416f82ef1072072c43b85350466375c1768bf50c2e2f846ed83f10aba04bc2bf80a5019a11da143c4e907e60a1c38e83e2850f0cd4588811d094e22920f7c4e906a633a20f2c30503de0dfc0f241ef8bda07dc4558a4303de1ccc4fd868d0c46357c2af41f795e21f344c681ef8752074c0f2c1e5107105c608784e900a200740a2817101be07dc0f7885906b216ac14c88aa83df13a40f7885b051e21c42ef80210e660a1a14dc73316490a3e57887cd131a0a1e5928cef106907be1b881ef05e60e9c39b87390dfe1d3c0938185116d049e17985df00ca176c093831483df0dc427483f30532231417983a70e66265419a8b11023a129c0f741f782e2037c1b88051003a0514181889d10b236c40328df70bb60e9c45587370e72177c37f874f1b52049e13d8209048a049a0b8c10f09d2014400e8145061607dc1828e73112a0d642d5817083ef13a40a2830510b222541ac85ab03ed09be2a58cbe821f043c079810f00a209bc07a84af114509e634b8ce684df) (ReplayFast.packedGroup 6 0x244721807b128902460f0835304d209ac37b89cd06d20db44258113046901ee23781e11c860dbc592891f11e21fec45f8b0d0e661cec037854f13f61e141f6868d0a3e1d1421e40559286230435d8733164a2134058814e807735bc01d8391045e0c1c184832f022a1e5c1088790807735bc15985cf06da183417787db198a253a015c35309d2182a011c02500a2008c015805706423b4c65a402b80460094028801d00ae24dc4518aa50bda0b745258b11110e26543ee402783a603ac51b4023804a01441a98023056e275411b830501be03d449c8027127a01545fa8bab0cf600ec197402780f611f44244023804a014400e802701220c1406f80f512761fdc48d88ed12720784267802b127a0c0c45e802307ca01ec037884880f70e4c6a988ee80df173c23784cf164a0dbc3998737161a265439289fb0e9a153c199833506c21a341fe81210402189c1e2402383c209a4037802310921bdc1c98c8906da08d2011c5e700462c92015c5cf08de18a457887cb0f921e143a78c7f0bfa0a943234027804a0d4c0288693168e361417d8057126e24ec108893c804b014400e8145004a009c015886301ea21a426c807b10da0784267846f014a216407b830b027a037c6cf83f3014e2c342ef85ab0e66152c4fd84a50d1a0cf461440a5804a009c028802b01ea21a426c807b003a38d418280c9106a037c123885a8057009c0128051003a051405284d9005601ec07b830b027a037c1f283f3138e1e3c0a588a70256314a07bc4d906b20b5a03dc4d90d2632d4299858f091500ae012802700a2029426c801d028a38d403d830501be032467b83f30bbe2a6c0158ba118b21ccc39b873900421bfc3a78127116d032626c8349027a16ac1f9407b8d2601ec66e853306561a12052c02700a2007405282bd0192034e07a832081931a4c08480f50356228a052c01d00a2009401380a5012203d449c82f30bb611bc0a581e1002a0f9431487f112790296349807b0212046c1a4804581ee24f2013c0271b6a009c00e8051004a011407a8869060a037c26c8e35106a0dbc431886d099e0784169846f164a2c3439b873b0a961d343c284a1164e0f94289808d07f9011634984df00ae234c4344027803a0094028802701a6037c02280a5152213640648aa101c21ee46cd40459b1e029426c8e35008a24444218a090e6602561818dbd116d011626c8e35028a01140a5830307ca33da022c2f300ca2eec1d687370dfe09ec022894d11ea21341b780950299034e18280a509b20a7406980c997760bcc1d6873b0f0a0324267814b18fe0f9413740c9914e21341bb8278814b363c048806501ea0bcc49d87f711da24e44da81e1099e11bc3c18739165e1e9400a83bf0b161d3c2aa854f0a1e32aa013c02500a2007434984df004e037c05288d31549029626f807b0d260d240528cdd1a4214cc245832b144d029607a8d8f012222f449d87f711da02541b781dc812b02541798065074e1ccc39b8739034e265439286ff0e9e0cd41b08363043a319460d83ce804f1a4c0a283050536009c115409181ea2432013c693033a0682012c051003a009406480df004e015c43480c9014a1a4c2748091138e367c43889811796187463a40a590d6218c25f81868123015c4348149036e0c6a013c091014a01cc013889d121e3154488402785c20dac62980271bee1ccc39b873913f61bfc3a789f5024e253a052c09101921a4c0eb84e9138e07544c083690c0218746fb80a51229075e02b83f111461fc40d5ce03035503464a1884d1116230417382f8812303440eb809101a20fc41818409051e05920ebc07305c60bea068c11b07e2075c0a481b70812034445b8c8b12290346032831f05e6074c0568b2d01a1075e1f887f103ae06ae6fb893c819306ac431886b097e03240c3c86d03c221ac436855110c60fc46cc8c7f0bbe16bc0f6877c8193015c4348693030e07542748835138e21c45e480c883570fc418282bd035607ac48789110aa20784179828d136a245439985df0b5e07b64fd8ee683d706ac03982e103da072c0f08bbb0a820e341568e831816222c6f081eb080d07b601382f300ca01cc12183ad02521cdc39c86ff0e9e049c185816582ca2302013c2f30bb6019447887fb12860784237814b0f061ee45978015004e03941068629126906ae349818709d226040d5816f138e0c5444e884303da220218ac601014907b61098088814b176c17983a70e6e1ce437f874f062a190c314886111550096028801d014a037c01281ed15210c8607988a283db009405281ed00e60c84435886d1b3e0c8e237855116190c860cc806505c20bcc62987330e6e27ec37f89f516c225320f6c0251b6a00940328aa5033212fc29984e90d260bcc06881cb0b02152c34787cd131a07b41d34199928a05d632d88a4804b05d401288630123243c17980911222027e46689f4812305240db88b705f2210a012c32100e6027c190807302ea01946c780250606018c10482f3165e09f40f086fb12861aec460406382260e4c2a0847b00c61a14333848c804b01945dd82f3165e0eb412187330e6e1cec4fd86df0dfe1e146118159060609ec012809117ce2ef409484730d86250c42581990ae50c861078174863f212c41d8c9d10a10c6e435883510b62d3459240d18a6613a434983ad0e66)) (q (ReplayFast.packedGroup 6 0x25440f084cf007e01bc18188c7006e255c021830501be0dbc59287330e76265439289fb0f0a0ccc1b083630d1e1a34164817d0a9617dc5d28b570ae6347c09f4037802a00fc0378303118e11ec003895100a2245c4978809120219d400e830501be00dc0de84cf03c20dbc59287330e6e1cec4ca872513f61d343c2833506660d84347868d1a36048410082c90bee0f145d2824f0a3e173c10a8053080500de18280df002a01bc002800712a2245c1b6803704fd010e23d8675037900fe00e8015122e001c4a88051000a1254497890106d20e1c1c8839301be2244429803f04ca1ccc4ca89fb008621cc18188c706661a34122862313d611f44ad404384ca1ccc392807b0e6e1b7c4ca873b099e078403282e71a3a32bc4818b5f01c62964021407b82fe0dca021cba3008501be00a8007000624fa01fc01500a20e4c42983911122245c003895112ae099401bc7390e9e25ba003c051000a0054405801d028a001c07a893f0a66135424580371816376c31f855d07922d5a01bc015000e014407a893f000a1354299848b1a42112c3434007802a01441c98853070e037c002880b003a2c9439980f5127e135431f8dbd118d001600a8051003a252401b807b01be0014456836b0406254401f80f5000e24fc4488533149900fe00a8005115a01ec06f80511292245c4978901003a001c448839510a603ac0e9836b097e022459287330e6e1c944fd86df06c21a34696815902a60b2c0ff80611931001e003807b01be005400288ad06d600dc1f88949003a2e341778bcb0e66256c35d8b95118d001e03d80df002a0014456836b07e2252448b88091202007443980650eb20b9c109840707021ccc39b80e501de188c4ca87250dfe05a4588836104fa09dc0038293007e0962002c07b01be00544a480510cea01bc4a880051c86214c22e85b680df014401b801500de031c49f85330ed2005403d80df129200741b682ef074e1ccc35d8c1880df007400a80510726214c0e9839111220da401b83f112920ea439989fb012601bc4394093802a00740e983a90e6627ec34686230e6e1bfc36f8917129212fc1f88809120201941738caf02d2337c5a78123000e1be457880b90bb60492045c2ef015901ee01b8015122e00744a484bf00a219d403d8951000a07842a8893f01162b1428988e708ba15b43c4898d14160eb413288ad05be224411e82f680f700540288037060a22b404580f5127e1f9c2998e830d0e224468f807b171a214c399869f0601022e00a830500a20da41c5838d10a601ee00a88ad003a03ac0e9803707e2252407683a90e6627ec037c6bb118e2e54042403b92a211bc34c815b161900de00a89571556005448b801d129212fc01b8951003a0c0c0c488c6806f01440118533060a037c00a8949003a00ec18188c7162226543998b2512ca214c423811319de15ec55d8491006e06b201dc015122e255c2e780511012240400e836907220e4c448885305de18340e9808b075500961738217165d008e02e801580a200740a28025004600ec00a84d90066024c1a68cf707e6384c03783db14860a1c737807b012e078462c873313f636f4346868f116e21e4311854b099e0fa46af84a50a260ee406c8d0a812f23040e1888a80f7229c44a80738d163162037c01d028a01440128023002a00cc26c8093069a33dc1f9807b07ca00ec03980df00de0dac4fe8c5901231ccc6de80a280df22a444f87df113a0b1c45388950b9e11bc6de806f0e9220e41fe8541011901ce14e8bbb00e627f40518091099e1e3a048c29d0eea0ddc1ba8843106e02442898679124a0a0459385ff014a1df2039c29d1776227416388a7112a20e4039837b10ee0244289853d0a5619e459380970efa0a8c2ff80a5932a27ec31181968123122c216890b08960f7a039c46f07521624586403389b21a4c5a3834d02c5005601d8023004a014400e80910162005406f807307e203241b580cb014a00cc19188c11622265438e87330f8e2e34578888b150a253a019c36b128622fc01981e1145a09146b340cb86d601cc2f683f106622e54057803302120acc2d68483149a0e545dd829f014e390c5f887328067250c4a380279792316200ac0cb01ee17b41f88015148600cc0f74015802a01cc0b28109031204a4445802704663a0c1388280802b0fc445f811b111200546a58d67048a266208dc5ad04663a0c1eb82710a56378a07bc0a500e62294453889503c21aec3be82e8819701cc2f683f1172a02bc06580f705660054084cb8d0e661cec4fd878517e207842a88adb18fe245200ac90f1286251c6a581e108de170c314801481ef16b42418e8281973b0c45340b1804a02442f6802300a21a4c274866a812300ec012801d012202c2064c073113a229c0f08bfb13a60ba2058c0731b9a050405880a5814a22da058c1410332366c0f0855118fe1df44fd86bb17cd0296039890f03122442048c023041e014203dc5e70cd5018e349806316220662031c9950e3a1ccc3e38d970d1e32dc0534055928a22940b88221109500ee011802500a20d4c015809300a20094011802b003a05141f8803b0bda032c11b824504e20c1403180df06062f840b28333132a1ccc5928225109900ee0288025004600ac00e830501be00ec48789c3122100ee015807306a60c0c01d859f00aa) (q (ReplayFast.packedGroup 6 0x5141b48023005600fc27080010be202bc5b289cf01ea19f41908d831a16122c67b83d307de366c0f08027006e037c04880a6806f0e3401b4027804e22aa000c005007e13840158023003a051400080f50642014c028835919ee28ec686867d080a122a028c005007e000401184e101ea0c84028801d06d2316439989fb15e20154347854b09420fbc03d405587ee22ac646838916650146002803f0056000407a802300a224e4029c05514e90006002803f09c2008c1b4801d028a014c0318c590e6626544fd800119ee0fbc347868d0a96129408e833513a100060318023003a0514015839303e60e1c01f8675000a092c000867d13ae011607a804480c700ac1c380df004600740a2839303e62eec1c88005007e138433a8369168a1ac42f585e50cfa000424583bb00c6079c0fe80d5039d018e42b8835011621c2029c023003a0514015839303e60e1c002803f09c219d41b4886d00a6273c338867d0656342c57440538bca0a6201fc02b00460da4002801d007e014c037804301ba018c4fe8ee90166028a031c4ed0be2018a037c057000a007401f802b06d20fdc1c3839306a6037c0378203126e0d042768d23078101be00e802300560e4c5dd839100a60da44a188c111160bbc5a74053800a007401f802306d20f2c276831901ea080c49b403f8056001401f84ed00a617ac031c66b00ab19f46c1405380460da400e805300aa0374028801d06d2080c7744055800a00ac0118369003a0e1c1c8839301be01541018c590636222445f8733023e251c2f2802080ab034443640538606014400e836904060662028c0231b35010e07981fa807f008c18c801d06d2080c02b8936807717941c4402b8046001407a8697005617ac01d803f064100ee00280230d2e00ac01d85eb133900ee002802b0bd6008c34b803b007e03ca01dc00500461a5c01585eb06d200ec01fc4ed0cd500ee07a88a310d2267c13a402b8086001400e802b0be2008c34b8369139e39342768673015e0d4c06e402b8086008c34b8005003a0da4726848909da0fdc01d802b011a1ac41c780e7011e014c4a78d471a1100ae34b836907322eec015403b80760e14028403b8d2e0da45dd805100571ac41d4873313f600fc0734023800a00ac3498b17000a13cc01586930e0200740118317028a01bc2998087006608a401d80df00c6028a01dc3170ac60e3405b805516221c743e3865b0075021e00284f300561a4c380801d00460da40438395017a0bcc0fe821b06ce073a043c08f00f7196c4aa406f94c6008a015c093000a00ac011831700f6021c407809712ba0da400e806f10aa074c10f407b800a021c2f5802b0046024c43a806f05e600141e8831706d200741ce885500f627841b3895d0e72082431485c50e9e0ae42ce40938cae008a043c0230087195c6c8402b954e008e011800500861a4c244802b1156040c454853309e600740a286290b7a024c0198229114a225403186bb01be1e7404382d081270da400283f7011b058442c402b804600140218693091214cc08184f306d200ac0db8391011e223c4aa887110a2023406a408f9bee31d45e5404386d2008c02180510fc2001400e80930452225404b88ab1b2e07dc3e68399140e2bdc047409787a213cc57182ed044e04bc1ce4093800a008c02180510bd601bc42c800506d2007441c839d13c21ccc4fd8d9700f70f4457182b50b2901be29a8d8280a335144574043800a010c0288329017d01462f5878a8087010c18280df003a001423d84f307ee0144449838f10aa2c9439989fb15e225742f28b65168a21d446482f30d1e0be42a5845a80a300142798b6500a1014e39989fb007d01460288653111a0e3c4274051800a00745928733132a27ec578865310de255417985e5168a230c19a82f9023a2e244a24043860a001427982a719de0e6a01fc65300772bc44aa4023800a13cc1b480fd00460e4434980f5110e1c041778c088047007400280fd06d203d47268c9f117a09b4434835319b6309449b823f1279005607a8886800b007402880151202202448b8007115a00ec02980df06d600144a881e1099e3164399873b0e4a27ec3c283610d1a1a3c2fb82cb174a24742b9400580a2008c01d80150a6600144488a4d007d001600a80510046001466e80e109aa001c456805301be0dac5c684070cb60bbc399887312ae2f2c0214053802a00740a28051000a001c01d802300a600fc562852b1a3e3772029c53309aa3374343848b1216112c6908d1f0aba062c2a481168077007400a8007115a245c404890100a20da401d80df00a625440f084cf18b21ccc39b872513f61b7c1b1836117a21a343478d2d0bee0b2c2a7806f00f62244127839503fe0224429407b854e0a541cb8191074101be07280d702a5014e01d80df000a008c028801d002a001c0a2853309aa3374485805311220e544298117164a03640d44053802a014401f8023000a135466e80e106d2001c45682ef171a101c5e5873310e6010e4ad8dbd1be6231a01fc015000e2ab201dc015122e0074028838d10a6074c00388ad01d600fc4a884cf06d2316439b86df02b2018439d87851a361ccc4fd80231012240401d851f0aaa151201fc01d00a20e340028023000e051429984d519ba242c01bc313022d001e00a891710122404028801d000e) (ReplayFast.packedGroup 6 0x2d9401283cb004e00cc67b83e507de028c015c8ab006e22a2013c005004617c40008025139e33942708027110a1a5c1e88577082e0a0c3c54027800a008c00084e116ca364a012c023000200142708b650be2009407a8cb5064100960118001000a13845b28b3c8003001401185f10056009c2448025007e001401380250002075401184ed16ca007402a8d9b139a0662012c0230056001401384ed16ca33942448025003a00b40228d8d005e0f44571828300763702016c005004e008c2768b65004a0142015c005004617c400083f5004e13b401681d500560f4412f840d00ea11146c1402b80aa014c00e89cd0056066202ac025005602da029c02b0002009c01681d5114e010e00081d513f900ae002802b004d00b60138025003a010c0168d8d008a014646486571129011602289cd1295011632b88a509760aa2021c005004e13b41fa80230be200bc1e8840d09da17c4335803b8aee360a017c027005a00bc4ac8657115100be01686530cb622ba016c005005713b45b28022804f009402b801d028a22f449b8129004e00ac18c8d3903d100ae00280230be213cc349866a804f009402b88bd126e0074011818f004e0c6402182190165009e011800509e6195c5b281fa804b0014011834d19ca08a418180428047001400e81450046009c01584ed004a00bc67b83e507de00b4436887100762fb41ac8e35106a11f42c1403b90e221bc01bc9b119a500b600e8027005600142768025005e051467b83ef005a0bcc4da8733132a27ec625868f0ace2312017c02b004a0014013801d006e00bc436887103c20c0c42c830b01be3ab4578403780762cca017c02b004a00142768027004600bc2f58a75110a04f40d986790b220b6a017c01d004e0c0c6cd82f3136a1ccc4fd8af100f6365a012c005005613b400e8145004a00dc1ac8b2b005d00de0128027006e21b4435830b003a367c10140378056001401784890bca008c01b803f87a2165433c8d82806f007401b82f3136a1ccc4fd8e8d006e007417989b50e6627ec4fa802502e900de01380251b3500be013800500560074012814507ea00bc6da8d9b003a0bcc4da873313f627d40d24025800a00ac013802300020074181803f006e1794671804500a227340128ae3065a379a012c2f31bf60bcc4da87390e9e1cdc37f873313f6265439d894511e20bcc0f085d1043a019c05a805f03be143c0128b2f00fa18044448209057e0b0416782fe80a3007445f82f3013d011600e8005005613b418180270046250c6d688c1169a0eb471a8bba807f21b443589cd10b500de002802b09da008c71a801d0606009c5dd8037007e0bcc64589b5169a251a01fc8bf0f26231201bc9431b5a22d4460402f89da17ac017402d8786253a015c02700560c0c069402b804e001401584e1003a092c07a8045127222f417989b504921cca015c01d0496009c18c80430606015c49b82e51179009e011800103aa008c00284f30d261c0402b824b127a322c45e8303162a03f432d893a8047009c0028023005a00ac457865b00a22562016c027005622bc02b8941003a00140118145005a3642015c01d004e21d4002802309c205140158e371192015c4a08cf707ca0fbc028895d0b7e2562015c027000a008c00e814501ea250401f830301cd009e0158d45004e001402880228057009c00280230056014401b837106fe037c00284e10176362c329831106261de2028c69714e900de002802309c2009c71b801d1b4e07841d48ca70e66152c4ca84a5023a194c19a88c28057161400e8005004613840138e3700ae21a449c88bd03c20ea465387330a9626542548af51279009e0028023003a0514013802b005a00da01fc4e119fe179424483ef151600fc0f2826302763752016c4e10bd62fb453a83d1110a2bdc1ac848f0aea15dc1588417005a045a01bc0271a8900ae59e80278b0a001401184e1003a051401580270bca0fbc5a281e4804f0014011802b006e0c0c013403789c217ac5f68d77065a1e2a015c0f5000a008c2708869005624f42f28b4517ba3712015c2070ca622f464f893a804700ac01b8023115e001402180511b2100de00280230056010c01b805189da05ea017c3d1082610340668079005e1e2a015c01d004600140a2802b00a20d6461283f501ce351427985eb07a200fc5a5405180560014279802300a222bc029810f1c09014e0288875000a00740a2802b05e6008c45784f30cb625642f583d1162e00fc1fa8ae304120d9c1d388550e6a1c545aa405180560014279802300a20de465e837f0fc2072441c4051800a00ac0118051006e014c1d386571b61014e2f283d10b2a180439a87bd0cee144c6c1405180560014279801d028a0fd401b85eb07a22c5c01fc413081a033403c8577124100de0118d4480572cf4011c005004600dc0158697091100de002802309da00ac612803715c60cb46bb4037806e00fc2c28874807f00dc002801d0606008c2768585129623241798b4d075a074c6778854806f0c0c6ca801d006e252c46482f302a100de179801d18fa194c1d38b4d128900ae00e8145000a0c0c01184ed07ea00dc01585eb07a2104c20680cd1aee045403c40378b0a039a015c0e7004f36ac0a38db28047063c1818057117a21a418b82f3191624f46e2818504ae0162000c005003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1934402804f009216ec00883d10822104c2738445088e1a1a008c5d70fdd0026009802f014202ac054864f1456192c407864d100a00240088801103e134c6df87ee809b029c05080ab0152193c515864b101e193440286510fc20134024801107220bf405780b30fb2002c142828906560d442dd85ef19ba1fd433040b3814202ac054864f1456192c40780af0a66004c004801106d2013c0258051095a02c4253881e816312b405080ab0152193c515864d100a19443f0810d00ba29e43fe84bd0fdd02be325880f0ca21f8405080ab07220bf4009801100120e4c3c380a90c9e28ac024804b003607d40ed80af0fb229942568801021a05ca057c0a70c9a201432887e1009a01240098009002208dc142828906a216ec4008660814f1eac4fd868d0c46029c5788030814f013c02685b8814703d43d7408f89de0d0a018c00500623aba035c06b1a0d017626d848c80630c1400288dd00ba253c018864b12ba19344aa8a03105e023c0518661014e139c5bf40a78a6625a45bf40a5821a1232051c7b5131a1eac4ca8303118a192c4ae8b11164a251c42884d51c6901762b1805d11ba028c504864f0e6e24f44f486610c9a16ec4aa83090f820c1c2cc83d90f21028e2b180a3000624f2051c8510c9625742a08393013f158c32f8ac4812f0da46ce4093931a281c39583a707520ccc1b081b1058a03041398d11023102463d5866080bb253c00f805c811f134426084d3129e251c6df8914811b01dc2f4828a811701dc26d834b0272345c18683a302ed022609a84a680c7018c41740878c9a2232042c6511511020e17786610f5a1922040c4370032003c00b83b70915018e002807500c612b43e8864b0ca220cc40b853300f70c1c0ae4063800a2ae4031882b00ea01ec03e883307260e1c408881b1c8620a450484d707de1ccc34f84a080f7001454c807500c6001432f807b0bc22b3c30a869900de1a1203dcacb0009018e002865f00f2205c03d807d1066018c1c88ac480c701f4419807b00f2205c002865f102a02045628075000a0cac0318aca810301f44198079102e00143f9882b06062064040839310220994399873713d219842dd8020810301ec03a8079102e0c2418381930f4627cc248407b905601ec03ec64b000901ee2898075104220cc2a0881103b61edc00240798ca2001203ac0f5104d01ce1b181b90d1d018e183806280df14ac71440018cbe0002033c1db06f60eba031cbd304820f646fe8aef1bda186c2cd405f8a66122a023c49b093204b4023405d89a220ba02ccae3045a09041dc40538ff22524029883080af119c239854480ab094419b405389762542028c2f30bb227c2022ca970c361652021c4750ae500fe1be8ac880771b042cb403791560fbc452402f802200243d1402d81ea00ae49d80238c9a001200ecec7000b00740028001004a19d4011847b005e255c1e8802b112200dc45687e7005a239c22e8dfd04120222015c023000a0004017895707a200ac463801d08f6009433a802d0a56239c299854108ba347c6fe8d6b17760dec567820910e60ea42f0873712b61bfc034402d80460014000802f12ae22144a48033005a2542019c0010056231c4e6801c805f00040128023005e00ec4738533006638e4448403380460014000801d0056231c012803b0a6625444e6894909ae11ec2a08bbb0cea1174289837b04ca1cd437780330336038424783d3157603ac456403380020014011847b0056231c00e80250a6625444e6894909ae19d422e82650e662654019895b125e2404040808306660cd41298251169100ee012802f00022b140008aab004a008c002800109ce00ec71a831d10a500ee01180050002139c01588c7003a33bc42981d307521ccc4ca89fb0d760214019c8eb129100be0008aab06d2000400e8023004a0e1c06f802f11ce14cc33f895118b21ccc39289fb06c21a3414886230bfd00be000802b118e0da400e8023000a00bc4a880b31292135c192848c805f001401184e7000200ac4638025070e037c1c98853003a2c94399899513f62c443478567129100ae011802500020014015802f0066224471d80010056008c23d8025000a0f440198891006e22b43f3801d005e25441ca8853040602244a48209110a37f447340378c3a08f42cd4033800200740028025004600ac017895103c211ec33a82a7060622b401b80330a56117468f80eb007500de18182a7000200740028025004600ac017895103c20f4401b84d7110a123c33f80e1007735ac076403780020c0c4568375003a00140128023005600bc4a88203129100ce0008005004a008c0158ac5005f14cc016c4e712d100ae000895706062aaa013c3870d0d00960008005003a257c011802512a2082c01388c70166252426b8072804f00040b540258046000400284e7004a0f4401588ad004e224411e8d4c804f00040028023004a257c10584e705de009c1d3402b80023b7a013c7350f7a184433b851312d100960008db880470174000c005004617c40008025139e009c0df8005000200740a2802309c200941e58027006633dc1f783e519fe2d94015802d005e01cc1b5837701be00dc07f884e806f33fc0cf80ff10a100be00e8005028a008c00084e116ca00941e58027006633dc1f283ef008600aa016c01d000a0514011800109c2) (ReplayFast.packedGroup 6 0x23520a0c2f30eb20db4399873900a21c944fd874f097a1a34347862700e60d8c28380570ab619243b981058c2602a2066c02d05e617643fb88ed019a243401d86010c2a187407887c3110e1a142818ab7020a0da41c387330e72235439289fb0e9e19240398056819b00b417980cd110e2adc08287330e6e26544fd89e90cc21a343478623017624dc24b833504a904161d38bad06d204f434240cd819a2ada078c12b02460222074c12912d1038615086190575024e17a8682800f001c04940cb800e28ca063c0070d3502a6003873e813b001c362409b800e2d2204cc0a9019502462eb88628113005c00c800f00bd016600c8dde809308dc5244025846e00c2003c025000e192c4994039809e2b3a019c0ab1a1d00960128007800e00cc03c889f0072246c08c8035824e0022003c00500b2012403c889f0122001c3d98785186e02240e581db104621141a88393020a0c240d68307065e00d43984007812201640038033083e107420c809d01360264330864f0c9a171c48d88f9110a2422048c059000e107c20e8419013a026c04c851318ee193c3c0891b13d214f429586610c9a03a42dd85c711f203fc4844059806601e444f841f083a106404e809b0132115c22984c509a2246c4118e2b021a311402e830503b6144c468856f142a2822024c079113e001402484ad099a131426889091236208c086805880932194002804908ae11643308b230f5501262e28006806701240488033123d012600385c10122247c25c80488123247c00280910c9e246a048c119000e170404884ad0091024603c889f009212f426089091046043453c80c68093024422b84551ab9001e011841f0132027420c841d013623e4024890901c2227c00385d701e20bcc177886501a6220a024c04901c2227a024c0050092013c06340498092001401c891b028201666bb80c6809300e448d8005022a040402f804900b2031e32689268093115c0638049117209140fc414188ae115425684ef09ae043c411891f0d66022209fc1190d090036277800c80a7138c029413d8232338209dc5630a0104d62b184fc825f158c2a3412d8ac61582001c55d000504ae293800282531494001412789aa000a092c57b0005048e29b8002824314d4001411f8a76000a08dc4eb000504662998002821f139c00140ff8c2a2b3a05bc61b016d03a600c8017001e1cc2071c0ab009103860008651125d022626881e1186d019601780b90bf61652030c0ab18e501564c689608007000c000864b12a1007e2f78b02803713bc6bb400d87a201dc03f822704722a0c06e4003800a006c43680ff114e0034488801f10561fcc07a80651272000c07081131776056437187b300a9000e00f882b003621b4006891101fe229c4a9800311160e4432f8c3d041201843da87051b5a0702030c01f10560034488801b00aa21b2029c0ab0111003607a893912a603fc4538003111619344a68c430c3a29a2001c01b10da197c4a9864d129a0034001882b1272018446c836d0eb21ccc39b872513f627a4346862301c60b6402a8911110a014c02840e38c2a17fc148836080c3000c49c864d129a197c4a980ff114e0e1c5628e6d05b101562ee8af88037007c767882b01ea24e432f80ff114e254c087805505b2221448887f30bae038c445806102262d9c183830907b2006a030c84d17760182071c391028501861bd8b4280ab20ac07a8939021e03fc453823712a637f430a83d1006224443f985c10cc204643d587b50a82120c4ca89fb131a21345dd83031182321c5178055023a142a02ac6610f6a1ae43d58995160a055c07480e300c2015443f410f81fe229c11b882b0cbe250c029810f0b76029c2f7866112221eac1f3876306061274460411992a603fc4538687004e0e441c9888b02aa2132087c65f105603d449c805312a603fc45385990f162a6c2cb83d7122213fc44586151bc2175c177899b022621345dd837b13d9042626b80b08207022c0088d1681ff000453640f789de25a203dc10d00b90026004807a807b002401e40f380120572060c009018103be0048d4081db00244e240eb80121faa073c009076d0396004843081bb002453b40d9815e0132051c00908f610cc3c38deb1c7e1efa02fc00900161e8c21384310866007c06c80a28017002421384310866051403e87a9000223a402f800b0012037407a87af1cea1ed44c68427086210cc07387bf01ca0a02073c009131a03d42138431086632243c380e5964a0c1448340dd8c961ea206cc56309d60b64040400b8cc200242dd83b70c9a19443bc87990b321764005405f80121e8c1db84ad0996200402f87ae80632c2c018408d811a00c202cc05900610086010803081ab2e5401840d387b600c2068ca7d0061033667d8030819727ac01840c99c6200c2063c263006103061c18030817f167c6cb40bd9ace00c205dcb99006102e65f08030816f0f3401840b595be00c2059cae3006102c65458030815f097401840ab87de00c2054c2610061029e2f18030814317a4018404f8bc200c2026c5b30061012e2d88030809316d4018402f8b5e00c2009c59f07e900462cf83f28013001405580a90142012402586510c96193c3f0880f1456029c02680110cc212b4004810d016205cc2a0853303e9004605080ab0152193c515864b101e)) (q (ReplayFast.packedGroup 6 0xdc00f80ff1806026c04380488027004c44a40db8bb20012032c0db022d00de1e8803700c9037e00088ad09a2130426584d3114a228c44e80df0232221404240df8002319a068ce2d0029010e71380430e6503360e881e3013903261f38b6c8183049c6de40b9823e2e1a02bc0570c91026e02782db0171021e003889480ff052c058405b87a60454247404b824e1232024c10f01d1010e3c68976805f078c0214015802a21ec03c830510ed0056002835f002a2e8455a864b112603d40258886802b001400a864b11261ccc4fd87250c9a223407a868f06c6221c2a5817d16ae00bc002864d111a0124328864f10ee221c06f830910ae034402880b3019a2202024c0c910f2001400a8733132a2bd442b873713d21934328864f111a21dc44380490b821984066807f1101005600281c5000a016c5048837002a1944025c5410192001432f887702da044c04380c11816325c025835d110208dc03f40878a82038a02dc05b0232005202dc00501ea221c043805b0d0e2204087864d111a03a4017408781ea221c0028ea518722c9440a810d01e5016e02d8c0b0181016e00280870097001407188150096016c43d84911d4a03dc3da898d02262c9441b405b8096001404d807d00b6224a04dc005038a00140718815019221e432f868501ee0bd43d586bb01b22222025cddb07b20eec0718815019a012a02dc65105a1012e075887b019221e4078888910fa03dc3d587b3132a1c944fd8751066a0ccc346868f023a012c166854b0a2212ac0be83e506ca2b641ff820100b6026a07bc267000903c60648879000a2c444ca87ab04cd038e00280f11112032443c80e3000e03ce08d848c81e3038c02e40cd819a00142698815095a1234071c005021a3a92066c005099a046406640df809200c2058c4d701610326002865101910366093848a81ab046408780f2812f025c00240d1845a1db2046c0a10119033603e889281930c0c43b40b1815602c404784a08183021c002408f838e04b2017c615035d00a6295848a80370434487801b1289004e0458013005203d4451811b15b900a60028013028a00a44518ac7009a0c343cc401381fa022c009802f092a0fc46b880d4811700040bc402f805e022c26d84e51dc5022e045802f02720d2c19f83a51471022e002802f027203241818103156d00be03c82aa802701dc045808f002600ba05ec2a7072d023605780e2809709142dd86230b42012a026c11b023226ba023c0a714860364072401f8472007a003c551097230443be879d0f56192c330864d0b7627d43e687cb140e1d6c5798333093209142ec83e50b4602f40038db7011a144c026898b0182011a026c1d9181d011e32680bd009a188c343860108ea1912003cc110f5612e4325864d13ea1f345038333048a19842ec85510f961d6c24c83e50b4602f45798007008e144c28b898b0182027a023c00718221eac25c864b0c9a19444fa87cd140e0ccc12286610bb215443e5875b09320f942d180bd0b760134579872b0f8a1df4388865f19f215ac36383f9008e0b0c16482c50c7618d42fd809306d203041b0898b01be065415782d0800f12e460887ab13ea1f345038333048a19842dd85510f961d6c24c85a307ca013431184951d2e1f243be80070ad60fe402383eb05921d0c31d84690bf202a2003c9cd18221eac25c864b0c9a27d43e68a070666091433085d90aa21f2c3ad849907ca168c05e8513000e027a062c2f50d09001e5038af30ca2193432780071152228c40b80f70bae2272003c369070e001a05ec875017a2562060c369071a001e00380de811b1544062403b82de3a0c17a8118805f030409980d080572adc182802b1a9200bc4438c0511a900be002802f00762afc0c8813d0fa900ee0028abf000a0234486802f005a00ac44380cd10d203c4091812b0f8618540a3803a81e300142eb802b110e1fdc4768685070e050446a40cd805a21240158887014e0c0c45e8d4906f600861d380210e650236424802f005a00140158887009e03344348237011a00c44138abf0c2a3524078837b03a61a141d783870e6623544fd868d0c46026405d88bd05f224da066c07d128200b405b8005009e0334017c005157e04bc002813510d21764015888705d600bc0a68685089e1f0c09d88490cbe0dec0a88cd5126e052c486414d825e001409a88690bb200ac44382eb005a197c1b483931092054466a8937121a02ac02780b8825f00b4215843500fa250430a86810d060e4c0974135800a00b401581350bae243411b814c827714bc3ea4135846e221c09a814d121904d611b80310c0201ae23784cd010500be002802d0cbe00ac256802f07ca04d4055890d0276175c237815310d208dc0538351006216645d48601077601ac1fe82df152501c61838070826b197c1f88135011a054c434402f805a055443482370062029c01785fb01710556002802b02a7221c2ec84ad0cc21ed44c68963028501c618480710f5d05464ef8b36811b08dc1a8801f011a0c2405787ae829f1b943da402b800a2afc1c8868300fa250430e802a829b0c24183801f0f5d052e0558b7c818f148c063876e8293130449b41478cbe096c027890d05e6176432f81471c6611bc17a84cd0f6a020c4c6860100ce1a0c1c98848828f013c48685d90fee23b40a08143860a) (q (ReplayFast.packedGroup 6 0x7603c801d112e037c00f87b5131a2c94019812b01ea005400cc07100320092019c01d01d201e406f801f00aa1ed200ec12b00f20c2c44a8079003a0c4c3cc80df003e1eac4ca8b11114a1ed44c680f5002a00cc1d481e103a601cc080403380f20074189879901be007c3d589951622229400080f5002a0da400b83d90066031406c403381ea0054295807106f6003a00ec0f5002a01e41838311040a037c44b801f0f561ed44ca89fb131a2c44452801d03c228241d683a905be0da4734836d01c20a04012c097002d00760938c1c802f00140428009803a002400b8021004a044c01a8071027e124424681a3024a04e2012c021006a01c404f8004802f002400e83050042001401280330e6e27a400b81190b9a1984011802d1226009c25e807b1289005e01280330e6e27a43998005002e12b426684b9012a243a00bc0170009009603180050cbe00842e6802505ea121c504873713d2193433084cd12250096031802100a601dc012808880ef037401b40538042046400285cd085232cc256811b024e198401387ab0f6a26544c68b250606235c58888b080670dec4b040178b9a1982004c303003a005c002864d0066002400280211186001c4a284d700b602f402981db06a201dc0588a2506d2088a029c8c30042001432f802709a2078405d8053012631641d688db05be0dec046802501e2022417a86ce817b01c40898b5880a7014c00240bb800a0da41d480538e6627bc39b40338012008400283030046230c003894509ae014c01940b1860e0c24005873d00bd005e00e80050c9a005a049cb25060e01c4077401790de005c0138009000a13440f08a6500090026010810f0232002200bc017000a0c0c5c14017804213bc08680170232123200bc017004213bc086899b000a001c049807b016201c41328733132a193457a886e81273b240024017804213bc086899b000a197c031830700b6123406a805f0a7a005c06e8092815b074c08f4057800a2274042850311321f7c07a80150a5602b400f87b10e9e015a056c4ad00de01b40754057800a175c17787ab0f6a27ec4c683a7075a0da40da8b5b00ad0176083805c80c3041c08f8492806704240198061038e266c096408f811e129a055c191017902660c8818c803302b400c407382220062038c541003100d61c98018805b134c01a402b96ee030a007c0f5002a051407e80ab0196003a012c53d0205008607a8015800a192c002865f04b6050c002801506da0dbc00c865f0056250408a80f8802b001432f802b05ea00144a08015004a00b4010805105e62adc1d38733132a1c944fd868f00e60d8c28380bb00e20d1c126833501ae026205dc507072600640c08303049a0cd404cc4970db500864348005004a00843e6898d074e0bbc55b806303e100864348021005900564a080050cbe0d7c05d886901f200843e6898d164a0e9c00c82ef002900863468af10c46034c053809905de008412640bb8cbe00ac06d813d13961ccc39b89fb13d21a3457c86610c4603e43c781330c52013c05d413d9282235432f802b06de0db400c82f5002a3142029c4ef00a504ee094848c827306b400c4135819603f2032c52d003100d601a864b123100d62688c7b028a1fd425680650232051401a406598f605142568e350ca201ba025cdbd0f5500d601a804b12160192068c3d501a104ce2658148805700ac49f412f800222b2095cac70009044e08980188247135c6bb4121800e21aa083c1070031047e0908018822b0bd400a403b800200ea080c13d0095002e0868101022a002c0c940198002057a007c019001d045e64a80a10b35003e00b800f0173002c3d1401581720052081c23100290386070801481fb38bc00a403b8076005202cc2a700b103de741801481a7034c00a40f185ee0052074c2a71cdd038e1da801481bb186400a40cb8c2e0052056c395002902ae30f80148143187400a409b84760052046c22f0029021e26d848b135e242c073400d8bde0032029c053015601dc050808d0ea6037203ac0e7091d01be06f881680c70e4400a40419c661eb470b4027804a0014326806f105900960028a99000a2ae403a8023105a018c00287cf103a009430086150c3a186c00a808905de140c02488210bae0c0c40c8661010630543d5846708e626544fd8cab18560cd2012c0750232008c4168063000a1f3c40e8037004e0da41c883931036005440882ef00a2009440987cd0f9208dc4c6872b0e9e00c41d5804106c60d8431485c1039a060c14b82930c8e305421f80ca80c7001454c800500c601d4043881b15e21f344c68023105a01bc08c8651102e258c5278014812f293400a4087800a2b2c00280630b82197c03a806f0076046400a82ef0ca2205c1c38b5b182d01be04b80050cbe0bd403a8813013601bc04383691bee018a04dca990009025e0028a99000a197c17a807500de025c25684cd104225a433f8d6a80df1a146b2806e812f001404b881107262ae204bc0051572076c1b4800500ea0e441c38237002a206c17780ad016620842eb89f0810f001432f8813010e03141b480510009021e002865f00ea01bc30a809300ea150440881db012e204a012c0050d1a18a40288025102500de08c8686803f000445686610b760004456864b115e021412d85d90bae170442c889d0072) (ReplayFast.packedGroup 5 0x2cc34080ab00e1016629586cf01560172027c0390016002401584ef009e027c05680b100520162040c63505aa059a02dc12110b500ee00484db0126025402d40398016028405a80391ada00e40058651010100e60058053016e028401c8005007600dc1b486510177225442c889d1b6201441d384bd0e660304452403b800a002c02980b7014200e400480078ca2225442c889d000e38cc01d88a480b7002426d828700b5024e1898311012a0392005c00b1202192c4824081861a028405a8053061e1e62029c0a1016a014c05d4049823200e4024810f015a02340404027804e194444a4027800e3aa2004c009004d014e184805280173b7c005407f80fe024a048c5d90121002e000800a802f034400b40c39afe005a05ec123002d02ee08b8016817303b400b40a18142005a05bc0d3002d02d607e8016804703dc00b401b8046006a01cc039002d02ce6b280168093012400b4047808e005a058c0ff002d00360068016815b02dc00b40a7814e005a018c031002d02a605a8016808b011400b404f809e005a04fc0b3002d027653c80168137165400b406d80da005a04bc0e3002d025656e80168127221400b408f9806005a046c615002d022e1138016810b186c00b40778b36005a039c96b002d00ae1e880168017002403e88af002e257c419806510ea01bc48c802b02362b74005402b85e617744068e33099a01043d587b114ca18b431389fb0e9e076c0e8802b019a033c082806080df295c00b4065802e029c52182370612014c2cc4063802e35fc0054061802e0c2423d8113060e1ea409a84251afd00ce01988a480b7023c250405581f6042c3cc4053860e039a025c11d1a2900be2b5802f0a9900d601a86848077136c025403380a600ec097806f097a00cc44e40538c521a343e389e9003d00ee01d812f0b9218a4387868c8077022c09784ad00de12e425e84b3113a228c1e880610c521a343e6898d0c962eb46fb88af00760bc201fca830f3100ce097808510b20004006825a805b0274309860701510076016801d026100b625684c5099a005448c805b0015007665c8c8b10ea053c3278661002a171c48c800f801a3b02005c3090e950026004800f000a002c0a2801d060e0c2405c80f5002a0f6412085990b7600b408c8b3f00e100b600e8145060e0c2405c824101ea00541ec85990b76003c0058033000a00b4182803f1685003e07a8015003a0514183830901720014016800b060a026c00483d9001e045c2cc8065025216ec325866113262382004c009003900ce07a801503c202b2016c4ad00b600b2005c145003a0c1c18480b901ea00540058d7f0011)))) (q (q (ReplayFast.packedGroup 4 0x17040138ac7000e01c4016802506d201e45ad806b113900960128651002700240098858804b194444e8025099a007a016c00909de0272012c0030f621d3c3da898d0f561d8c2e0804311321f7c44e88a5004a1334064402780322b1a012c00305de1704664840b005a28d2010c0030b923ac200dc5130049002e0dd800380420004002800b0012000c181801b0232046c026806d061a017a00dc01b0016009c28980710ca2344c44e4031913a010442c40278016000c013803b05ea1a02013c0090a560c3418780e50216030a00dc009001a013a003c07100b9000e0058009000e046408d80a50016001c024800307e2006c013803b006e0da432888a5113a216425e8050804f002c003804900060fc400d80390ca2015c07480ba8037002408c811b00da0134053801b007600c4054803d0135006e0538009023610d409d80e5008e02bc045808080070024005804d0236046401c807b00ba021c18880ab006e00ec0018511094a04dc04c40078072002c0048007004e01bc032805b05ea0244173803500761a04341807106d22cdc66a84b9003500ee042808d011100d629586cf006a01cc1b48b36804f009c003c00909b60254003810d06120c1c03a40078076002426d807f000d00ee005803b001200e403280a705ea011402c8089011a) (ReplayFast.packedGroup 3 0x1c03e805300c1001e00280090006008c003801705d62b1c0108067095a12e426687370ca21bfc44e88a5005602f40148055011e01dc186820900d2225200bc003000e008c2e482f3158e00643288017113900660ed8cd50f6e0da400d40178012028401584ef002e025c01f40078ca20024001810700461724134807d08f622643ef88af0032001c03888a5005a12e444e8031003e11bc1f3862b0c4a1eac3d980830ec61e143098b6d018e00ba011c003001200942e0802305de0dec66a8651113a003442c40238ca20024563802503b62164006889d099a1edc00f85130f6a008c4c68a09112d00960018009020e)) (q (ReplayFast.packedGroup 2 0x140018009000e000402982ef002e0dec2e0810d166e12b405c40018012005c003810d000201f44af81db003221d400789190f6e144c0314017800201f400d895f00fa006c00b800700060074004401b8012001c086807d00e20c1c18480c30145006603e801b0032232200dc303000d00666458002802f) (q (ReplayFast.packedGroup 1 0xe3288009000e000c13480fb02161e64186800a8007194442c8013000600240068011006602fc3e68a0700960cd2003cac70012000408c80f28003) (ReplayFast.packedGroup 0 0x1ea0054002800300120434000811b0171)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h56 h58 h63 h89
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),Z1843,Z2753⟩,⟨⟨Z261,Z4005,Z261,Z261⟩,Z999,(R Z2139 u41 41),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z476,Z4097,Z476,Z476⟩,(R (R Z1234 u96 96) u120 120),Z2275,Z3512⟩,⟨Z605,Z1525,Z2484,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,(R u37 Z1885 37),Z2799⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R (R Z2217 u105 105) u123 123),Z3322⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,(R u89 Z1317 89),Z2347,Z3578⟩,⟨Z696,(R (R Z1602 u96 96) u127 127),Z2601,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,(R u37 Z1912 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1128,Z2233,Z3372⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,(R u89 Z1381 89),Z2374,Z3632⟩,⟨(R u71 Z740 71),Z1726,(R u56 Z2652 56),Z3880⟩⟩,⟨⟨⟨Z159,Z3986,Z159,Z159⟩,Z952,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z440,Z4063,Z440,Z440⟩,(R u32 Z1184 32),Z2257,Z3436⟩,⟨Z580,(R (R (R Z1469 u25 25) u31 31) u61 61),(R Z2432 u127 127),Z3708⟩,⟨(R u32 Z777 32),Z1762,Z2676,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1853,(R u56 Z2764 56)⟩,⟨⟨Z284,Z4009,Z284,Z284⟩,Z1019,Z2161,(R Z3210 u122 122)⟩,⟨⟨Z480,Z4103,Z480,Z480⟩,(R u121 (R u89 Z1271 89) 121),(R (R Z2299 u41 41) u61 61),Z3521⟩,⟨Z635,Z1534,Z2541,Z3764⟩⟩,⟨⟨⟨Z61,Z3952,Z61,Z61⟩,Z895,(R u101 Z1891 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u71 Z327 71),Z4028,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1082,(R Z2221 u123 123),Z3326⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,Z1325,Z2359,Z3595⟩,⟨Z702,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2618 u49 49) u59 59),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R u101 Z1936 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),Z2238,Z3386⟩,⟨⟨Z551,Z4144,Z551,Z551⟩,Z1424,Z2379,Z3652⟩,⟨Z754,Z1735,Z2656,Z3884⟩⟩,⟨⟨⟨Z179,Z3990,Z179,Z179⟩,Z970,(R u56 Z2025 56),Z3098⟩,⟨⟨Z451,Z4083,Z451,Z451⟩,Z1194,Z2261,Z3445⟩,⟨Z587,Z1500,Z2444,Z3724⟩,⟨Z791,Z1787,Z2683,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,Z1867,(R u56 Z2768 56)⟩,⟨⟨(R Z295 u69 69),Z4014,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R (R Z2168 u105 105) u122 122),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z484,Z4107,Z484,Z484⟩,(R u121 (R u89 Z1279 89) 121),(R (R Z2325 u105 105) u125 125),Z3527⟩,⟨Z652,Z1544,Z2583,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R u101 Z1898 101),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z332 71),Z4034,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1102,Z2225,Z3331⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,Z1341,Z2366,Z3613⟩,⟨(R u7 Z707 7),Z1659,(R (R Z2642 u113 113) u123 123),Z3862⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z932,Z1958,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z369 71),Z4054,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2242,Z3397⟩,⟨⟨Z564,Z4150,Z564,Z564⟩,Z1434,(R u63 Z2388 63),Z3658⟩,⟨(R u32 Z768 32),Z1752,(R u56 Z2660 56),Z3896⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,Z976,Z2029,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u32 Z1199 32),Z2265,Z3469⟩,⟨Z593,(R u32 Z1504 32),(R Z2460 u64 64),Z3746⟩,⟨(R Z805 u96 96),Z1813,Z2693,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,(R u37 Z1873 37),Z2788⟩,⟨⟨(R u7 Z306 7),Z4020,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1041,(R (R Z2191 u41 41) u59 59),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,Z1305,Z2336,Z3572⟩,⟨Z670,(R Z1549 u96 96),(R (R Z2591 u113 113) u122 122),Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3962,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,Z1905,(R u56 Z2869 56)⟩,⟨⟨(R u7 Z338 7),Z4039,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1123,Z2229,Z3339⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2370,Z3617⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),Z3868⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,Z943,(R u37 (R u7 Z1974 7) 37),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z415 65),Z4058,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),Z2252,Z3428⟩,⟨⟨(R Z572 u28 28),Z4156,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1441 u96 96),(R u63 Z2401 63),Z3666⟩,⟨Z773,Z1758,(R u56 Z2665 56),Z3900⟩⟩,⟨⟨⟨Z188,Z4000,Z188,Z188⟩,(R Z992 u28 28),(R Z2061 u120 120),Z3198⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1220,Z2270,Z3505⟩,⟨Z597,(R u32 Z1513 32),Z2477,Z3756⟩,⟨(R Z810 u96 96),Z1824,(R (R Z2722 u49 49) u61 61),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z840 65),Z1844,(R u56 Z2754 56)⟩,⟨⟨Z264,Z4006,Z264,Z264⟩,Z1010,Z2154,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z477,Z4098,Z477,Z477⟩,(R u121 (R u89 Z1265 89) 121),Z2276,Z3514⟩,⟨Z609,Z1531,Z2485,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨(R u71 Z320 71),Z4025,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R Z2218 u105 105),Z3323⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,(R u89 Z1319 89),Z2354,Z3579⟩,⟨Z699,(R (R Z1603 u96 96) u127 127),Z2604,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z911,(R u101 Z1932 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,Z2234,Z3382⟩,⟨⟨Z545,Z4140,Z545,Z545⟩,(R Z1392 u123 123),Z2375,Z3644⟩,⟨(R u71 Z742 71),Z1727,(R u56 Z2653 56),Z3881⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,Z958,Z2011,Z3095⟩,⟨⟨Z441,Z4079,Z441,Z441⟩,(R u32 Z1187 32),Z2258,Z3437⟩,⟨Z581,(R (R (R Z1470 u25 25) u31 31) u61 61),Z2435,Z3716⟩,⟨(R u32 Z778 32),Z1763,Z2677,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,Z1864,(R u56 Z2765 56)⟩,⟨⟨Z287,Z4010,Z287,Z287⟩,Z1020,(R (R Z2164 u105 105) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,(R u121 (R u89 Z1274 89) 121),(R u101 Z2304 101),Z3522⟩,⟨Z644,Z1535,Z2560,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,(R u101 Z1892 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z328 71),Z4029,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1087,(R (R Z2222 u105 105) u123 123),Z3327⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,Z1326,Z2361,Z3596⟩,⟨Z703,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2619 u59 59),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3972,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R u101 Z1937 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),Z2239,Z3388⟩,⟨⟨Z553,Z4145,Z553,Z553⟩,Z1428,Z2382,Z3653⟩,⟨Z758,Z1749,Z2657,Z3885⟩⟩,⟨⟨⟨Z181,Z3991,Z181,Z181⟩,Z971,Z2026,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,(R u56 Z1195 56),Z2262,Z3446⟩,⟨Z588,(R u32 Z1501 32),(R Z2456 u64 64),Z3733⟩,⟨Z795,Z1788,Z2687,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,Z875,Z1868,(R u56 Z2769 56)⟩,⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,(R Z2169 u122 122),Z3302⟩,⟨⟨Z485,Z4108,Z485,Z485⟩,(R u121 (R u89 Z1280 89) 121),Z2329,Z3528⟩,⟨Z653,Z1545,Z2586,Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,(R u101 Z1899 101),(R u63 Z2824 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4036,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,Z2226,Z3333⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,(R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59),Z2367,Z3614⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),Z3863⟩⟩,⟨⟨⟨Z152,Z3977,Z152,Z152⟩,Z935,(R u37 (R u7 Z1962 7) 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2243,Z3424⟩,⟨⟨(R Z569 u28 28),Z4151,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1435,Z2389,Z3661⟩,⟨(R u32 Z770 32),Z1753,Z2662,Z3897⟩⟩,⟨⟨⟨Z185,Z3996,Z185,Z185⟩,Z977,(R u56 Z2030 56),(R Z3104 u122 122)⟩,⟨⟨Z456,Z4088,Z456,Z456⟩,(R u56 (R u32 Z1200 32) 56),Z2266,Z3500⟩,⟨Z594,Z1508,(R Z2461 u64 64),Z3752⟩,⟨(R Z807 u96 96),Z1814,Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,(R u37 Z1875 37),Z2796⟩,⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R (R Z2193 u41 41) u59 59),Z3318⟩,⟨⟨Z490,Z4114,Z490,Z490⟩,(R (R Z1309 u25 25) u28 28),Z2340,Z3574⟩,⟨Z678,(R Z1550 u96 96),(R (R Z2592 u113 113) u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3963,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R u37 Z1906 37),(R u56 Z2871 56)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1124,Z2230,Z3341⟩,⟨⟨Z535,Z4134,Z535,Z535⟩,(R u89 Z1369 89),Z2371,Z3618⟩,⟨(R u7 Z723 7),Z1712,Z2647,Z3873⟩⟩,⟨⟨⟨Z156,Z3982,Z156,Z156⟩,Z945,(R u101 (R u71 Z1988 71) 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4059,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,(R u71 Z1175 71),Z2253,Z3430⟩,⟨⟨Z573,Z4159,Z573,Z573⟩,(R Z1442 u96 96),Z2404,Z3668⟩,⟨(R u32 Z774 32),Z1759,(R u56 Z2666 56),Z3901⟩⟩,⟨⟨⟨Z189,Z4001,Z189,Z189⟩,(R Z995 u28 28),Z2117,Z3199⟩,⟨⟨Z470,Z4092,Z470,Z470⟩,(R (R Z1230 u96 96) u120 120),Z2271,Z3508⟩,⟨Z598,(R u32 Z1514 32),Z2480,Z3757⟩,⟨Z811,Z1831,(R u101 Z2729 101),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3928,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u89 (R u65 Z845 65) 89),Z1847,(R u56 Z2755 56)⟩,⟨⟨Z267,Z4007,Z267,Z267⟩,Z1017,Z2156,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R u121 (R u89 Z1268 89) 121),(R u37 Z2278 37),Z3515⟩,⟨(R Z621 u5 5),Z1532,Z2486,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3950,(R u1 Z43 1),(R u1 Z43 1)⟩,Z892,(R u101 Z1889 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z321 71),Z4026,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R (R Z2219 u105 105) u123 123),Z3324⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,(R u89 Z1320 89),Z2356,Z3589⟩,⟨Z700,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2615 u49 49) u59 59),Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3969,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R u101 Z1933 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4045,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2235,Z3384⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,Z1422,Z2376,Z3645⟩,⟨(R u71 Z746 71),Z1728,(R u56 Z2654 56),Z3882⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,Z964,Z2022,Z3096⟩,⟨⟨Z443,Z4080,Z443,Z443⟩,(R u56 (R u32 Z1191 32) 56),Z2259,Z3439⟩,⟨Z582,(R (R (R Z1473 u25 25) u31 31) u61 61),Z2437,Z3719⟩,⟨Z780,Z1765,Z2681,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,Z1865,(R u56 Z2766 56)⟩,⟨⟨Z290,Z4011,Z290,Z290⟩,Z1021,(R (R Z2166 u105 105) u122 122),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z482,Z4105,Z482,Z482⟩,(R u121 (R u89 Z1276 89) 121),(R u101 Z2311 101),Z3524⟩,⟨(R Z646 u69 69),Z1536,(R Z2564 u49 49),Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,(R u101 Z1895 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z330 71),Z4031,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1098,Z2223,Z3328⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,Z1328,Z2362,Z3599⟩,⟨Z704,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2630,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3973,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R u101 Z1938 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),Z2240,Z3390⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,Z1429,Z2383,Z3654⟩,⟨(R u32 Z761 32),Z1750,(R u56 Z2658 56),Z3886⟩⟩,⟨⟨⟨Z182,Z3992,Z182,Z182⟩,Z973,(R u56 Z2027 56),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u32 Z1196 32),Z2263,Z3449⟩,⟨Z591,(R u32 Z1502 32),(R Z2458 u64 64),Z3735⟩,⟨Z797,Z1791,Z2688,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,Z1869,Z2784⟩,⟨⟨(R u7 Z304 7),Z4017,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,Z2170,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,(R u89 Z1282 89),Z2330,Z3564⟩,⟨Z654,Z1546,(R (R Z2588 u113 113) u122 122),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,(R u101 Z1901 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,Z1120,Z2227,Z3335⟩,⟨⟨Z523,Z4129,Z523,Z523⟩,(R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59),Z2368,Z3615⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3864⟩⟩,⟨⟨⟨Z153,Z3978,Z153,Z153⟩,Z938,(R u37 (R u7 Z1971 7) 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),Z2250,Z3425⟩,⟨⟨(R Z570 u28 28),Z4153,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1436,(R u63 Z2392 63),Z3663⟩,⟨Z771,Z1754,Z2663,Z3898⟩⟩,⟨⟨⟨Z186,Z3997,Z186,Z186⟩,Z982,(R u56 Z2031 56),Z3158⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,(R u56 Z1201 56),Z2268,Z3501⟩,⟨Z595,(R u32 Z1511 32),Z2464,Z3754⟩,⟨(R Z808 u96 96),Z1817,(R u37 Z2710 37),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,Z880,(R u37 Z1879 37),Z2797⟩,⟨⟨(R u7 Z316 7),Z4022,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1053,(R (R Z2194 u41 41) u59 59),Z3319⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,(R u89 Z1315 89),Z2342,Z3575⟩,⟨Z689,(R Z1552 u96 96),(R Z2593 u122 122),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3964,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R u37 Z1907 37),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1126,Z2231,Z3351⟩,⟨⟨Z538,Z4135,Z538,Z538⟩,Z1375,Z2372,Z3619⟩,⟨(R u71 Z736 71),Z1723,(R u56 Z2648 56),Z3874⟩⟩,⟨⟨⟨Z157,Z3983,Z157,Z157⟩,Z947,(R u101 (R u71 Z1997 71) 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z424 65),Z4060,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2254,Z3432⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,(R Z1445 u96 96),Z2409,Z3670⟩,⟨(R u32 Z775 32),Z1760,Z2667,Z3902⟩⟩,⟨⟨⟨Z247,Z4003,Z247,Z247⟩,(R Z996 u28 28),Z2135,Z3200⟩,⟨⟨Z472,Z4093,Z472,Z472⟩,(R (R Z1232 u96 96) u120 120),Z2272,Z3509⟩,⟨Z599,(R u32 Z1515 32),Z2482,Z3758⟩,⟨(R u1 Z814 1),Z1839,(R u101 Z2736 101),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u89 (R u65 Z851 65) 89),Z1848,(R u56 Z2757 56)⟩,⟨⟨(R Z269 u5 5),Z4008,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1018,Z2158,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R u121 (R u89 Z1270 89) 121),(R u37 Z2291 37),Z3519⟩,⟨Z631,Z1533,Z2487,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R u101 Z1890 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z322 71),Z4027,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R (R Z2220 u105 105) u123 123),Z3325⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,(R u89 Z1322 89),Z2358,Z3591⟩,⟨Z701,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2616 u49 49) u59 59),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,(R u101 Z1934 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z360,Z4047,Z360,Z360⟩,(R u7 Z1139 7),Z2236,Z3385⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,Z1423,Z2377,Z3651⟩,⟨(R u71 Z749 71),Z1730,Z2655,Z3883⟩⟩,⟨⟨⟨Z164,Z3989,Z164,Z164⟩,Z969,(R u56 Z2023 56),Z3097⟩,⟨⟨Z444,Z4082,Z444,Z444⟩,(R u32 Z1193 32),Z2260,Z3443⟩,⟨Z586,(R Z1497 u125 125),Z2442,Z3722⟩,⟨Z785,Z1773,Z2682,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,Z1866,(R u56 Z2767 56)⟩,⟨⟨Z291,Z4012,Z291,Z291⟩,Z1022,(R (R Z2167 u105 105) u122 122),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z483,Z4106,Z483,Z483⟩,(R u121 (R u89 Z1277 89) 121),(R u101 Z2317 101),Z3525⟩,⟨(R Z651 u69 69),Z1543,Z2579,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,(R u101 Z1896 101),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z331 71),Z4032,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1100,Z2224,Z3330⟩,⟨⟨Z515,Z4126,Z515,Z515⟩,(R Z1340 u122 122),Z2365,Z3602⟩,⟨Z705,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2641 u113 113) u123 123),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,(R u101 Z1939 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z368 71),Z4053,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),Z2241,Z3395⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,Z1430,(R u63 Z2385 63),Z3656⟩,⟨(R u32 Z764 32),Z1751,(R u56 Z2659 56),Z3895⟩⟩,⟨⟨⟨Z183,Z3993,Z183,Z183⟩,Z974,(R u56 Z2028 56),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z454,Z4086,Z454,Z454⟩,(R u56 (R u32 Z1197 32) 56),Z2264,Z3452⟩,⟨Z592,(R u32 Z1503 32),(R Z2459 u64 64),Z3742⟩,⟨Z802,Z1799,Z2689,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,Z1870,Z2786⟩,⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1032,Z2177,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z487,Z4111,Z487,Z487⟩,Z1288,Z2333,Z3570⟩,⟨Z657,(R Z1547 u96 96),(R (R Z2589 u113 113) u122 122),Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3961,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R u101 (R Z1904 u69 69) 101),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z335 7),Z4038,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1121,Z2228,Z3337⟩,⟨⟨Z526,Z4132,Z526,Z526⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2369,Z3616⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨Z154,Z3980,Z154,Z154⟩,Z940,(R u37 (R u7 Z1973 7) 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),Z2251,Z3427⟩,⟨⟨(R Z571 u28 28),Z4155,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1440,(R u63 Z2394 63),Z3665⟩,⟨(R u32 Z772 32),Z1755,(R u56 Z2664 56),Z3899⟩⟩,⟨⟨⟨Z187,Z3999,Z187,Z187⟩,(R Z991 u28 28),(R Z2060 u120 120),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z467,Z4090,Z467,Z467⟩,(R u56 (R u32 Z1202 32) 56),Z2269,Z3503⟩,⟨Z596,(R u32 Z1512 32),Z2475,Z3755⟩,⟨(R Z809 u96 96),Z1818,(R u37 Z2716 37),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,Z881,(R u37 Z1880 37),Z2798⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4023,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R Z2195 u59 59),Z3321⟩,⟨⟨Z494,Z4116,Z494,Z494⟩,(R u89 Z1316 89),Z2344,Z3577⟩,⟨Z694,(R (R Z1601 u96 96) u127 127),Z2594,Z3828⟩⟩,⟨⟨⟨Z87,Z3966,Z87,Z87⟩,Z909,(R u37 Z1908 37),(R u56 Z2878 56)⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1127,Z2232,Z3353⟩,⟨⟨Z540,Z4137,Z540,Z540⟩,(R u89 Z1378 89),Z2373,Z3620⟩,⟨(R u71 Z739 71),Z1724,Z2651,Z3875⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,Z948,(R u101 (R u71 Z1999 71) 101),Z3052⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4062,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1182,Z2255,Z3434⟩,⟨⟨Z577,Z4165,Z577,Z577⟩,Z1447,Z2421,Z3707⟩,⟨Z776,Z1761,Z2675,Z3903⟩⟩,⟨⟨⟨Z259,Z4004,Z259,Z259⟩,Z998,(R u58 Z2136 58),Z3204⟩,⟨⟨Z473,Z4094,Z473,Z473⟩,(R (R Z1233 u96 96) u120 120),Z2274,Z3510⟩,⟨Z602,(R u32 Z1516 32),Z2483,Z3759⟩,⟨(R u1 Z817 1),Z1842,(R (R Z2748 u113 113) u125 125),Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
