import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879686289) (lf 66527500755045) (lf 98966247473176)) (node (lf 11879587985) (lf 12685058205) (lf 16040960233) (lf 125356540198966)) (node (lf 14966579355) (lf 7315497029) (lf 8523849825) (lf 14966579355)) (node (lf 100617059360931) (lf 12765696389844770185242) (lf 3490135) (lf 100617059360931))) (node (node (lf 319495) (lf 103366241058964) (lf 16712016101) (lf 126454307012636)) (node (lf 12147925125) (lf 12819292319) (lf 1007715) (lf 16912449603)) (node (lf 15100813465) (lf 1712335) (lf 3244303) (lf 15100813465)) (node (lf 1044928033423917192) (lf 69825498701911) (lf 3506535) (lf 1044928033423917192))) (node (node (lf 110511187435657) (lf 3691421721) (lf 68726792478765) (lf 138549740404776)) (node (lf 720660063086346376) (lf 565315) (lf 7986798679) (lf 15435874383)) (node (lf 55528894341157) (lf 1777813) (lf 3408169) (lf 55528894341157)) (node (lf 59926403964941) (lf 1013431976714764448) (lf 3416479) (lf 59926403964941))) (node (node (lf 647215) (lf 1548349) (lf 139104127590605) (lf 109963242962996)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 114852565098911132447113276) (lf 138553498501216)) (node (lf 8412526040113757855906) (lf 48934106505241) (lf 3244351) (lf 8412526040113757855906)) (node (lf 11745452199) (lf 127558718357668) (lf 12483354682) (lf 11745452199)))) (node (node (node (lf 10872733828) (lf 1450153) (lf 66527500754985) (lf 10201194520)) (node (lf 1220629) (lf 16980091037) (lf 16040927409) (lf 139650191573046)) (node (lf 1318945) (lf 15906513101) (lf 3162371) (lf 1318945)) (node (lf 8486322024707295297670) (lf 68725718491165) (lf 3375457) (lf 8486322024707295297670))) (node (node (lf 1630343) (lf 103366241058964) (lf 16712016041) (lf 94569274638376)) (node (lf 47832447000599) (lf 140200551866543) (lf 8121131109) (lf 13422477384)) (node (lf 11208532131) (lf 1712209) (lf 3490067) (lf 11208532131)) (node (lf 32438747504683) (lf 1843297) (lf 3482023) (lf 32438747504683))) (node (node (lf 7379454313395251101828) (lf 8120623129) (lf 68726792233005) (lf 109962706092076)) (node (lf 972865490711134344) (lf 55530236715013) (lf 16712007896) (lf 16912449615)) (node (lf 99517145063587) (lf 14832836757) (lf 3375413) (lf 99517145063587)) (node (lf 97318390292645) (lf 6913040483) (lf 3359103) (lf 97318390292645))) (node (node (lf 1695889) (lf 33539064438813) (lf 69826438324327) (lf 123157382692916)) (node (lf 88521223348365) (lf 114912455598217) (lf 16980345020) (lf 138553766936676)) (node (lf 1368103) (lf 66526426767385) (lf 3408201) (lf 1368103)) (node (lf 16040452263) (lf 108203214782563847118798918) (lf 704519) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 3959857203) (lf 57731139051561) (lf 125354526933016)) (node (lf 29139004497941) (lf 69823216705583) (lf 15906513073) (lf 123157785346106)) (node (lf 10805829785) (lf 13758931085) (lf 3350935) (lf 10805829785)) (node (lf 92919941079177) (lf 139103322218653) (lf 3424613) (lf 92919941079177))) (node (node (lf 40134926016521) (lf 93696104730988573316399126) (lf 109412288176133265261609002) (lf 109962437656616)) (node (lf 1253401) (lf 12819341489) (lf 7852564533) (lf 136352864600136)) (node (lf 1351717) (lf 15101206733) (lf 3490077) (lf 1351717)) (node (lf 10994736874783114616866) (lf 123710025212113) (lf 3473779) (lf 10994736874783114616866))) (node (node (lf 24740957888517) (lf 8120508441) (lf 139104127639781) (lf 123156845821996)) (node (lf 50031738724379) (lf 15369576645) (lf 16712007896) (lf 15033172054)) (node (lf 99517413531813) (lf 12618104422856315822150) (lf 3408183) (lf 99517413531813)) (node (lf 130304812884133) (lf 1876069) (lf 3211649) (lf 130304812884133))) (node (node (lf 1695903) (lf 68723570810909) (lf 16040943847) (lf 138550545711156)) (node (lf 8117414157133615939724) (lf 647245) (lf 69826438225983) (lf 139653412798566)) (node (lf 56628540203047) (lf 16711885001) (lf 3244363) (lf 56628540203047)) (node (lf 26941055115281) (lf 131407277777063) (lf 16643981319) (lf 26941055115281)))) (node (node (node (lf 11074183301) (lf 3959840787) (lf 16712016103) (lf 139648178307096)) (node (lf 99516071190661) (lf 12819325103) (lf 130857723101360) (lf 139650460008506)) (node (lf 10805813393) (lf 663631) (lf 3547567) (lf 10805813393)) (node (lf 128104984289445) (lf 139103053652125) (lf 3359079) (lf 128104984289445))) (node (node (lf 92918464454789) (lf 12752183446) (lf 130857723322538) (lf 123156577386536)) (node (lf 88520954929289) (lf 12752224416) (lf 8121147447) (lf 1695830)) (node (lf 55528894275619) (lf 14027399313) (lf 3457315) (lf 55528894275619)) (node (lf 1053944579064430763) (lf 123709890961617) (lf 3187075) (lf 1053944579064430763))) (node (node (lf 918828891648401540) (lf 104466222637226) (lf 15906676909) (lf 138550008840236)) (node (lf 15944730714125) (lf 1026932878649892996) (lf 8523833403) (lf 17046683734)) (node (lf 125906229469349) (lf 1777753) (lf 3440955) (lf 125906229469349)) (node (lf 8707709976289488437388) (lf 107598678058756990325784612) (lf 11275395112) (lf 8707709976289488437388))) (node (node (lf 82209907429036952849055752) (lf 12685107357) (lf 17114718383) (lf 12214460470)) (node (lf 12819112095) (lf 1695949) (lf 17114710206) (lf 12819112095)) (node (lf 127004935774371) (lf 136904298930329) (lf 3359063) (lf 127004935774371)) (node (lf 1450159) (lf 127558852591782) (lf 17046757502) (lf 1450159))))) (node (node (node (node (lf 1106053) (lf 1450157) (lf 57731273498697) (lf 100065759117336)) (node (lf 14027202705) (lf 16980091061) (lf 16040960209) (lf 126456051843126)) (node (lf 12819095703) (lf 100344827939109294114897932) (lf 8523817057) (lf 12819095703)) (node (lf 127005875298467) (lf 1810525) (lf 3539287) (lf 127005875298467))) (node (node (lf 1122439) (lf 12617949348) (lf 15638241481) (lf 136349911810076)) (node (lf 1237015) (lf 17114325175) (lf 1007667) (lf 17046683715)) (node (lf 15100813457) (lf 1695943) (lf 3326223) (lf 15100813457)) (node (lf 1044931881915957384) (lf 140202833862815) (lf 3539307) (lf 1044931881915957384))) (node (node (lf 110512261177481) (lf 8120623157) (lf 68726792429645) (lf 139649252048936)) (node (lf 7969714099905612644488) (lf 811075) (lf 7986798647) (lf 15436734566)) (node (lf 55528357404677) (lf 1810629) (lf 3522857) (lf 55528357404677)) (node (lf 90673421238059478307651620) (lf 1013431976714698912) (lf 3441021) (lf 90673421238059478307651620))) (node (node (lf 9961593105864873607174) (lf 33539064504365) (lf 139104127393965) (lf 12080242740)) (node (lf 85837127663780156267462668) (lf 99135754527527676485877828) (lf 139104127525053) (lf 139653010145376)) (node (lf 8412490009117514285188) (lf 66526426882073) (lf 3547567) (lf 8412490009117514285188)) (node (lf 12819226795) (lf 129757741613220) (lf 13422878792) (lf 12819226795)))) (node (node (node (lf 1089541) (lf 11879653521) (lf 57731273269289) (lf 13892780056)) (node (lf 15944596496403) (lf 9298010295745849426076) (lf 16040730801) (lf 109963645616186)) (node (lf 53328528777241) (lf 14027432077) (lf 3195139) (lf 53328528777241)) (node (lf 1384489) (lf 15101305037) (lf 3514795) (lf 1384489))) (node (node (lf 1122313) (lf 1499191) (lf 15638012073) (lf 98967321215016)) (node (lf 100615985504407) (lf 140200551833775) (lf 8121131061) (lf 123158724870216)) (node (lf 11476967587) (lf 53331750395977) (lf 3522835) (lf 11476967587)) (node (lf 32438613270563) (lf 6510338129) (lf 3359091) (lf 32438613270563))) (node (node (lf 7379454317793297612932) (lf 3557105689) (lf 15906726117) (lf 11543371820)) (node (lf 972865490711117960) (lf 11953832472922519257092) (lf 2040040) (lf 16913129596)) (node (lf 125905424130211) (lf 14564237461) (lf 3473717) (lf 125905424130211)) (node (lf 130304007577771) (lf 7181475939) (lf 3383707) (lf 130304007577771))) (node (node (lf 1302663) (lf 68723570860077) (lf 69826438291503) (lf 125356405981236)) (node (lf 121506572181645) (lf 8560262142083443769540) (lf 139104060407996) (lf 139653278580836)) (node (lf 56627600613411) (lf 15101272265) (lf 3457353) (lf 56627600613411)) (node (lf 16040583343) (lf 108203214782563847118798886) (lf 15033491552) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 3557187603) (lf 66527500509225) (lf 126454038577176)) (node (lf 29139004465157) (lf 69823216705567) (lf 15638077617) (lf 126456320278586)) (node (lf 15100813471) (lf 15906611405) (lf 3416479) (lf 15100813471)) (node (lf 128104447402149) (lf 16980353229) (lf 3457381) (lf 128104447402149))) (node (node (lf 40134926082057) (lf 105015642742935) (lf 16040960235) (lf 11274936360)) (node (lf 1677910025) (lf 12819341473) (lf 8523817079) (lf 138551887888456)) (node (lf 24741763391523) (lf 14027432081) (lf 3522845) (lf 24741763391523)) (node (lf 129204361715875) (lf 123710025212065) (lf 3506547) (lf 129204361715875))) (node (node (lf 42334217805837) (lf 94905178124558541550665770) (lf 139104127639725) (lf 125355869110316)) (node (lf 10604478619) (lf 13490495621) (lf 8523849851) (lf 15435874390)) (node (lf 95119098552453) (lf 12618104422856315822102) (lf 3424567) (lf 95119098552453)) (node (lf 6936768500368374268044) (lf 107598678076773038304280644) (lf 3244417) (lf 6936768500368374268044))) (node (node (lf 1695919) (lf 68723570745373) (lf 17114718443) (lf 139650057355316)) (node (lf 4228112411) (lf 745551) (lf 115457101795695841518534718) (lf 138555109113976)) (node (lf 88858040197222780681601030) (lf 14564270233) (lf 3293515) (lf 88858040197222780681601030)) (node (lf 11879702701) (lf 130857454854342) (lf 16644104312) (lf 11879702701)))) (node (node (node (lf 13221798021) (lf 1482805) (lf 15638257865) (lf 92369446043676)) (node (lf 10268876933) (lf 12819325087) (lf 130857454665904) (lf 704579)) (node (lf 15100813469) (lf 647239) (lf 3383707) (lf 15100813469)) (node (lf 792726454291169416) (lf 1135030266232406172) (lf 3408231) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 12282282134) (lf 1941613) (lf 125355600674856)) (node (lf 119307817394327) (lf 104466222547104) (lf 8523800679) (lf 15034081376)) (node (lf 29140078370853) (lf 15101206673) (lf 3522851) (lf 29140078370853)) (node (lf 1053944579064422562) (lf 123709890896033) (lf 3219847) (lf 1053944579064422562))) (node (node (lf 918828892453707908) (lf 104466222637210) (lf 16980484301) (lf 139649520484396)) (node (lf 51129237069845) (lf 56630687899719) (lf 8255266875) (lf 125359358771296)) (node (lf 125905424130181) (lf 53332287348809) (lf 3473723) (lf 125905424130181)) (node (lf 7449468967) (lf 107598678076773038304034852) (lf 11543830572) (lf 7449468967))) (node (node (lf 10805715081) (lf 16980091067) (lf 140203773485287) (lf 13893025846)) (node (lf 14966595743) (lf 1925325) (lf 17114579134) (lf 14966595743)) (node (lf 100617059377319) (lf 136903761928345) (lf 3408215) (lf 100617059377319)) (node (lf 11879686313) (lf 1071984270166769830) (lf 85772107743256) (lf 11879686313))))) (node (node (node (node (lf 1335429) (lf 11879686289) (lf 57731273498665) (lf 102264782405656)) (node (lf 7674638256168252833928) (lf 12684992669) (lf 16040960177) (lf 136351656640566)) (node (lf 14966579351) (lf 14027432133) (lf 8389599329) (lf 14966579351)) (node (lf 127005875364007) (lf 68725718605853) (lf 3359067) (lf 127005875364007))) (node (node (lf 1237127) (lf 12617949332) (lf 15638241449) (lf 138548935098396)) (node (lf 47830433718291) (lf 17114325167) (lf 811059) (lf 13422420040)) (node (lf 1335331) (lf 1827023) (lf 3490065) (lf 1335331)) (node (lf 1044931881915941000) (lf 123160269275294) (lf 3211631) (lf 1044931881915941000))) (node (node (lf 110512261243017) (lf 3691323417) (lf 68726792429613) (lf 98967589650476)) (node (lf 972865490711134356) (lf 1613893) (lf 7986667575) (lf 16643981391)) (node (lf 55528894275589) (lf 1810581) (lf 3309867) (lf 55528894275589)) (node (lf 90673421238057828838834188) (lf 1013431976446263456) (lf 3473789) (lf 90673421238057828838834188))) (node (node (lf 1302673) (lf 33539064504349) (lf 9298226494919463764140) (lf 13893009460)) (node (lf 85837127663781805736230924) (lf 99135754527523827993837576) (lf 16980476124) (lf 126459138850916)) (node (lf 8412526040113556504708) (lf 66526963769417) (lf 3178821) (lf 8412526040113556504708)) (node (lf 16040452267) (lf 1062977070777794724) (lf 1105999) (lf 16040452267)))) (node (node (node (lf 78582687194285503361908741) (lf 1450129) (lf 66527500738633) (lf 10201251864)) (node (lf 29139004465171) (lf 1564735) (lf 15906709713) (lf 12482895930)) (node (lf 53328528777233) (lf 14832738501) (lf 3227907) (lf 53328528777233)) (node (lf 2751782949) (lf 16980386013) (lf 3375461) (lf 2751782949))) (node (node (lf 40133315338245) (lf 4228309031) (lf 9150634525732254580904) (lf 100066832859176)) (node (lf 86871620378758) (lf 140200551833759) (lf 8389566565) (lf 125357748158536)) (node (lf 11476983971) (lf 53331750363153) (lf 3375385) (lf 11476983971)) (node (lf 58827831877675) (lf 106389051217826615441096736) (lf 3391859) (lf 58827831877675))) (node (node (lf 1155085) (lf 8120606761) (lf 16980484331) (lf 13892943916)) (node (lf 32437673631771) (lf 13758963909) (lf 2040024) (lf 17046683727)) (node (lf 99517413499043) (lf 14832672917) (lf 3506485) (lf 99517413499043)) (node (lf 130303739125925) (lf 6778806307) (lf 3408255) (lf 130303739125925))) (node (node (lf 1433735) (lf 68723570860061) (lf 13503516619794991923246) (lf 126455917625396)) (node (lf 121508719730837) (lf 8560262138234951729288) (lf 2089087) (lf 136354877866086)) (node (lf 56628540153895) (lf 16711950553) (lf 3490121) (lf 56628540153895)) (node (lf 1450033) (lf 108203214755541699262988326) (lf 15435874311) (lf 1450033)))) (node (node (node (lf 10000375941) (lf 3959873587) (lf 15638257893) (lf 136349643374616)) (node (lf 99516339658901) (lf 11732696719070564040734) (lf 130857723298000) (lf 136351925076026)) (node (lf 10805813401) (lf 14832738445) (lf 3514795) (lf 10805813401)) (node (lf 97318121824393) (lf 14832738461) (lf 3506533) (lf 97318121824393))) (node (node (lf 79790579942186610048679940) (lf 104465886920854) (lf 15906726059) (lf 13892911144)) (node (lf 84628054144109948558278664) (lf 12685025441) (lf 8121147495) (lf 139651399532616)) (node (lf 55528088969251) (lf 15101206729) (lf 3359011) (lf 55528088969251)) (node (lf 837765199746654370) (lf 123710025179297) (lf 3252619) (lf 837765199746654370))) (node (node (lf 95118293082253) (lf 94905178124558541550665754) (lf 16980484325) (lf 126455380754476)) (node (lf 1286173) (lf 15369609413) (lf 8389615707) (lf 16643981398)) (node (lf 125905692598437) (lf 12618104419557713690646) (lf 3359035) (lf 125905692598437)) (node (lf 8707709976289488486564) (lf 107598678076773038304280612) (lf 10201653272) (lf 8707709976289488486564))) (node (node (lf 927837191354318982) (lf 12685107381) (lf 17114718439) (lf 102266795671606)) (node (lf 10805829787) (lf 876623) (lf 140203773386943) (lf 139654620758136)) (node (lf 96218610196643) (lf 16711884953) (lf 3342667) (lf 96218610196643)) (node (lf 11879702697) (lf 130857454854310) (lf 16912539772) (lf 11879702697)))) (node (node (node (lf 73735) (lf 93091568025196665124454420) (lf 15638257833) (lf 98966515908636)) (node (lf 12147957909) (lf 17114325179) (lf 129757943038128) (lf 15435874371)) (node (lf 10805780625) (lf 778319) (lf 3227913) (lf 10805780625)) (node (lf 1044931881915957412) (lf 1826911) (lf 3424615) (lf 1044931881915957412))) (node (node (lf 110511187370117) (lf 104465886920854) (lf 68726792478821) (lf 126455112319016)) (node (lf 88520954912905) (lf 12752126112) (lf 8523800663) (lf 15301640271)) (node (lf 55528357437477) (lf 8265082710607389065360) (lf 3211559) (lf 55528357437477)) (node (lf 1417261) (lf 123709622460577) (lf 3375485) (lf 1417261))) (node (node (lf 647185) (lf 103366643761306) (lf 16980484269) (lf 100067638165556)) (node (lf 51129237069837) (lf 113263121064070) (lf 8255135803) (lf 126458870415456)) (node (lf 99517413499013) (lf 53332287348761) (lf 3506491) (lf 99517413499013)) (node (lf 11879702695) (lf 129757943210180) (lf 12080701492) (lf 11879702695))) (node (node (lf 11879456905) (lf 139100906021021) (lf 140203773452463) (lf 12214517814)) (node (lf 10671579287) (lf 1925327) (lf 140203706269886) (lf 10671579287)) (node (lf 127005338443943) (lf 6241869851) (lf 3424599) (lf 127005338443943)) (node (lf 97318390276241) (lf 130857387475110) (lf 92369177608216) (lf 97318390276241))))) (node (node (node (node (lf 1335431) (lf 11879653521) (lf 66527500755017) (lf 109961363914776)) (node (lf 10109040946669330530323) (lf 16980091053) (lf 16040927441) (lf 138550679928886)) (node (lf 14966841503) (lf 14832771277) (lf 211114689232992) (lf 14966841503)) (node (lf 8486285992611741450374) (lf 68725987057693) (lf 3318163) (lf 8486285992611741450374))) (node (node (lf 1368199) (lf 12148048020) (lf 16712016073) (lf 139648446742556)) (node (lf 47830836387863) (lf 17114325151) (lf 13651140118578578866226) (lf 13893173320)) (node (lf 87650737709102135901454371) (lf 1958095) (lf 3391763) (lf 87650737709102135901454371)) (node (lf 1400875) (lf 139652943691934) (lf 3244399) (lf 1400875))) (node (node (lf 7379382255801213173892) (lf 8120623145) (lf 59930162339885) (lf 100067101294636)) (node (lf 972861642219094152) (lf 55530505183301) (lf 2039929) (lf 16644694136)) (node (lf 95119098552483) (lf 14832836805) (lf 3522861) (lf 95119098552483)) (node (lf 90673421238059478307602444) (lf 1013430876934635680) (lf 3539325) (lf 90673421238059478307602444))) (node (node (lf 1433745) (lf 68723570860085) (lf 1957999) (lf 12080300084)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 16980476092) (lf 136354743648356)) (node (lf 8412526040113757855876) (lf 53332287234073) (lf 3375433) (lf 8412526040113757855876)) (node (lf 12819226791) (lf 1892455) (lf 1695879) (lf 12819226791)))) (node (node (node (lf 10000343173) (lf 3691421747) (lf 66527500738601) (lf 123155503644696)) (node (lf 15944596496389) (lf 69823216705591) (lf 15906709681) (lf 13893058618)) (node (lf 10805829789) (lf 15906480325) (lf 3252619) (lf 10805829789)) (node (lf 89464347790445215167578120) (lf 15101304989) (lf 3391845) (lf 89464347790445215167578120))) (node (node (lf 40133852209157) (lf 3691307031) (lf 1925227) (lf 102265856147496)) (node (lf 100066162565254) (lf 9371806279240076607646) (lf 8389566517) (lf 126457259802696)) (node (lf 93469629776035) (lf 14027432137) (lf 3375389) (lf 93469629776035)) (node (lf 58827831894059) (lf 123710025212121) (lf 3424627) (lf 58827831894059))) (node (node (lf 24740957921293) (lf 8120606745) (lf 15906726061) (lf 11543429164)) (node (lf 32437539397651) (lf 125907840344261) (lf 16712007896) (lf 17047347326)) (node (lf 125906229436579) (lf 120960776175764) (lf 3522869) (lf 125906229436579)) (node (lf 130304812884139) (lf 6913024035) (lf 3441023) (lf 130304812884139))) (node (node (lf 1433759) (lf 33538661785629) (lf 13503584176538449985582) (lf 136351522422836)) (node (lf 8117414157133615939732) (lf 8560262142083443753096) (lf 8523604031) (lf 138553901154406)) (node (lf 56628540137507) (lf 15101272217) (lf 3195211) (lf 56628540137507)) (node (lf 26941189365801) (lf 108203214782563847118569510) (lf 15436144742) (lf 26941189365801)))) (node (node (node (lf 11074117765) (lf 3959840803) (lf 128108608659625) (lf 138548666662936)) (node (lf 10537345173) (lf 12819325111) (lf 130857723297968) (lf 138550948364346)) (node (lf 123705863938201) (lf 15906480269) (lf 3522821) (lf 123705863938201)) (node (lf 128104447402121) (lf 16980353181) (lf 3539301) (lf 128104447402121))) (node (node (lf 84122371432581) (lf 12752183462) (lf 16040943787) (lf 11274993704)) (node (lf 119307280507029) (lf 12752224432) (lf 8121147479) (lf 704591)) (node (lf 55528357404707) (lf 123709085524113) (lf 3391779) (lf 55528357404707)) (node (lf 1053937981860438178) (lf 123710025113761) (lf 3449251) (lf 1053937981860438178))) (node (node (lf 918820095555379332) (lf 94905178115550791936065562) (lf 15906676941) (lf 136350985551916)) (node (lf 18143888236565) (lf 15369543813) (lf 8389615675) (lf 16912449622)) (node (lf 99517145063557) (lf 103367511432038939215052822) (lf 3391803) (lf 99517145063557)) (node (lf 8707655931444491223180) (lf 107598382910851810972958756) (lf 10470088732) (lf 8707655931444491223180))) (node (node (lf 1187857) (lf 12685107373) (lf 16040911023) (lf 109963377180726)) (node (lf 10805829783) (lf 12175328519692063703106) (lf 17114710238) (lf 139654889193596)) (node (lf 100616656707747) (lf 123709622395033) (lf 3440973) (lf 100616656707747)) (node (lf 11879702697) (lf 1071984270166769830) (lf 17046683655) (lf 11879702697)))) (node (node (node (lf 188423) (lf 103915996881045) (lf 128108608430249) (lf 100066027552796)) (node (lf 12147990677) (lf 12819292335) (lf 958563) (lf 16643981379)) (node (lf 123705863905425) (lf 909391) (lf 3211535) (lf 123705863905425)) (node (lf 8560081976655523119240) (lf 53332690034775) (lf 3457383) (lf 8560081976655523119240))) (node (node (lf 92919001391241) (lf 3691421737) (lf 59930565189677) (lf 136350717116456)) (node (lf 119307817394313) (lf 12617908384) (lf 8523800631) (lf 15302516836)) (node (lf 55528894308389) (lf 1810649) (lf 3227943) (lf 55528894308389)) (node (lf 59926672416811) (lf 1013431976714764496) (lf 3391869) (lf 59926672416811))) (node (node (lf 647199) (lf 104466155389082) (lf 15906480301) (lf 102266661453876)) (node (lf 85835946946058649289785356) (lf 126457663250566) (lf 2072701) (lf 136354475212896)) (node (lf 125906229436549) (lf 66526426882121) (lf 3522875) (lf 125906229436549)) (node (lf 12819243183) (lf 129757943210148) (lf 12214919222) (lf 12819243183))) (node (node (lf 14026940553) (lf 12685058221) (lf 9372022478413690945710) (lf 123157516910646)) (node (lf 12819095707) (lf 15705161932) (lf 8523849849) (lf 12819095707)) (node (lf 127005875314855) (lf 8255168603) (lf 3473751) (lf 127005875314855)) (node (lf 11879686313) (lf 1908841) (lf 94568200896536) (lf 11879686313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x68a37cc1570011 0x1be237dc41d02fe 0x4a40c446f98292 0x139a37ec1a3034a) (w 0xe3427246ff8506 0x14342da85708e03 0xbfa381c00105ee 0x1c1635384e50726)) (q (w 0x1c14383c45b05fd 0x1c1627b86a708e6 0x152c384c5a90b25 0x4287850c8e17) (w 0x142c2dd851e8a1b 0x334287c00100c6 0x3940708051019e 0x1c3e21484ca8e1b))) (q (q (w 0x16342ccc5cb0b31 0x5b41ea83eb0e23 0x1c4e26183c9027a 0x133238ac33b0785) (w 0x17042df471786ea 0x1c661c582fe8b7f 0x129a38dc2a309f5 0x166c289c5130b5a)) (q (w 0x12b41e483eb0b5b 0x18c4210816d0d5a 0xfae261870f0996 0x18c237ec03f0df9) (w 0x8541f5471d8e1e 0x13ec14e868b09ae 0x13dc23a86af08ce 0x1c6c33b87050d66)))) (q (q (q (w 0x82437e807487d7 0x48c03a46fd854e 0x4b40c4471f8226 0x1c8e08e80748e43) (w 0x90c33047258222 0xfac358871b0cee 0x18c28885228e4f 0x82408882bc8a23)) (q (w 0x1c9639282bc8a47 0x146e28d85ab094d 0x1400b81890335 0x1aac38a831500b6) (w 0xafc140827f0a0a 0x121c01f811d010a 0x1c9415386fd00ea 0x92431886070412))) (q (q (w 0xfac3588727048e 0x1a9c23c871b0cee 0x1acc27b84750bc6 0xa8c37e43eb8e0a) (w 0x148c39182bc890f 0x1ac2243c209090e 0x121c31884090996 0xffc35785e30d4e)) (q (w 0x13dc23c847507d6 0x121e04e822687d7 0x222a7c5190a9d 0x15f22d5c14f02be) (w 0x154a2bec5cf0b6e 0x172c2e445538b6e 0x1bf614182248b93 0x16dc2ce4705813a))))) (q (q (q (q (w 0x1c8e1cb84e88b3b 0x2b2392c4210991 0x1c9e11b823b0206 0xbdc28f85bb0add) (w 0x16ac114472980c6 0x1cae104849a8453 0x18e2396c2090345 0x2741a7472f8242)) (q (w 0x1cce14184e88e63 0x164239ac5e10011 0xcd41e345918b6e 0xb441ee473786e6) (w 0x1cee13f82228e73 0x2239ec15507c1 0x5440cd45db8bb6 0x17cc00441fb83f6))) (q (q (w 0x1d0621982fe8e7f 0x1d0e143845d09cd 0x88a3a2c2830445 0x4a40b247478292) (w 0x163a3a4c1a50346 0x7d403a458f8b82 0x146628c85328e97 0x14ce0fa817b0345)) (q (w 0x8ea3a6c29f0469 0x3e403a474f82ee 0x5dc11a475183be 0x1d360bd874c8ea7) (w 0x15a3aac29b00e9 0x1d5e0e981d5062e 0xf623acc1510e75 0xa8c27c470b8e16)))) (q (q (q (w 0xf2420083d88eb7 0x133e1b884ce8ebb 0x8e22e2c5a90b89 0x1be4113475f8546) (w 0x1d8e23a84f88ec3 0x13923b2c47900e9 0x8e2186c30f061a 0x11541ef430f855a)) (q (w 0x1da622682fe8ecf 0x1d23b5c1e300e9 0xa5c11c476d82f6 0x68c09481a48edf) (w 0xa9415380748ee3 0x1da622d87688ee7 0x1dd61cb828909d1 0x1daa3bbc4270991))) (q (q (w 0x3d412d825d01f2 0xa6614c875481eb 0x14c23aac1470335 0x15bc17b45158a2a) (w 0x15be0f381a28a63 0x94a3b5c121057d 0x107c16e477989b2 0xf241ea477b85be)) (q (w 0xce403a477d8952 0x8340fc80748eff 0x1e0e15187628f03 0xbb23c2c5050c49) (w 0xf7201ec03d05a6 0x112c17f42d38896 0x2ac03a42ed88ae 0x1e2623883f28f0f)))))) (q (q (q (q (q (w 0x1e2e08981230ec9 0x18923c6c3a309f9 0xb5c1f0478f89fe 0x9d4111479182b6) (w 0x47410382bc8f27 0x58400281668f2b 0x59e14b825a82c3 0x132a12dc5cb0af1)) (q (w 0x12841ea45798842 0x5dc11b44a189c2 0x1e66215849c8f2f 0x13aa05cc0b90335) (w 0x69c129479b850e 0x15c62b882f68f3b 0x8da188c31107c5 0xa343ce479f82fe))) (q (q (w 0x274112479d825e 0x147e28f80628f43 0x1d22c9c5c50b25 0xfb20f9c20103e6) (w 0x5dc39345c585b6 0x1e8e0b4823a8e4f 0x1294270859307a9 0x8da251c4ad0946)) (q (w 0xcb417347a582f6 0x1ea625b86d88f4f 0x13422bac57505ed 0x2f402344d18852) (w 0x13923d5c07b001e 0x96c2b347ad88b6 0x1ec623a83f28f5f 0xd5228ec5b50a39)))) (q (q (q (w 0x1140d147b38146 0x16e428480008f6b 0x82c02181a28a13 0x10de21b81b68b73) (w 0x126a3dbc42307b9 0x2123dcc3270642 0xab403a47bb807e 0x81c3a542ad8556)) (q (w 0x1e363b9878c8f7b 0x1efe31884090d5d 0x1efc20984070c79 0x90c126862c8f7f) (w 0xa8414f80748f83 0x1f1608180748f87 0x126c24e83130e81 0x8dc055876c8e83))) (q (q (w 0xc8c1fd476d8472 0x11e427e43fb864e 0xecc091871f0ee6 0x11cc22784988f8f) (w 0x106c23a849a8f93 0x90c12786028f97 0x1f3e22f84988f9b 0x12e625b84b90cf9)) (q (w 0x13f233ec0a30189 0xcec24c47d1853a 0xc4c24c47d3841a 0x11cc27c4307860e) (w 0x93c12685fc8fab 0x1f6623c84988faf 0xc543edc01500b5 0xc5601f87bb0196))))) (q (q (q (q (w 0x1d423eec48b09f9 0x172c2aa47518102 0x157e2b1855e8aab 0x23efc0390335) (w 0xa8c15e40018a16 0x39e07380d28a17 0x10da3d5c0230f55 0x8c02541e583ca)) (q (w 0x10de193847e8097 0xe9a1d2c3250749 0x9c0c443a7864a 0x61e01381868313) (w 0x2ba23fc1e10e41 0x9405640af804a 0xcf6190833c815b 0x122023c023008d))) (q (q (w 0x7401a40498046 0xd616082ca803b 0x11ba165c31f08d9 0x840b9446d863e) (w 0x11be254875c82e7 0xf2390c4010ef9 0x48439b403d86e6 0x16e621585b88e6f)) (q (w 0x3d2389c4050e25 0x1ee43a040f580e2 0x1c36134870c8e83 0x18a006c5170019) (w 0x149403c40638a42 0x145e293808680f3 0x21a290c529010d 0x14dc09340878a56)))) (q (q (q (w 0x149e29c81268a4b 0x49a294c535024d 0x15cc17b41278a76 0xc0e2bb830285ef) (w 0x10c21c0c5850701 0x16bc25344318b46 0x14d62d984a68a57 0x14a2253c5b1094d)) (q (w 0x172c1c045298b96 0x14de2d4856a8703 0x149a29cc5a90b3d 0x162c2b645278b52) (w 0x15ae2c585808a77 0x148203cc58b00f1 0x17042ab45218b16 0x145e2e085168aaf))) (q (q (w 0x14aa292c5c10a49 0x158c2a3452b8b6e 0x150e2b185428a8f 0x21a006c5630019) (w 0x158c09340878ac6 0x62dd8000824f 0x14fa298c5bb0a61 0x161c17b453f8b6a)) (q (w 0x158e2f3800885ef 0xb7a16ec32305b9 0x9c23f42df8646 0x15b62f2800888ff) (w 0x1dea2b9c5e705fd 0x178c00445778646 0x16162ec80088b03 0x222c3c5f90011))))))) (q (q (q (q (q (q (w 0x17bc004458b8bae 0x168e2ef80088b3f 0x222d4c5d50011 0x17ac00445af8bea) (w 0x1ae03580f48b63 0x21207ac0af0181 0xce404240398072 0x2ac11c45b38082)) (q (w 0x16de19d83c68b6b 0x1e6027832d00f1 0x143a2ddc4190991 0x106426545c18352) (w 0x175e0a682228b97 0x1c1a2f1c4db04a5 0x13c0e345e58c9a 0x119c38941f183e2))) (q (q (w 0x6ac1e785288bcf 0x17e61e483ec8a53 0xbfa2bec57d06a1 0x40c05647138cf6) (w 0xf523aec2370476 0x199417f477b827a 0x1f862cb83d88efb 0xf522b4c58f0ad1)) (q (w 0x1b0a3f1c3c9080a 0x12f436a47e587fa 0xb3e16787b68fcf 0xbfa3dbc2a10f01) (w 0x4d41ea47e98c6a 0x115435f8706826b 0x1fae36582fe8e0f 0xae23f6c2a3046d)))) (q (q (q (w 0xd523dbc2bf0f6e 0xf3409a47ef84b6 0x1fc60c183f4826b 0xf3428647f38836) (w 0x11cc27b47f58ae2 0x1fe61e583d28fef 0x1dea165c5a50595 0x1f0c15c45a58796)) (q (w 0x1dee222877a8ff7 0x1ff6101827f057d 0x1ebe1a887af05cd 0x81610283330f9d) (w 0x29e05380a50a1d 0x1e1a199c43f0b49 0x1f0c11b8239030a 0xe2c19883c68a1f))) (q (q (w 0x78409681b68b4b 0x1f3e29585c28f0f 0x13a23b3c4250ecd 0x15ac2d047ff871a) (w 0x1a3c3b484e69003 0x20161b684cc9007 0xafa403c2db0fdd 0x202e08c8809840e)) (q (w 0x1f0c087874b056d 0x18ba3a5c80b0ff6 0xa0c32f84290496 0x200c38b86050996) (w 0x200e16d83e88ff7 0x1812405c25b06a1 0x4fc3f1480d8e2e 0x1f8e21384ce827f))))) (q (q (q (q (w 0x159a407c2c707a5 0x20041ab48118b32 0xb9c3f785669003 0x3c00c81a09027) (w 0x205e07b8238902b 0x13341b683a509f5 0x140434b4819902e 0x13341b686910ff6)) (q (w 0x1a6415188188ff7 0x12243ad48198ff6 0x207615182bd1037 0x206426587fb0d32) (w 0x206608280ae8ff7 0x15a61e9856905c5 0x1fec33a82451019 0x1fec387862e8ff7))) (q (q (w 0x42608482bc8ff7 0x13f2406c1ff092d 0x1e323c5c2bd0f16 0x1e3610687810912) (w 0x19d2187c0ab061d 0x1fec34a875b048e 0x1e043a0842b0c5e 0xbfc1e284730746)) (q (w 0x13fc34c838b0f8e 0xcd41b585e10d1e 0x1fec34a85050d22 0x10ac128862e8f8f) (w 0x1c7c3c084790936 0xefc1e386050746 0xdac19a87c70e6e 0x141434884ff0d32)))) (q (q (q (w 0x178434787fb0d2a 0xbb634782ec8f8f 0xbb424a878d0931 0x32a176c68f0bc2) (w 0x197c1b7803f013a 0x924121862f0c0a 0x1dcc33a871f048e 0x1a3c2f082a3054a)) (q (w 0x19d23c6c7fb0d2a 0x126c124842d0f4a 0x1c7c1db860505da 0xe8c3c082bd0242) (w 0x1fec34a868f0bc2 0xbb63c684fd0f1a 0x94440fc36f0c09 0x122c31783a3078a))) (q (q (w 0x1c7c15e82090f02 0x1f1c3c682ed08f2 0x1a4434785e107ce 0x1a5427f86990a0a) (w 0x1e343b142ed8ff6 0x141434882ed0d26 0x1fec34a84ff0d32 0x1c7c1db87d885db)) (q (w 0x1e2e15e83b78f16 0x13e23c6c2db06a1 0x1f1e23a84f7020e 0x1dfa3ecc115057d) (w 0x1d23bfc7cb0f8e 0x8240ce47cb821e 0x1f2e08c87ca9043 0x1432411c41507b9)))))) (q (q (q (q (q (w 0x10743d848258272 0x209e05580c88f63 0xd628485650069 0x1d8c3c082a50efd) (w 0x11cc3ad45098f8e 0x1a54126862e8acb 0xbb434b462f8ff6 0x1d4c01d873485db)) (q (w 0x1f0c03a80ab104e 0x1a3c2f0820703ea 0xe341d383c08d2f 0x1a54127881e8e6b) (w 0xa8439a47538ff6 0x48434b850b057a 0x90c33a862f0ea6 0x1fec34a824f0c0a))) (q (q (w 0x148c3b242ed85da 0x8f6055823c8d2f 0x81c0fa87c300ea 0x1d4e1e587f48e6b) (w 0x142c3ad811d0d2d 0x93c33a86050546 0x1a5434785e10486 0x140c34c82090ff6)) (q (w 0x1fec34a82ed0d22 0xa8c15b42ed8c5e 0x18be13482548bc3 0xc42348c14f0445) (w 0x1cc1574311862e 0x9b431342af80e2 0x1b1c3b4426d8d32 0x6e00d80088d2f)))) (q (q (q (w 0x1d960ce807d0341 0x1da6062800f0191 0xff23bfc0490191 0x6bc03147c788e2) (w 0x3f405641af8ae2 0x1fd602181a481fb 0x13da40fc433086d 0x13e2414c327064a)) (q (w 0xada415c2a508f2 0xa04112482d852e 0x5240ab8586905f 0x20ce0ad81a49063) (w 0x69207ec0fd0471 0x440d1483582a6 0xaac11b4837833a 0xd2c1f042ab82f6))) (q (q (w 0x284004434b844e 0x94013823a9073 0x20f61d284f69077 0x1f2a059c0b306ad) (w 0x20fe15f82b7054a 0xd5429ac56b0a69 0xfb4292859a9083 0x130c0b781ab026e)) (q (w 0x8da09bc2150792 0x1c0a292c23b0206 0xfb2421c2c70592 0xf242e2422f845e) (w 0x100c2fc45c58806 0x21160bc83f48bf3 0x1972423c1570445 0x1a12424c66f0492))))) (q (q (q (q (w 0x2124425c241049e 0x1d2e144874a9093 0xe66144839909d5 0x3f613d80fd02cd) (w 0x682426c297046d 0x14ca0d0c765008e 0xb723b2c067008e 0xa5c07e42dd8052)) (q (w 0x1d94008819c81fb 0x1d96299817b03ea 0x213e31f824f0c55 0x2146128824b0cdd) (w 0x1cfa1fcc41707f1 0x105e41b819d028e 0x1fd23efc1530fbd 0x5fc1fc47f5840e))) (q (q (w 0x52c0ad873e87f3 0x21561ad86d490a7 0x215e1e4840307a9 0xf6242cc6cf05fd) (w 0x216e25882c9028a 0x19401f80af0191 0x217e2c984e090bb 0x122229c45309cd)) (q (w 0x55c113407b80f6 0x218e096818690c3 0xb7a34ac7fb0d29 0xa42bb42df8052) (w 0x15de36382fe8053 0x208a3fdc64d05fd 0x2144427482388aa 0x1ae032806a909f)))) (q (q (q (w 0xb3a2f2c45d0bc9 0x7f43ef42cf88ae 0x14a610b85288fbf 0x1c9a3bdc4ad0ef5) (w 0x43403c4727800e 0xd6160803480f3 0x29a086c4c10fdd 0xb04421401f803e)) (q (w 0x4fe258813e814f 0x97a160c03f0181 0x113c3f54843886a 0x112c3f5485188be) (w 0x1f43e247eb88ae 0x8c15f82b903be 0x116c226871283bf 0xa3412947c589ce))) (q (q (w 0xe561ca871290cb 0xf7a1cbc3970d0d 0x112c1f143df8896 0x140441586888e27) (w 0x1a24239883c90cf 0xe3c33f80650a02 0x1f5241ec397072a 0x177c33d86890ee6)) (q (w 0xe5433f883d0a02 0x1dca1cac397071e 0xe5e15f82b9041a 0x1e023eac2510c59) (w 0x43e41f8397021e 0xafa41ec47309f9 0x21a62ef867b0f02 0x3bc43480ff0571)))))))) (q (q (q (q (q (q (q (w 0x140433f40ef872a 0xc2c1cc83c30d0e 0x3c400a8059062e 0x1e0415c80ff020e) (w 0x43c34480ef072a 0x16615f867b0bbe 0x3be22584730931 0x16602c820d057d)) (q (w 0x16602c8203057d 0x125a078c8670d0d 0x168a087c49b0612 0x1a1a184c14902ae) (w 0x13a4078430b8a0a 0x177c3e583950cfe 0x16602c811b0cf6 0x30a078c29d04b1))) (q (q (w 0xc43d343958092 0x139c18984e88063 0x1f0411f86848733 0x1e9e0c182368b47) (w 0xc9c19284f70d9d 0x46c1c883c28f97 0xc9c214849a8723 0xe6c1a748678642)) (q (w 0x1f6409080bd017e 0x10ac16c8047057e 0x1a417c819b033a 0x15544328236817b) (w 0x8fc09f867b0b1a 0x135c21d80bd0c6a 0x1b2c13382110d7e 0x10ac3d587fc817b)))) (q (q (q (w 0x2fe410822103f6 0x2f40fdc2230cc9 0x72c0e787e508b2 0x6e4002812b025a) (w 0xbf4193868f0376 0x2f60d3832300e6 0x1b2c0ddc4ff0f95 0x10641f942678d8e)) (q (w 0x1b0c191832704ce 0xc8e27f86c684cf 0xe6e19283270fa1 0x1f661cd83230d9d) (w 0x1ae23f2c13f03f5 0x16342cc83ed05b6 0x109c35387e50d73 0xf2431a816d0fb2))) (q (q (w 0x1f6626183ff0d7e 0x1b3c3ec84290645 0x73c416867b0736 0x10ec0e681cb08b2) (w 0x1ee436580bd04ce 0x8243dc41cb8396 0x9d434841cd884a 0x99e11f8664839f)) (q (w 0x18d442681cf0cf6 0x1cc0db8787039a 0x2f40e5846505fa 0xfea05ec2fd05f2) (w 0x8fc0fd41cb883a 0x73e13d884d0cf6 0x59c0fdc2430cf5 0x140c35d839101a6))))) (q (q (q (q (w 0x1d1c3e886650d9e 0x1c41908325064e 0x1cac13d84290d8e 0x1e1c09581cf0c6a) (w 0x2f422e81b9036e 0x1cc17e8321064e 0x59e0ab8562817b 0x1b1c28187ff0d75)) (q (w 0x1cac3e884290d9e 0x9ec1908325064e 0x1d1c0b38222836f 0x1b3c28186ba82cf) (w 0x19ec305875b0ed6 0x6e61938243049e 0x59e0dc81670cc9 0x1d6c36784d90a35))) (q (q (w 0xf542c682430cf6 0xa0c33282110282 0x1b1c25a84a902ce 0x1cac10483ff0852) (w 0xf2421d8321064e 0x6dc34781cb0d86 0x20820b3c2fd0e0e 0x11920dbc42502b2)) (q (w 0x59c17e82f9039a 0x1ae439041678c9a 0x12d43a286650282 0x64c36186a70792) (w 0x11941ff841d0856 0x8240e6849b0d7e 0xbf419082f9064e 0x59c0b4864d0876)))) (q (q (q (w 0x59e31a870f0d8e 0x1ff40e980e90ead 0x624002827f0442 0x64c20e807300d2) (w 0x7fc19383210936 0x1b3c13f85e080d3 0x1a60ff806909fe 0x1b3c039c2a309f9)) (q (w 0x3a6192832709fe 0x2f4034866503f6 0x59c22e88510c6a 0x19940a880be80d3) (w 0x90c33240bf8486 0x3a433d80bf04fe 0x1174428863500d2 0x219c363406982ce))) (q (q (w 0x18d40b381ff00d2 0x2fe40286ba80d3 0x117442887cb0a02 0x97407386fc81d3) (w 0xabc133828309d2 0x39e33d882900e2 0x39c1338283056d 0x84428d40e78cf6)) (q (w 0x9f4069416789b2 0xa5c038825904be 0x4fc2c681670d2a 0xf2426386650962) (w 0x2b20dcc6c30976 0x58c094823b016e 0x1c411182250032 0x1c626683d10316)))))) (q (q (q (q (q (w 0x1c205bc341044d 0x1b3c07381b90506 0x132c24784191052 0xbe41e880e908ca) (w 0x1a405e843b05fa 0x1c42bc86be80e3 0x182c382866480e3 0x1ca05ec251049a)) (q (w 0xc8a039c325064e 0x2f436587cb00e2 0x1a603886c700d2 0xc9427582b50785) (w 0x1c6365838d0642 0x139a05ec09f105d 0x140c36740e784f6 0x1c2074c6c71052))) (q (q (w 0x3a435d84990376 0x1b1c0348321064e 0x3a60a8822080e3 0x19920a8c71700e1) (w 0x182c27382830496 0x1a424a84290c6a 0x54403883270642 0x1cc36785010d96)) (q (w 0x10a431a82450cf6 0x1a41938071092a 0x2fc0a8860b0642 0x4a43ae406980e2) (w 0x89c0a4800880e3 0x2fe05780c480e7 0x1b4a0a8c4290dd9 0x1b5425e84bb0b96)))) (q (q (q (w 0x68a0dcc4bd0966 0x15da0ddc07f0106 0x4c16c41cb8726 0x73603482fe8027) (w 0x73e37884c10db1 0xa6203ac06900e9 0x1a438f41d380d2 0x99e034878083f7)) (q (w 0x1db20f9c06903e5 0x1a43b9427d80d2 0xab603482ac8533 0x1f0a157c0690ea1) (w 0x1a43db42d980d2 0xbf603487bc85f3 0x142217fc0690a1d 0x1a41db432180d2))) (q (q (w 0xc96034878a8647 0x1cd2193c0690e95 0x1a438c434180d2 0xe5e03483968723) (w 0x77a1cdc069107d 0xb540e6406980d2 0xede1c981cc83bf 0xfee32784c10ca9)) (q (w 0x18da22ec4c10da1 0x13e2232c63d0982 0x17921f8c23707e2 0x13ae27384b3889a) (w 0x172c125870f08c9 0x142623c807488cb 0x6e423287a90de9 0x116c19784948a1f))))) (q (q (q (q (w 0x1bb426086d48ac7 0x17960c1875c8bc3 0x1bb2305c3610da9 0x1a1415184c10ec6) (w 0x6e437a86d5098a 0x6e436c446588ca 0x1e0c25c41b9896e 0x12dc25a86d30c6b)) (q (w 0x1ab2232c50f08ca 0x1b52287c413081e 0x1b4a326c685098a 0x17862f084b5096e) (w 0xfda332c45107c5 0xfd21fbc41d08ea 0x1832014c3fd0052 0x184a33dc619097a))) (q (q (w 0x1b4a347c6190976 0x73e0e784bb097a 0x19ee38b84650cf5 0x1a9e33d87e70de9) (w 0x32a35cc04100e9 0x13043094037806e 0xab413e46bb8c1a 0x20c24b46bf9076)) (q (w 0x7f43aa873e8107 0x131430641fd8fbe 0xe640e646c38c06 0x115c22585768d8f) (w 0x1b3e20e880c8d97 0x1b0c15183f10995 0x1aec38b84650cf6 0x1d21f8c71708ca)))) (q (q (q (w 0x1cfa232c11d0222 0x1e0c353467b8f4e 0xd02326c3f10c9a 0x19342f0434182fe) (w 0x6e60dc83f187e2 0x6e60dc863507e1 0x1afa31ac5050c2d 0x1a9e151864d8f2a)) (q (w 0xfc426381b90bc1 0x5240ab873e8373 0x53c0af873e87e3 0x1afe00880488d77) (w 0x1b0e03280f90182 0x1c66226845b0ef9 0x1ae238fc4ff0ce1 0x11340e646b98046))) (q (q (w 0x1d160f088628e6b 0x1cd23a5c3750c45 0x14f40b9475188b6 0x14ac2ac453d8002) (w 0x1d5e21187388eab 0xb46168842305d5 0xbae1e484050ef5 0xb3e167844b0399)) (q (w 0xb3c39c44238eae 0xd6c16d8800859f 0x149c253476b8b8a 0x149e04d873e894f) (w 0x31c11380250df1 0x274039476d813a 0x1ce3b6803b0046 0x16123b6c44b10b1))))))) (q (q (q (q (q (q (w 0x1fa23b9c15f029e 0x102c3584781889a 0x167a3c1c7bf0dda 0x1df23c3c14f02be) (w 0x34a3c5c4e7089a 0x34e12c825d01fe 0x3fe1eb849f07b5 0x144c420859b045d)) (q (w 0x8be16d84030792 0x139a12ec3e705bd 0x116424e42df8e6a 0xf6e0ac877287af) (w 0x116630d81570b15 0x18fa3b9c3f10c7d 0x17e23d4c4070816 0x32a2fcc5990f46))) (q (q (w 0x1a5c27347a3807e 0x68640a81a08f6f 0x50c017800d0fc1 0x113421b400d80a2) (w 0x2ba017c49b093a 0xe6439a414380ca 0x1ecc2fc47b989ce 0x16ba2fcc2db04b6)) (q (w 0x11543f547bd8132 0x3a613f80e88f7f 0x1e0a2d1c18b0b45 0x47416047838316) (w 0xd961b288548583 0x201a2e2c4c10b89 0x40c36147c38982 0x1dae260876a8d87)))) (q (q (q (w 0x32161c2c30ea5 0x1304117400d8592 0x36047800c845f 0x89a047c69709c9) (w 0x3dc05647538f0e 0xde04d80368f0f 0xd3a383c44d0e0d 0x8d23e5c2d70136)) (q (w 0xd8436847d18302 0x2842d747d986ce 0x1f86122867e8fbf 0x1aac3ec835d0d51) (w 0x2842d846a98fb2 0x1f9622b83dc8fb3 0x110622484410ae9 0x1c02224c0a10e7d))) (q (q (w 0xe643c545758ea2 0x1e2e122861e8e03 0x8e23f3c80b0a91 0x1d7403781e7015a) (w 0x1ffe2c183508fd7 0x200610b81ab0ef1 0x18da403c2c307b1 0x1ca2406c6d50e1e)) (q (w 0x14222f4c69b0bd2 0x142627d84f90746 0x14a22f4c6b70bd1 0x732099c13302d6) (w 0x11841ee469b8866 0x1fac0c3430d861a 0x83c108867488c3 0xab615685088fd7))))) (q (q (q (q (w 0x2092284c3390f31 0x50442b4145828a 0x139240ac4450f33 0x13d438a44b38966) (w 0x20960a5819c8e2b 0x1f921fbc17f07ed 0x72c04747e583be 0x20a622b849c811f)) (q (w 0x20be0ac84250349 0x1d8241fc59301fd 0x2bc16048519076 0x10941eb4015802a) (w 0xf5e208877a8583 0x1c340d481ef0385 0x171c28c854703e2 0x12b422284d709c2))) (q (q (w 0x42c1c381c384d2 0x1186230875c83df 0x1802166c2cd0399 0x115c0e645198fae) (w 0x13fc30b470d8896 0x21561d083568ef7 0x8543e7c7cf09c1 0x1c2c10e485989ae)) (q (w 0x135c28d470b8962 0x8ee3d9823a90c7 0x1ece25584a90cd5 0x1c5614c87150fa5) (w 0x50413787e70439 0x1c4442b47d38962 0x111442f47118b8a 0xafa42fc3d70fcf)))) (q (q (q (w 0x99c15e4865823a 0x1dfe3b4877e90cf 0x1de406680cf0b81 0x13ca2e0c4d904aa) (w 0x4740e9457d8afa 0xbaa434c2bf056e 0x59a3f3c4ad0fce 0x16fc25041678372)) (q (w 0x3441c044a18b1e 0x22c07f80a7073e 0x16f42e181c30b22 0x217c27083cd0796) (w 0x1b4c2568445027a 0x132c35786e507fe 0x1a742f687e30af2 0x42c1c384d70d82))) (q (q (w 0x70c38b86128387 0x9fc34986210caa 0x98431e82750502 0x70e141870f0dde) (w 0x70e0e188050db9 0x6404e80710b3d 0x70c1c0c223044a 0xe7e3a884e48387)) (q (w 0x7ba1e6c5750db9 0x7e40fd41ef827a 0x1e1a2dfc2b70572 0x1abe0ee850b0242) (w 0x7ec15e820d0559 0xa8c11b82390d5e 0x13fc28286f10dba 0x70e0e186ed0bde)))))) (q (q (q (q (q (w 0xafc15c82a105f9 0x1bbc1418380855b 0x28411041c38386 0x1d1c423859e8703) (w 0x7bc2df86dc8d5f 0x96434987b90dde 0x88c37286550256 0x184c09286910bae)) (q (w 0x27c04e859f0c42 0x17bc2f680890142 0x1abc31e86c10d3a 0x1e8430941ef844a) (w 0xa940fd839684b3 0x1b742f784ff0de2 0x1bba0f7c1ef0a0a 0x139c22681ef0d8e))) (q (q (w 0x18f20f7c1ef0dde 0x1a0c2658151048a 0x7bc37682590386 0x914387863c83df) (w 0x1a0a12cc1c30d06 0x96437681c30492 0x20f415880ee8387 0xe2c1d783b9039a)) (q (w 0xacc386871481df 0xe8c43342598bde 0x122c1e14397876a 0x13f423c81fb057a) (w 0x17bc0778259072e 0xad4241832281df 0x7ee1e083bf09fa 0xe8c133870d0649)))) (q (q (q (w 0x7ee2f7825903f6 0x7ec1a687130721 0x7bc0778753043e 0xa643ee82bc81df) (w 0x1bba0fdc3c50676 0x9660f782830a0a 0x96415ac7170dd9 0x184a12cc1c30c26)) (q (w 0xc960e18323856a 0x7bc14186ef09fe 0xc1c3ed80ca8723 0xa6427a86b90b66) (w 0xe8c13382bd054a 0x4841bb873703f6 0x126c077842c860f 0x13d419d85b7062a))) (q (q (w 0xe8c13382bd0532 0xc94263812103f6 0x184c12c86dd060e 0x7bc140827f0386) (w 0xe44378836f0bde 0x96436e81c30c26 0x70e40286ec81df 0x95a0f7c2830f71)) (q (w 0x5dc41241fb8422 0xc1e01d883284b3 0x302192c50302a1 0x54426543918032) (w 0x1bc428181518dda 0x642cf43978c9a 0x1dc40d182330182 0xa7c2328209034a))))) (q (q (q (q (w 0xe5c2f782d9007e 0xe5c15186f1064a 0x126c40f8508864b 0xce619c80670856) (w 0x3bc336824f02a1 0x1a0a192c3250c26 0x19b419283978486 0xc8a0a8c15101de)) (q (w 0x54431e824b049a 0x74a0a8c0ef0cda 0xc8e15c82bf041a 0xafc15c820103a5) (w 0x119405d874c8403 0xc9614384528177 0xd1e1a3834d0195 0x3bc336824f0385))) (q (q (w 0x70e30981510dba 0xe5a1e6c1510799 0x16940e684730eb6 0x48437784ff0de2) (w 0x1b741b780ef0cda 0xad41e681c302a2 0x20ec2ef40ef8386 0x70e1c9857282a3)) (q (w 0xad610484250939 0x66a1cbc2430bb9 0xf3601380230412 0xe5a216c44b0929) (w 0x70c1cbc1510e66 0x39c0da84388387 0x161c2268473064a 0x1b400380030a06)))) (q (q (q (w 0xe342f5406d8386 0xafa036c39700da 0x8241e680c1043e 0x91c2ea85d90242) (w 0x9412185dd0492 0x14142f581510046 0x1cb2012c06d0bea 0x17cc21480270046)) (q (w 0x10640774023804a 0x1b620a80ee804f 0x10da073c6fb01dd 0x11d407741c387ce) (w 0xf361f980ee872f 0x3ba1f9c3f501dd 0xf9c0c443f587fa 0x61e1f381868313))) (q (q (w 0x3ba1fec3e708fd 0x107c07744158836 0x106e20e80ee8833 0x3ba0bfc17f01dd) (w 0x11ec077441d88e2 0x10de23e80ee883f 0x3ba229c47701dd 0x5e407741838306)) (q (w 0x5f60be80ee82f3 0x3ba0c2c18501dd 0x1fc407744718b76 0x11de3f980ee88eb) (w 0x3ba17fc2ff01dd 0x208c07743218642 0x11f63b180ee88f7 0x1d1223fc7c701dd))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c077448387ce 0xa601480ee8a13 0x1a3a2b9c67b01dd 0xf9c0e7459f87ce) (w 0x169636780ee839f 0x3ba1fdc3e707f5 0xf9c2f045b38f3e 0x16ee2f280ee8b6f)) (q (w 0x3ba1a0c34101dd 0xf9c3c145bf8b96 0xfe61fc80ee8b97 0xba2eac84501dd) (w 0x1e24077402f87ce 0xfde1fb80ee8bb3 0x3ba230c3e708c1 0xf9c19c40ef8f62))) (q (q (w 0x9601285f28673 0x9412287170b51 0x1c001858502a2 0xa9427e40038046) (w 0xc004400788f2 0x8e02c861e8013 0x1d2012c2690b81 0xc0e940598006)) (q (w 0x546001826680eb 0x9f20e9c00303e5 0xc14c41f38006 0x9f600182ae84cf) (w 0xbe214cc00305b1 0xc17e42af8006 0xbe600182fe85b3 0x1be217ec0030641)))) (q (q (q (w 0xc19342ff8006 0xc9e001839a8643 0x11921cdc0031071 0xc1a043e78006) (w 0x119600187608683 0x21a2114c0030451 0xc00d45858006 0x16a600185aa8037)) (q (w 0x802191c0030645 0xc05d42018006 0xe00182ac8177 0x74a156c2070f75) (w 0x80610085850222 0x77407b808100b1 0x11ac2be40818572 0x1e6207bc4d90522))) (q (q (w 0x1c3c31c42918962 0x1c5c307824b0afb 0x1c5c125860e8b57 0x177638b860e8b83) (w 0xaf2132c2650439 0xfc14c45df8532 0x9ec2c245e18b66 0xadc14f83e68bcb)) (q (w 0x1cd427245eb855e 0x47414f81f28bdb 0xa640f945ef87ce 0x17bc06581f3807e) (w 0x922f9c33f068a 0x107424b45f59002 0x19fa309c209089a 0x184a2f9c5f30486))))) (q (q (q (q (w 0x17cc1cf46138836 0x107421c45f38dbe 0x17cc12686388c43 0x17ce37085ab0dbe) (w 0x1b7c31ec24f0c1d 0xedc3d681cc8c9b 0x16ac2f9864c876f 0x16ac0f786688b57)) (q (w 0x4440a845ab8dc2 0x58a2f5c5eb0be7 0x88c37e801900e2 0x4a43ec40718506) (w 0x193611282230eba 0x5a411dc25b0475 0x4f417587110b1a 0x12b413f8651088a))) (q (q (w 0x193416d845d0b56 0x1b6c1ac80b10fc2 0x16fc1b886ab0af2 0x11762be84cd0da2) (w 0x13e409581c903c9 0x88c14e80f1056e 0x135c34a80f184ea 0x11742ee41c9898e)) (q (w 0x15f6055877e88bb 0x1772326c4ff0dc5 0x90c36f85dd8482 0xf740a5801a8cab) (w 0x16e414c85b28cdb 0x109c35445b382fe 0x1b4233dc3590992 0xbac355858d0bf2)))) (q (q (q (w 0x9c21386db0c72 0x16ac0dc84210852 0x108426586de8843 0x19fc30786df0cf6) (w 0x108632a86510c7a 0x1a9c31c45f98e2e 0x12bc40a463d849a 0x19fc31e8420895f)) (q (w 0x19342fc86df0caa 0x10862d585f90dbe 0x117436f875f0c99 0x17e62d584210cd2) (w 0x1b8c285882b07cd 0x117436f85ab09fe 0x47417c463d82a2 0x17e4055863c8ca3))) (q (q (w 0x16aa2fcc4210cd2 0x19a422e86df0c9a 0x274232463d8842 0x19fc12386388cab) (w 0x19a422e86df0bf2 0x108433484650842 0x19ee08e87a28bf3 0x17e2341c21510c5)) (q (w 0x17e62108669013a 0x117436f82510c71 0x108433485f90c1e 0x19a43ec84650d1f) (w 0x92433f46938842 0x1aa60a482268d3b 0x10ac3d5850b0d39 0x17e4307819b1042)))))) (q (q (q (q (q (w 0x19a422e86df0412 0x5dc34e46ab8842 0x1a3c0a486a90d56 0x17e4307845d0dbe) (w 0x108634984210cd2 0x5240bc841b1041 0x1086210863c8bf3 0x93c31ec7590cd1)) (q (w 0x1b7a347c60f0842 0x1a3e34786938e1e 0x19fc22e85dd0cd1 0x1b7c121863c8bbb) (w 0x1776210867f0bba 0x1d32073c5e101cd 0x2e61f3817b0172 0x193434786a70bb9))) (q (q (w 0xfc2ef45ab8b56 0x16ae2d586928bbb 0x1786210827f0449 0x178404c85d70b61) (w 0x183c334842104fe 0x18e436f8251049a 0x170433440998b56 0x2642d5863908ba)) (q (w 0x80613b82008133 0x9de18d831f07d1 0x1b22210c2090f69 0xc1c2b6445d89fe) (w 0x182433c820904b2 0x18cc212824f0486 0xa342794259849a 0x1a3409084d9057a)))) (q (q (q (w 0x117428185e50132 0x19e410486a70d9a 0x93c12186330c12 0x173c18e831f049a) (w 0x1af420082770b3a 0x26212cc1b904b2 0x115433645758aea 0xf2435e8767084a)) (q (w 0x1174126863304b2 0x1824353867884b3 0x93412782430c66 0x1eba12cc2590d9a) (w 0xc6c18c80330816 0x1c3c319459d863a 0x18222d5c2590d8a 0x1b140dc859d0e2e))) (q (q (w 0x1f8c35245b184b2 0x1adc12c86c50b62 0x100c13b45ab8b56 0x1ddc36245b18792) (w 0x17062d5835904b2 0x96612c87170d89 0x96430483610d6d 0x9662d585c10d4a)) (q (w 0x9a2d5c8050131 0x1b12013c4cb04b2 0x39a2e0c027049a 0x182433c80e78682) (w 0x1b1412c824f0486 0x9e2e08633004e 0x96613d82090b09 0x2621a0c36b0131))))) (q (q (q (q (w 0xdb404c411b8236 0xdb61bc809886d7 0x2621bcc38d0131 0xebc04c436f86de) (w 0x45e08b8098871b 0x2621c7c38f0131 0xcc404c438b8716 0xe8e1d180988663)) (q (w 0x2621d7c3b10131 0xcd404c43b18766 0xcde19b8098866b 0x26219dc33b0131) (w 0xee404c43b3877a 0xeee1dd80988773 0x2621bbc3770131 0x48404c43b5876a))) (q (q (w 0x44e08980988243 0x262091c1230131 0xf1c04c411f823e 0xefe1df8098877b) (w 0x2621e0c3c10131 0xf1404c43c38786 0xe961d483a48133 0x1cf219ec3a90679)) (q (w 0x47415643a9884a 0xf1607c8816855b 0x21521e3c42b0841 0x13043c64421897a) (w 0x173e26087fe8b83 0x14f2250c4ad0941 0x12b442f40218042 0x3de26080f68a7b)))) (q (q (q (w 0x126a2ebc2690be9 0x178602c815108a6 0xefc1de80fb0246 0xa0c1bc84e88bcb) (w 0x183e25b85e88beb 0x82433c82470c65 0x19e231cc2bf055e 0x54412482b70532)) (q (w 0x48408981230c12 0xa0c33146398c72 0x170231ec7b9004e 0xcd424e464d84b6) (w 0xc7418d880a8cd3 0x1c6c33c466d8982 0x48404e867c8cff 0x1a3e27f86cc8cfb))) (q (q (w 0x1684173856b0165 0xc6433685b10ace 0x103425b831d0636 0x92433f86cc8167) (w 0x12de31e86c909fe 0xdac1b786c50c12 0x13f419d82668b63 0x1b3409083970132)) (q (w 0x1b2425b84ff0c12 0x16c423886c50c7a 0xcc41c583be88e3 0x10ac1758632896f) (w 0x9f43e4849b0c96 0x2640e6847309fa 0x16c425b86c9066a 0x1174366859b0b1e))))))) (q (q (q (q (q (q (w 0x1af420083c904ee 0x9f631e8471096a 0xac30481210191 0xd5c17380b30146) (w 0xc7418d831906be 0x9dc2d0856b0a76 0x9de20083c9096a 0x17413e86a50bd2)) (q (w 0xbcc178806100be 0x1af423885b105ea 0x9f426686c484fb 0x1c94362427d8b62) (w 0x1b243fb868e88e3 0x16c413e84710c7a 0x9f62d884b7039a 0xfbc162881105c5))) (q (q (w 0xda41f084b5080e 0x18242b6816902f2 0x89c050809d0342 0xb8418f831b0632) (w 0x1094013866302b2 0x17c02e860e82b3 0xbd417982f100c2 0x57c0a7856c8343)) (q (w 0x944304809d044e 0x9c33181590c66 0x1b141b58470829f 0x53e21186a5029e) (w 0xef408281510e81 0xcd404e8121018a 0xda63af867882b3 0x117405180a90d9a)))) (q (q (q (w 0xc7418d825b06ae 0x19e2203c3630c7a 0x94412486330b66 0x9f420a81590c12) (w 0x28c054836882b3 0xc7418d836306ae 0xaf4020826686c7 0x182404e81210196)) (q (w 0x1b341d1815106c6 0xfa42d0856b08ba 0xc7c18d81590792 0x68431e814f0d7a) (w 0x484062404184fa 0xd5c33e860882b3 0xc7418d825b080e 0x18241288632863b))) (q (q (w 0xe0c1a7809d01de 0x16f417184e1058a 0x111426b831d0ace 0x9fc13a864b0d1a) (w 0x13fc366863904c2 0x1a9416e835f04ee 0x12b418d83190082 0x18f4364814f0d7a)) (q (w 0x19e2020c6b70342 0x13fc12486cd07ee 0x18cc059863d0d92 0xb7430486a504a2) (w 0x1041ac836f0682 0x1060a786bd0d6e 0xef2059c41d0399 0x3ec0e680ef8716))))) (q (q (q (q (w 0xd0413e804300b2 0x3ec16682ee81f7 0xcd41a0845301f7 0x126c0fb80fa8343) (w 0x3ee19a83410342 0xb641d1845d0d99 0xcd407d841d0936 0x103420086330d4a)) (q (w 0x18f402083ff081e 0x10613e814f0d7a 0x9e02080270cc5 0x141401385ab0d89) (w 0x17a2013c63d0d92 0x18402f805d0982 0x167417a82f305e2 0x18cc2df83590d6e))) (q (q (w 0x1c3c26686090d4a 0x9c36287170fc6 0x1061d184fc804f 0x17619b81230131) (w 0xaba02fc11300b1 0x48c14c40618bd6 0x53e094818681f7 0x15c2031c02700c5)) (q (w 0x9c28f4187804e 0x7de01385108343 0xbda13bc0270a61 0x9c394427d804e) (w 0x7e013801e859b 0x6ba053c027014d 0x9c16141af804e 0xb8e01388068587)))) (q (q (q (w 0x1102178c0270e05 0x9c01242f3804e 0x9e01385d6804b 0x132217ac23f0c05) (w 0xdb426642f786d6 0xe2c3b687388633 0xc7620e842c8637 0xc7e09181130bc1)) (q (w 0x105418d4363866a 0xb4218dc335077a 0x1f9a168c33504ba 0x274062436989ae) (w 0xfde123868886db 0xe9c024807f0131 0x32c11380ab0022 0xdbc090809d018a))) (q (q (w 0x1f9c03282f8880f 0xef404c8383074e 0x135c1b78407066a 0x9fc13a865b0d32) (w 0x934030867304c2 0x18640c586eb0242 0x101e1fb850504a2 0x4841bb82d10635)) (q (w 0xc6e032857c85a3 0xcec206c3a70131 0x54415e8299085b 0xb441b781210636) (w 0x141412886190316 0x89a168c40707ee 0x101e04e83f78b52 0x112c21c812b0035)))))) (q (q (q (q (q (w 0xb4e20e83df05a6 0x173a220c42b0cd1 0xecc2ef445d8a9e 0xcec04c43b38676) (w 0x44c091805888e3 0x13260e98498896f 0xf32288c7ab057d 0x34417843cd85ba)) (q (w 0x1554013451f819e 0xa6409180028a63 0x15c616c82bc8adb 0xadc15c806b05b1) (w 0xc9e140832680d7 0x102105c20b0671 0x542020c1510562 0x9d4157882d078a))) (q (q (w 0xf161c183c28673 0xbba2bec37909c9 0x18622cdc42b066a 0x1bd434486550492) (w 0x1c9c2c3459d8e1e 0x167432a82270142 0xc84344459d9062 0x190c2ce86730486)) (q (w 0x123427245a9849a 0x8242b682b68b63 0x175e09082bc8adb 0xdce02283730195) (w 0xf9a1ccc3990f01 0xcd424a41f583ea 0xcec1d383c28bc3 0xd0419a83bc8bd3)))) (q (q (q (w 0x66c05c85dc8bd7 0x182628185868bbb 0x209c16c460f8136 0x7d405c4633857a) (w 0x7d630785268173 0x182639f86a70c11 0x2ac119879500b1 0x182401d80c10c1f)) (q (w 0x1a9c0bd817703ea 0x8f20fac7170172 0xc2ee82d90562 0x5ec30740038172) (w 0x7d400145dd8006 0xfc0ca85de83eb 0x92001c0030172 0x7d41b740259002))) (q (q (w 0x2e42ee80030192 0xfc14c82348007 0x149a05cc0030322 0xf9c05c80c10e9e) (w 0x2e406483750e9a 0xc5205cc74d07ce 0xcec0fe83bd01da 0x8cc0d1856d0852)) (q (w 0x2e405582d90c66 0x84c01040c98196 0xfa4311846b0fa6 0x163c29c809710b6) (w 0x15ec2bf83c90ed6 0x108432b86e707fe 0x51c0a587710742 0x1bd416d866f024a))))) (q (q (q (q (w 0x1b541b287730e7e 0x28c115818b0d3e 0x22405c80ab05b2 0x39c0e780030032) (w 0x2ac16c850b09a2 0x32606480cb0172 0x17bc06482990c65 0x6461ba80c983e6)) (q (w 0xa641088077004d 0xaf43a58695051a 0x12bc379832104b2 0x160c2bd855f0b1e) (w 0x2ec05582d90842 0x19bc16d85f10d3e 0x1b9c1b7818b0ee6 0x28c1ac86d510a6))) (q (q (w 0x2c06480e70172 0x64400181530cae 0x65435386f4832b 0x33c28b41958322) (w 0x1d2c34a8213011a 0x11ac19082590042 0x12bc42d83e90de6 0x15ec2bf858f0a72)) (q (w 0x1bd41d084210ed6 0x4940a386570a16 0x100c1b781950e7e 0x19bc42986e70792) (w 0x1b542db877305b6 0xd6405d81910d3e 0x28c05582d90192 0x39c115818b0172)))) (q (q (q (w 0x84413240218006 0x2ee09483c68173 0x3063a683e70181 0x8435885ef06e5) (w 0x32405d85268193 0x1c5c00180210d62 0x2ee281836e8043 0x8dc14c82b3006e)) (q (w 0x8435386b500c2 0x64600180c98326 0x8740cac1670a91 0x98c05d867b0112) (w 0x51c3cb86490532 0x1a2c10881910b02 0xc0c98131109a 0x1ad435683c90956))) (q (q (w 0x198407380210d4e 0x2ee001814b0292 0xc05d80c90b01 0x4841b780ca8177) (w 0x64628180208193 0x15a20e7c4dd1081 0x204a0fac2c7088e 0xb6c0c3851d003a)) (q (w 0xa44384855a803b 0x136c0d6843f04a6 0x8440e781f5003a 0x1dc01c86990652) (w 0x9841468299052e 0x2c40c58061057a 0x2c0cc83ff096a 0x55c01087b3002e)))))))) (q (q (q (q (q (q (q (w 0xb6c0a9865b0d46 0xc0ad86eb0792 0x1b642f780e70d4e 0xd9405186a70322) (w 0x19ca00ec021098e 0x1a9c064801d0a06 0xc0ab80190182 0xef200ec0bb0042)) (q (w 0x11c414c4039862a 0x209c1d381210bae 0x6640c8812106de 0x1b620a9c4ed0006) (w 0x3cc14a41578d4e 0x136c0d6825303f6 0x14fc2b085a708da 0x17141f481db02e6))) (q (q (w 0xf2416d85550b32 0x28c0e740f38422 0xb1c21f80c105e2 0x1c8442d8089011a) (w 0x15242c6821d08de 0x8ac0c5821101e6 0xb6c25a80030262 0x39c1e4802106be)) (q (w 0xc0c9884c82b7 0x12bc2d486f682e7 0x3cc0ad858d0c4e 0x18413081730d32) (w 0x1a8c32d86eb0ce6 0x5243d986a70bee 0x62c09281470296 0xffc25a80030456)))) (q (q (q (w 0x39e01080e702ae 0x13ec15e83a50241 0xa8c11a80ab0546 0x740a980e70b0e) (w 0x2ec00181930332 0xa8411e401d8856 0x4a43b882d90177 0x8cc3ca40e78006)) (q (w 0x2ac16c80590346 0xc00480190182 0x7cc00e80e70a66 0x7601d88348007) (w 0x212060c4f507d5 0x33416640e78676 0x3ac1de40f381a2 0xfc04280cb0072))) (q (q (w 0x5340044039823e 0xb741fa40eb82ba 0x86010863e823f 0x592093c1ab024d) (w 0x20dc39382dd07f2 0x842d98209033a 0x52e31f841b02fe 0x149416c87730339)) (q (w 0x18fc20d817f0296 0x52c0ff84168297 0x52e31f817f0836 0x18fa0a6c449044d) (w 0x8439341538412 0x5363b9814d0c7e 0x55e11a87870579 0x10b20adc5010de9))))) (q (q (q (q (w 0xa8c14c82a10246 0x576151833f02b6 0x5740ad81230bd1 0x8dc15082990546) (w 0x34298854882bb 0x12c40a08403043a 0x59604882110792 0x109422a81bb0939)) (q (w 0xa1c32b81650dce 0x1edc358862304c2 0x1bd434a85b90642 0xa64151829700ee) (w 0x19bc2f8869f051a 0x48c15e41658de6 0x5740b2823682e7 0x54c0a580210c2a))) (q (q (w 0x1c2a0aec14d0c7e 0x147a0b2c2630282 0x17c15e417f80a6 0x1e1c11c405f82e6) (w 0x61e28086f282e7 0x64637a856d0f6e 0x17a0c9c20b0531 0x17120adc19302b6)) (q (w 0xf240dc81998b5a 0x1b5410884d30962 0x12dc15e82970d2a 0x56c358850102d2) (w 0x37a0adc6f502f6 0x18bc0e0828d0212 0x10fc180851f04ae 0x100c148800d02ca)))) (q (q (q (w 0x15242aa82110792 0x152c384854d0a2a 0x24425881410172 0x384028817e81bf) (w 0x1394217838301ca 0xcbc08586970aee 0x10ac0c9802f00be 0x14a428a80df0d62)) (q (w 0x136405c85490a9a 0x195c34a80910282 0xa24143827b0c46 0x644130815b0de6) (w 0x17c434f86e70962 0x1bd4337817b02d2 0x10943c8873e805f 0x5740bb8615005e))) (q (q (w 0x18fc010814b02a6 0x1d7a017c71b0043 0x16401780df820a 0x18fc0ae817b0042) (w 0x13ec03283a4805f 0x84151802f00be 0x18fc0ae817b02a6 0x157c3bc4021829a)) (q (w 0xbe23481ad0862 0x1d5412a837d0f9d 0x1dcc224822081c3 0x92072c63f0e8e) (w 0x1440278025842a 0x99c27a8470809f 0x42623c84b700be 0x95c0e280dd09c1)))))) (q (q (q (q (q (w 0x16442aa85470b86 0x12b41ea858d0b2e 0x56206ec26b09ae 0xc2ff414d86de) (w 0x17fc38b865682a7 0x56e08383a482b3 0x576285881b0995 0xbda0b2c5ab0cad)) (q (w 0x1c3c32b41778852 0x5ec125862882f7 0xd24112417b82b2 0xa0c32b84cd09d2) (w 0x176a0bdc17b0c8a 0x140432d417f8142 0x5940bd86590546 0x159c1d582e682f7))) (q (q (w 0x28c0b4876b0fde 0x194c0bd8239046e 0x102c12286470af2 0x193c1ae803305b6) (w 0x16fc1fd816502b2 0x1f8c32441598cae 0x18a20acc65702b2 0x56632b81590e1e)) (q (w 0x93412781530c51 0x5fc112415382b2 0x1c9c1cd41658e8e 0x5ee17f8227013a) (w 0x64600384b70785 0x17aa0c9c4ff02b1 0x17aa0e0c11b071e 0x5cc15e41cf8242)))) (q (q (q (w 0x196414182ae82e7 0x56428184ff096e 0x1914151865b053e 0xaac02f41db82a6) (w 0x141432d81f38412 0x19640ed815909fe 0x54c32281650506 0x2ac12885fe82cb)) (q (w 0x5440b286290472 0x5ca0b2c15903b6 0x596058816503b6 0x894111812902fd) (w 0x176a0bfc1530c8a 0x4a428280c90022 0x5942ff809d044e 0x5fc141865902b2))) (q (q (w 0x76c11b81530c8a 0x54408284fc8253 0xc3c0a84153872e 0x44c0a841658bae) (w 0x20604082b682ff 0x5fe15c817f056d 0x2120b2c2a302c9 0x5620edc11d041a)) (q (w 0x7ee09486470486 0xdbc03982470c51 0x82e282836e83fb 0x562109c50502b1) (w 0x1414094864703fa 0x90c32281590cb2 0x12cc0ac81290c8e 0x56e0ad84f883fb))))) (q (q (q (q (w 0x17aa039c36f00e5 0x56211ac37906c6 0x8f609486470492 0x99632c828309d5) (w 0x4840a688190131 0x536094809d06de 0x19140a682490bfd 0x4a4323815903f6)) (q (w 0x53611e85fe8253 0x64c32d82671079 0x19142fa8659075e 0x566094833b03f6) (w 0x1fec0ac81fd0299 0x99410981290662 0x32a094c1fb0c8a 0x13da0a6c3770242))) (q (q (w 0x84342415982b6 0x21243e6861482b7 0x1f5c30a41938436 0x1f420fdc21b109e) (w 0x212430041fd8f0e 0x140c30c41938326 0x60c23b811e8427 0x31403d80c6847b)) (q (w 0x20e041833c80f7 0x136431788010a3d 0x52c34240c784d2 0x10fc22382768297) (w 0x146c1bf85c084cb 0xe042c5429184b6 0xc30f429588b2 0xaae12782430bf6)))) (q (q (q (w 0xa52143c2870251 0xfca14ac18b0e8e 0x7860f281b503c2 0x79626b82150a25) (w 0x1eb217bc7770cc1 0xdc417b43018726 0x1c642be42f78cc2 0x80e1018128861f)) (q (w 0x170200fc2c9003d 0x14ec2b582e70756 0x1d6c23383e90b42 0xcc26082db0cba) (w 0xdac3158667048a 0xd641ba86010e1e 0xdc433084030792 0x13342df85790cd6))) (q (q (w 0x1c6c06f83a48593 0x16842b585c081bf 0x12b438c8670862b 0x126421d818d10ae) (w 0xb9c194857b0b1e 0x119c01983670a6e 0xb6c1e4840307d2 0x15fc29c85c50976)) (q (w 0x10a431585790cd6 0xbdc38b86010996 0x5420c6c2c90ce6 0x17140b4818d0a4a) (w 0x15e4335857f0a72 0x10a431582450cba 0x1c5c17b86010996 0xb2433983a10b82))))))) (q (q (q (q (q (q (w 0x1c5c30082f706ce 0x6362df85ab0cce 0xb9e10a828f0ef1 0x1fc17bc7710311) (w 0x6ee19e81bb00ce 0x4a2087c49b021e 0x13c0e3415582aa 0x134c22284e0809f)) (q (w 0x10742bb41c7895a 0xca60ef847a8643 0x4a2187c30f0ce1 0x20ac02f4205840a) (w 0x13ec15183a302a2 0xeda197c5050546 0xcbe19786170aca 0xc7e19a8415063d))) (q (q (w 0x84a1afc5030ae9 0x1852109c575065e 0xd42197c2130e1e 0xcac0fa43638a6a) (w 0x12c4108836283eb 0x1c426c860106e3 0x3f416d83a10c0a 0x109c30383590c1a)) (q (w 0x18642bc86110792 0x133426580df0b3e 0x18543a18575065e 0x84c30a85bf0426) (w 0xcbe38386fe8427 0x4a21b9c3e70579 0xde609083758ffa 0x5d60ba81b3025d)))) (q (q (q (w 0xd520d9c5010b55 0x33c04580870b06 0xa8c0f940878432 0x806100812883e7) (w 0x4a213fc27f0251 0x7fc0944285850a 0x51e0a3812883ff 0x4a20e8c1d10251)) (q (w 0x113c094435588be 0xa2e0de828a86fb 0x4a20ecc1d90251 0x6f40b041d583aa) (w 0xdfe231812882c3 0x6d20ebc1d70251 0x6f40b141b5837a 0x16e0de805a82c7))) (q (q (w 0x1d2202ac0550251 0x1e6c0944381837a 0x74e0e981288737 0x4a21d5c73b0251) (w 0xea409440e981d2 0xebe3a181288753 0x4a2160c2c10251 0xc9409443b78b4a)) (q (w 0x1c60de8070864b 0xe21e3c4c90251 0x6f40f04039837a 0x7600e8128837b) (w 0x1a22075c0eb0251 0x732094c619048a 0xf240f241e1840a 0x1e2c2fd41e5895a))))) (q (q (q (q (w 0x1a1c1228616840b 0x3ae07583aa87d3 0x821d5c42507bd 0x180a1efc24f0e1e) (w 0x1c3c31687170496 0x92c38b861887d7 0x1e1c0ae43f58c86 0xf9c40e415d8ebe)) (q (w 0x1d6c0ae84790996 0xfac38783f507f3 0xfd638b85fc87d7 0xdca1fdc2450c21) (w 0xfec34043739056 0x105e38b82a307f7 0x105e20b870f0c75 0x37e41580df00bd))) (q (q (w 0x18ec20b871707f6 0x9041fa43fb8e1e 0xfd41fc862c87eb 0xbdc0d143f58e1e) (w 0xbde11f83f48347 0x180a1fac24b07e9 0x1c5c1fa82f702ba 0xfd624484ca85ef)) (q (w 0x8140e483870fcd 0xfa413580eb07d2 0x16f427043f981d6 0x11141358387021a) (w 0xb6c05481c9095a 0x18b42fe86410c36 0x1c3c0ae83f9101a 0x1a5426683590b7e)))) (q (q (q (w 0xbdc16480eb01e2 0xfec37f85ab098e 0xbdc16483270af2 0x3c626584890e2e) (w 0x54424c81590675 0x3c427c82a704ce 0x4360ac85aa81e3 0x3c626580f10902)) (q (w 0xdca06fc2a301bd 0x30608680f10182 0x19dc06082450c0d 0x3063f180f101be) (w 0x3c406087e30e39 0x732060c10d07ea 0xcc407740df8716 0x3c6205880281df))) (q (q (w 0x1612086c2db08b9 0x1dfa0aec2b90be6 0x1d20e4c0650206 0x5760ae8585041a) (w 0x1c409442c984ea 0x3041d786430e2e 0xc9e125818c85ef 0x15e4387864305ee)) (q (w 0x1c5c06086190dee 0x58c09580d285ef 0x9d43c982250032 0x7bc1f440d38316) (w 0xdce125818d0e2e 0x14ec1728031003d 0x5a42e2876b0b42 0x62c230875d024a)))))) (q (q (q (q (q (w 0xb6c208803306ce 0x1b5c1d082db01ee 0x1a541b980710d42 0xbdc38b84c701a6) (w 0x3ac1b3818b07a2 0x35412585bf031a 0x34e05e8624803f 0xa0c39180710409)) (q (w 0x634075801f01a6 0x62c1e887170496 0x9140388676803f 0x3ac26584270d66) (w 0x7c0c583d10e2e 0x84c17a401f864e 0x7c30b81ef031a 0x1c3c2fe401f8e2e))) (q (q (w 0x1902038c01f0e2e 0x139a069c01f0e1e 0x9040c682830f02 0x1ccc120818c824b) (w 0x632092c1250726 0x12ec1e4873306e2 0xd7416d83a109b2 0x50408680b8840b)) (q (w 0xc940c684b10122 0x8141a487e90dfa 0x1dd434a861b0602 0x49431684cd01fa) (w 0x16fc38b84c70c62 0x1c3c31b83a106ba 0x7c03880d30fc6 0x15e431d401f85ee)))) (q (q (q (w 0x139c141832680e3 0x1c5c38385790c22 0x1c600f870f00e2 0x7c03885790dd1) (w 0x1c60f382bc803f 0x7e266801f06d5 0x30435a80918366 0x135c29e40d38fc6)) (q (w 0x189c34a826d070e 0x63407580bd0672 0x190c122812907d6 0x131c2df870f0792) (w 0x1c5c30c80d3003e 0x16ac06085790dd6 0x1d40918322803f 0x7e048801e817b))) (q (q (w 0x1bd2048c1f705e5 0x17a060c01f049e 0x34e10484250eca 0x3f61ee841d03bd) (w 0x1bd2086c3311051 0x1674321801f04a2 0xa62060c0c10ce6 0x9cc2504125810a)) (q (w 0x186a094c13d088a 0x7c311824d0556 0x7de146805e8367 0x1e3c0d985f50c39) (w 0x187a102c01f0c46 0x94412385fb02ca 0x814313801f0c46 0x9240f9861e82cb))))) (q (q (q (q (w 0x59430d86550bf6 0x7c31182050c4e 0x1e120b2c1b30c3a 0x6cc30e82950506) (w 0x7ce0b2801f0c46 0x17ec04e86fd0f09 0x5940f9861b04a2 0x7c31181b30c3a)) (q (w 0x2f605e817e82cb 0x18620d9c01f0de9 0x46c0b241f38182 0x3043d086188237) (w 0xb4437b40c18506 0x6cc2ce86430182 0x27e04f81648183 0x1bd2102c06d05a5))) (q (q (w 0x304339801f049a 0x1a2400181f284db 0x5920f9c26d0c86 0x1dd40b2426d871e) (w 0x3041218672852b 0xd3406140c183e6 0xef43a082d9020a 0xddc19a859b0132)) (q (w 0x592061c0450856 0x3040d94285850a 0x6ce1ff84ce8183 0x31204bc09702c9) (w 0x45c0b2406980d2 0x9f613e8544822f 0x89a155c47d0181 0x13fc32042d187b6)))) (q (q (q (w 0xbbe20a82ee85a7 0x1332179c4ff0181 0x122c02042f586f6 0x10619d8267057a) (w 0x6a406880cd0121 0x170c129825509c2 0x175a048c4d70ab2 0xa040b2426782a2)) (q (w 0xc8e282864085ef 0x54c02f43278506 0xa8c3f6875f030a 0xa0c32084ff03e6) (w 0x6420a9c3270456 0x2b411383a30692 0x1fb425b814f0082 0xed4285414f8ebe))) (q (q (w 0xbcc0a781f9000e 0xa0c320820b02a6 0x924316414f864e 0x190410585fd029e) (w 0x1cbc05f414f8506 0x18b412485fd013a 0xa0c320814f0a0a 0xe8c0a881090eb6)) (q (w 0x13fc0608505029e 0x26205fc2830c82 0x2fc00384b70082 0x13fc0608505029e) (w 0x18fa003c2830c82 0x1e0038041803e 0x10205fc5030181 0x12fc32e410989fe)))))))))) (q (q (q (q (w 0x634337414f8372 0x63600f869682a7 0x3ca0c8c1ad018d 0x3ce129862f0352) (w 0x7ce1e5843f07a9 0xafa105c3df1091 0x5ac25343278242 0xbc210bc2170356)) (q (w 0x82a0d5c1ab035a 0x82e00f81fb0496 0x9f2198c453092d 0x94c12a81b101a2) (w 0x194401b82f88363 0x2f613a80bc806f 0x9f620985750d65 0x3042ba84ff0dd1))) (q (q (w 0x1ce205fc40f017e 0x20c18e435d8f7e 0x115419482d5083a 0xd74359827d08f6) (w 0x104c20480bf05e6 0x104437340bf87fe 0x1b2a13ec01f0d62 0x2fc13e82d5803e)) (q (w 0xbcc07e83cc85e7 0x9f41ff801f0b96 0x6ce0d980fd817e 0x15542a3828f009d) (w 0x210c2de85c70d2a 0x4f4139849509c2 0x7b4101841d088a 0x134c25687410aee)))) (q (q (w 0xe0c1c58101020e 0x103404c81650de6 0xcd40e082350bd6 0x1a7c0608341063e) (w 0x11d40de404f8be2 0x1a5c0e6841d0c42 0x54c13d823f0d0a 0x1edc14383010506)) (w 0x61c05f81b307fe 0x6f606081b3017e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(1,12282306713),(3,103915996905512),(4,1327236),(6,2353017036080757964170407656497157),(9,1026932878649893001),(10,55012360503615404773580933),(13,13221798050),(14,8560081976654650449964),(15,249),(16,136351723749416),(17,103366307266588),(18,3501389870579092293152167917558535875079487492),(19,427415755685924351888863206407067406483460),(20,130853226463334),(23,172883715313537646902699256969453604585517),(24,812120101421584147896101838865),(26,22972247214591635689095172),(27,972878135094714470),(28,534852967607919345878665265197),(30,1044945627757355141),(32,11275272232),(35,900803498022609028),(36,900812294115631236),(37,900812294652502148),(39,42208019478217715757491096135506780201),(42,86321394720812),(44,11678236816),(45,918820095353978925),(46,999917878022119520),(47,104465417224288),(48,12617965721),(49,1783450743219552262),(52,7969840204543671042185),(53,104466222637225),(54,15638241382),(56,96768768663712),(57,99517144965216),(58,12819325072),(60,1062181872851422762905601449992),(61,65289373713508319360090244),(64,104466222473367),(65,71939794175223253010284641),(67,2393542236974530723470984396062739),(71,139104865828984),(72,38365811934417415478852602962684551777559777509382),(75,10268876828),(76,999917878492004448),(79,12147925020),(83,262473817026188621641226010630),(86,10604445847),(87,12215107735),(89,16040689766),(91,14564106404),(92,93091568020693064557502484),(93,100616455315609),(94,12550840416),(95,139646097760297),(96,2080894),(97,905316444572688480),(99,3501389877225516240667385718849260093448437764),(100,84122572750944),(105,69218382726351549929554016),(110,170159130148033020384540397581077353627677),(111,15705284704),(112,170161456581016519663373506318195396927538),(114,1116996073828581416),(115,6493974569610130817120),(116,99517144924204),(117,1482796),(119,118761014427744),(120,886400735498758529248056123433),(121,28683330122368432716989370272080975888405676294150),(122,6715335505642343530632),(123,314467903286725916983684456495),(125,105015642693728),(126,139651399360553),(127,13134568226422339960868),(132,92367500582952),(134,1044961021390094432),(135,589329583776896040728483651681),(137,10805829728),(139,88520954478620),(141,10805313564),(143,130855306838118),(144,10805780576),(145,10805715040),(146,62871190100452373704048776),(147,1072085694880660881898079551523),(148,1032479775533247787902085439517),(153,15237474508084322050083),(154,107598678076773038303813667),(155,257522661737771761182796259363),(159,13134568225872584024105),(161,12215050385),(162,119989614136321549866778630),(163,92919806844972),(165,1116958685131096104),(166,905307647674220640),(167,100067638763639),(168,1450142),(169,12080578612),(170,125905424130092),(171,855784546326855832),(172,17114710113),(173,136347495350312),(174,12617998489),(176,1026919682362613805),(177,8412471993069535789101),(178,1277980),(179,15237582625815017250869),(185,104465887002776),(186,1058442131042238627),(187,16711491680),(188,92919941062758),(189,12282405033),(190,96218610196582),(191,12752224352),(193,100616522457190),(194,100617059360870),(195,1135043454063018081),(196,819750800901554279),(198,16980484216),(200,3501389872240708422473487338044078549389852676),(201,136351657132184),(202,11400659858483430514741),(204,20273120547286420639640087409239408678),(208,1765436344710070278),(209,70124412945220525681082471),(213,1825605051164074658084740332044292),(215,8032057055225158664964296860106758),(216,28683330122368432716989370272080975888956438888477),(217,139654687694889),(218,837765199679471661),(219,125906229469350),(220,974901),(221,4706036548646205145038142409859169),(222,1143972036558463017),(225,1144045712696524903),(227,114852638899389978756218925),(228,65289373817099357797998745),(229,1139547060871864440),(230,1917132),(231,120959769190496),(232,130304812818476),(233,11879563308),(234,8707709976289287110700),(235,8707655929794820931628),(236,8707709976288884260908),(237,936832844864520328),(239,15705350341),(240,130857588367404),(242,126035128912324906508050487),(247,2072757),(248,742796666782169733297973993489),(249,107598678072269438676475940),(250,19275915559573570128121376235560943661),(251,96768700973119),(253,136350717378613),(254,7010587002959645909144),(255,11879653420),(256,12550610988),(257,1450028),(258,15772459110),(261,98966247481369),(265,139100503080984),(267,20273120547286420528783959489622868003),(276,125906699329684),(279,2474741204868184493689532695633970),(285,124828343131203855220138054),(286,130854165962854),(300,139100771655833),(301,3383639),(302,1630311),(306,14499631789826468495405),(307,104464209092704),(310,14831845404),(315,1769972933713297474),(318,1026930674257174569),(319,12685058092),(322,12683935772),(323,16980090924),(325,9298010295745849294893),(328,68623788893962735405804080137983565874),(330,2072604),(332,12819292304),(341,12751716454),(342,936841641494454412),(343,12617965728),(346,129757741711529),(352,1031438675689676844),(353,30529029805961730265759748),(356,12550840473),(357,1765472083938951214),(358,262470491963644309505084358662),(359,15571132617),(360,125906229297192),(361,1134999473597915176),(362,15906676856),(364,11879653534),(366,1638599),(367,16980213948),(369,484581366410975943123347069784183116185604),(371,11585127268431583174698),(373,13134644787066249257001),(374,12482723893),(375,7969930299079092404326),(376,262470491963644302907209203716),(378,16711753881),(379,12685058076),(380,100615582777446),(382,17114407014),(383,12148088997),(384,2072781),(385,126941195970631135958433804),(387,8560320671284265689221),(388,819754649326493750),(389,1135007169776459830),(390,139103792046285),(391,98964368785460),(392,125907840041101),(394,13245226167368030019657),(396,16711360608),(397,65289373781070560779034777),(399,110511723954272),(400,1117024112918593638),(401,1134999473195065384),(402,16980467756),(403,103365905424480),(404,139103926263910),(407,16980025444),(408,1062977067220852838),(409,107598678072269438676475945),(410,14027399264),(411,114912455172192),(412,12550856885),(413,14026940512),(414,941364485729419361),(416,14564270176),(419,995403830282887304),(421,1044961022195441828),(426,15906480172),(431,16979583097),(433,2474746160557239895515883312300082),(434,136345952133193),(436,309516143387856812470385877033),(438,972877036053012630),(439,14563876960),(442,12148015148),(443,119310501748832),(444,99516070756396),(446,15906725932),(447,139104127393836),(448,574473093641755074403868114989),(453,14832738400),(454,122610379333728),(456,6088146204387238281349),(458,4381495701185263034733794614706308),(459,17114718310),(460,1139541010470469672),(461,139104060407852),(463,2072796),(465,140202699120736),(466,14966571105),(467,17047478430),(468,125907236102188),(469,129207985578148),(471,2072620),(472,122610378874976),(473,977396030386864224),(475,1071986465028489260),(476,121510599204960),(477,121510061940832),(478,990910679237263456),(479,999920078052524128),(480,999920078052130912),(481,999920077515260000),(482,999913477223743581),(483,1071986467646193708),(491,107599010086637867270250537),(499,11678261401),(504,1116992224732946552),(505,130857454321766),(507,15369412756),(510,100067035111527),(515,15369412761),(518,9371918881323912249440),(522,15638012006),(524,128106594902118),(525,15637749862),(526,16040943718),(527,140203773485158),(529,1876169),(539,140203772993638),(544,1062960024790573152),(548,1116992224263053432),(562,12148088980),(575,129205905178726),(577,94019519832167),(579,12148048025),(593,309517654655852345188011106340),(599,107599010095646715792498733),(603,11678261344),(604,12214804599),(644,104465886896230),(646,14647012050793696116740),(647,1026930674324283433),(648,900823291379490953),(651,15384809751750262292499),(652,810740302104961048),(653,15237560108917600305202),(655,2150123604822501335320604474130436),(656,15827531609519291531283),(657,104464947339417),(659,1116981778298609784),(661,15532708014096953131058),(669,3514697),(673,3547433),(675,3547437),(679,3547445),(681,3449143),(682,3383611),(683,3416379),(687,3547451),(689,1139541563179376841),(694,103366375317600),(695,8560149534498828394632),(696,104464947347614),(697,9150440845103311290470),(698,2072672),(699,136355146989688),(711,3416421),(712,3449189),(713,3121509),(716,3383655),(721,136351656091689),(725,2039904),(727,138549337817212),(728,139103859081425),(730,104465886863513),(733,100616253931622),(738,13208332683068834390054),(740,3383679),(743,15938450802129624555590),(746,1071984266005733478),(747,104465417052256),(748,129208187142246),(752,1071986469257158752),(753,94904624722236330264117290),(754,8560280160880468738144),(755,591770401612141241859758727209),(757,120959769247840),(758,16980345036),(761,11879587993),(762,16980025440),(764,99517145047142),(773,1116958684258836505),(777,139103992881254),(784,129758144053350),(791,777463219196379063835288641562),(794,1134990677102043160),(806,15237474527328661594185),(810,12148088985),(818,1139539913710534820),(829,972870438513442961),(833,124826203092717423957598263),(840,125906699329699),(842,12483231802),(845,16040960204),(860,905319193217540233),(861,1117018613817319544),(863,900812295524974729),(865,60453338393663073563123860),(869,136355348521080),(895,16980476085),(896,139100838854708),(898,16980025497),(900,3481957),(907,2039961),(911,1135006070667681844),(917,130857454665897),(920,990910678432129177),(927,136350314561656),(931,103366241099939),(936,2072813),(938,11621998270470528188466),(939,15839568073),(942,12282282136),(948,972865490711134341),(951,12550856854),(956,94905362591999278646181930),(957,1134990677504892952),(958,128656552132660),(959,65289373713512167852130448),(970,104464947290257),(971,104465886945443),(974,6369149558818104308601549350199346),(976,12617949337),(978,104465886994601),(980,1116985073611890761),(981,109961968525449),(987,139104865452152),(988,2072764),(989,62870636635070971071570060),(990,9297974253752878801020),(992,100066833408053),(993,15237474524030059487254),(994,139100838871094),(997,1031445275443667077),(1002,819747499278778393),(1003,92369178271797),(1007,1135006622772535420),(1010,128658431582413),(1011,309521885859327508242703425577),(1012,128656552034344),(1013,102266795630643),(1018,1044945625811288209),(1020,107598678076774687773073476),(1024,94905362591999278646140963),(1028,103365435719825),(1031,881448370804924729788667109449),(1036,14966767767),(1047,1031423832282701960),(1051,1044931881915957381),(1055,14056905430107817541668),(1060,136351657132057),(1061,136351656091673),(1063,136351522816025),(1064,100617462030484),(1067,107598678076772488548261924),(1068,2535593389368563859685794977898551),(1069,107598235323386771469148165),(1070,7969813187894178947217),(1072,99517144924293),(1074,103365905424529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a14167804f0dcd 0x2fc07e81bd07fe 0x41411c404f8366 0xc7c20680990542) (w 0x3f40de8341009e 0x13e07e81bd066a 0x101437386cb0ead 0x2fc07e81b3009e)) (q (w 0xabc07d817e809f 0x1aec097873e817f 0xac419d849c81f7 0xbf402740fd8532) (w 0x1252027c40504fa 0xe5c0ac40838106 0x82419341598182 0x6ce27f86e682ff))) (q (q (w 0x1f920dec3fd03ad 0xe240c841c185f6 0xa040e382e702ca 0x170c2ac826104fe) (w 0x8e20c8c215051e 0x7ea040c2370102 0x1a7a11ac01f0316 0x7c30a4281803e)) (q (w 0xbce00f86f2859f 0x1ac217dc01f0be1 0x7c37342fd803e 0xc9e1b78730863b) (w 0x9f21aec4510871 0x1134310427d8a1e 0xdc6050886086d7 0x1eda105c21b0415)))) (q (q (q (w 0x7fc1604373803e 0x1ae13a806a8583 0x7221bdc2090881 0x130407840f981f2) (w 0x56001801481e3 0x34a043c0a5010d 0x8ac42540d38006 0xa4626082908393)) (q (w 0x372017c4db005d 0x135407040dd888a 0x96134802481c3 0x3ca048c26b0121) (w 0x13d406040f384d2 0xe3e1cb80c084d7 0x3021cbc4730181 0xa8c06043b588f2))) (q (q (w 0xa7614e80c08547 0x3021e5c4370181 0xa9c06042a5854a 0xaa615480c0854f) (w 0x3021e6c41f0181 0x13f406043a38746 0xf6e27c80c087a3 0x3021eec4fb0181)) (q (w 0x13b41d340c189ee 0x70e27681c2874f 0x59204ac09502c9 0x9e40b242898512) (w 0x45608a816484f3 0x59208cc11902c9 0x1540b240ed81da 0x15e06a805680ab))))) (q (q (q (q (w 0xa2a02dc0d500b5 0xed402c40d581aa 0xa2e1cb849882cb 0xf1a1efc3b507b5) (w 0xf3408f43c786fa 0xe0c094826c823f 0x25c136834e879b 0xb6c1b082e487d3)) (q (w 0xfae20a85e085cb 0x1fe21fac3a50ae9 0x9960d082cd04ca 0x9ec0ae820b059d) (w 0x45415f415d8d2a 0x874131815c859b 0xc340415d841e 0xc3420e808284c7))) (q (q (w 0x15d4194845500da 0xb2e00082ca8107 0xb8c132802d00f1 0x29c07f8447037e) (w 0x6a406780cd01a2 0xb9c317880103e6 0x15342a585550e12 0xb614784d90a92)) (q (w 0x13cc0d681a90595 0x15542e482e71002 0xeb203cc28f09b2 0x9406b80db065a) (w 0x9614784d90c5e 0x13cc233818d092d 0x162401285570b9a 0x15d41d0835b00f2)))) (q (q (q (w 0x98400f85f10d3e 0x82436a828f09b2 0x234049863f0836 0x15d4016821d047e) (w 0x7c2f8869f0372 0x50414482610962 0x9ec34a8211050e 0x11fc2bb402586e6)) (q (w 0x1ec2b982330602 0xde00f82dd006e 0x1e619f818d09c9 0x18540c58089006e) (w 0x94342814b0496 0x7c04186e70d62 0x1e74284407b86be 0x1e401b85270306))) (q (q (w 0x1ec10e85490aaa 0x62c12581610c2a 0x86c01286850296 0x50413084b10d62) (w 0x20c00f86e7050e 0x9ec34a821109b2 0x23a012c35f06e6 0x9f431f801f0c26)) (q (w 0x20c00f835f004a 0xde1418372804b 0x15d4012850302a6 0xdac09683f2804b) (w 0xe4c20a81cd083a 0xdac0e64079804a 0xa1c13d8079036a 0xcc203cc3930f72)))))) (q (q (q (q (q (w 0x1054271807903f2 0x139403cc7b9004a 0x1ec22d80b280f7 0x18ac123865c80f7) (w 0x158c2f640838f82 0x9420a807900f6 0xa9c1fa80c0804b 0x96012838f07b6)) (q (w 0x17f203cc503030d 0x180a03dc2470492 0x2fa047c07b0faa 0x213c128862d000e) (w 0xcd417740b3803e 0x35e15183da81a3 0x2cc30b860309fe 0x3ca096c57500f6))) (q (q (w 0x3fc163848f03ee 0x9f435885d90946 0x7c4068818505ba 0x164411380110eba) (w 0x241a185550a8e 0x171c2e1833f068a 0x1f9c270823d0b7a 0x1a1405e869509ae)) (q (w 0x12b4139813d048a 0x1b9c0a9863f059e 0x4b4379869f0be2 0x10ec1c1857504da) (w 0x112c217801f03f6 0x2fa068c37d0866 0x3440e6412d85ee 0xa8c1ee40d18626)))) (q (q (q (w 0xcec0e1849a8297 0x58614c829f0562 0x26203dc07b0165 0x1f9c17c40b386de) (w 0xe8c16a84d30dce 0x80c10684910166 0x1bcc1c185d704ce 0x9840908575003e)) (q (w 0xa841d3418380c2 0xcec05981830546 0x7c34281830532 0x3e405740b38242) (w 0xdb42488335057a 0x8ac090836f0132 0xe3440c836c81f3 0x8ac11f815301f2))) (q (q (w 0x18fc06881210166 0x16d413340b3803e 0x60e1d3809881f3 0xa64150833b06de) (w 0x48407c81878546 0xa8419d818281f3 0x60e09082a30532 0x2640dfc10506d9)) (q (w 0x13fc1e841f38242 0x121424881f3071a 0x15d434385d704ce 0x1a1c27f82a683f3) (w 0xdbc068421b8aea 0x8cc057836c8467 0x20c0fc821b0242 0x344059824701f2))))) (q (q (q (q (w 0x7e6057877e81f3 0x544248836f03e5 0x86e0908007057e 0x124412f81010131) (w 0x10d42eb826701aa 0xdbc3f4818306fa 0x86c041806104da 0x344059812101f2)) (q (w 0xc059c3130aea 0x15d40bd867081a3 0x1dec12784ff0166 0x7c010857501a2) (w 0xf42068c0b30316 0xaf402f83b1076a 0x82406880f98546 0xcec02340d18166))) (q (q (w 0x9b2080c49b034a 0x90c338421b81aa 0x106c39542338d0e 0x97e1b88192847b) (w 0x5f402c81030ed2 0x175415e8009106e 0x12441dd833b0772 0x106c068801f047a)) (q (w 0x1c40c4423d8166 0x82424d88370776 0x1411e80d10166 0x66c00c80f480e3) (w 0x79c12f80198076 0x344059801f00de 0x2cc00f825e80df 0x40c1c8426581a2)))) (q (q (q (w 0x99401d80190336 0x2cc15e806f0312 0x97a01dc00501a2 0x2cc00f803b0242) (w 0x8f4038848f01a2 0x10ac19a872a8077 0x71c2c984ae80df 0x1bcc35886e702a6)) (q (w 0x1d432a821a80e3 0x5fc2eb849b0676 0x2cc1be85750412 0x1c427f8232838f) (w 0xe40838059054a 0x162038c1210132 0x1c210dc2a7054a 0x5fc2eb826106de))) (q (q (w 0x2cc1c18575003e 0x123c246807301a2 0x1bc11e837d038e 0x162038c0b30896) (w 0x12dc0428099020e 0x5d4246819700be 0x240a48101025e 0xdf4189826d00b6)) (q (w 0x64c037803b086a 0x7c06880710412 0xbdc15f40098166 0xcfc004403b8236) (w 0x86a004c313039a 0x7ac0e181a3007e 0xc4c34d800880e3 0x190412386868013))))))) (q (q (q (q (q (q (w 0x2ce092805e80e7 0xddc04c81f3074d 0xab2068c3350242 0x35402d80750676) (w 0x1d419d8038824b 0x185a097c5d701aa 0x52600f86f300f6 0x60c13341758aea)) (q (w 0x1a1c1b781210636 0x7c3798641048e 0x3e20cbc57502ea 0x2640df8151074e) (w 0x1a1c0cb833506ee 0x48412682470ce2 0x7c379864102ea 0x195406a40f98aea))) (q (q (w 0xa6c08180c501da 0x82415e857502fe 0x19c2062c12101f2 0x7c37982430caa) (w 0x48419d81f90aea 0xe9c13540ed8456 0x5d600480990932 0x5d407681830d0d)) (q (w 0x4840a882bd0aea 0x3141bc823281db 0xc004837b01da 0xdbc2ba801f0de6) (w 0x3b60bd8686818b 0xaf20bdc7470fbd 0x83415e41978546 0xdc43cb85ae837f)))) (q (q (q (w 0x7ae10d82aa838f 0xaf416c83a307b9 0x7e6281815283e7 0x1c7a04cc1210131) (w 0x924300420d8aea 0xcec32e83bd06de 0x8f60a9821b0546 0x2022103c2070435)) (q (w 0x7c0d9425f8246 0x20615180808367 0x99600f85050dcd 0xa6e0a583a30159) (w 0xa8c11c82650162 0x1a0400f86e709fe 0x7c12486e6853f 0xcec0f5429f853e))) (q (q (w 0x1262150c38f0936 0x99a155c3c30012 0x1b9a156c3d10746 0x99a165c01f048e) (w 0xa8c11c80ab0a0a 0xa7c308801f0dce 0x1b9c28285d685bb 0x82414f8611003e)) (q (w 0xb7434082cb0c76 0xcec1b7803885c7 0x86c08e837504ca 0xb2c31d820905c6) (w 0xa7c30882dd0d02 0x99613583c28073 0xae415f82a702a1 0xb2e17b8115053f))))) (q (q (q (q (w 0xef201cc1b30071 0x1a40a6417582ea 0x1afa034c12106ee 0xcbc374407d80fa) (w 0x54443240398072 0x90c131863a829b 0xc7401c866b049a 0x6cc12786108367)) (q (w 0xe601c866b063a 0x6ce15c82a703a5 0x106c1504263857e 0xa8c0f942a18412) (w 0xaf42da815085bb 0xdf41aa81cc85c7 0xfac00485e485cf 0x1dba177c335082a))) (q (q (w 0x18413380d50156 0xa8c3d284b685f3 0x52e1d1814a861b 0x4ba16ec30d05b9) (w 0xa5c133412f86de 0xc4e1b780d50636 0x148c02c82a907bd 0x185a154c29d0f2a)) (q (w 0xf1c0f0431b8aea 0x13e027803883c3 0xeda0f0c33b03c1 0x52c0e9431d871e) (w 0x1b0c03e80f48297 0x88401d80690572 0x1a617b811b012a 0x54c04ac23f0c7d)))) (q (q (q (w 0xc14174801283a7 0x25c1f483bd0192 0x9b408d80c986de 0x54c00f82e983f6) (w 0x1a141228614860b 0x20403485ab0c7e 0x74a034c30505ee 0x65a0e9c01f01d6)) (q (w 0x4840e986850296 0x9140a5c01f0c2a 0x18fa0e9c01f0c7e 0x9fc0404305848a) (w 0x74c342884f0653 0xc9a0a5c01f0296 0x163c1e680ff058a 0x2ba07fc445027a))) (q (q (w 0x4840f682bd054e 0xdbc0a1836c815f 0x5b40f541438242 0x1504057818f0286) (w 0x13c065802b01fe 0x2540a9836d013a 0xe431f813d0456 0xae30a836f0242)) (q (w 0x1f2027c2a305f1 0x2ac11380cb0d72 0x8dc1b6809d03ba 0x1a1415182bd009e) (w 0x1854090836f0056 0x52c00f86f300d2 0x13e00f884f0057 0x2b41d1838f07a1)))))) (q (q (q (q (q (w 0x1432055c2a30472 0x3740e2821900a2 0x174c2e88277035a 0xe2409985470a0e) (w 0x1f9c2c68597070a 0x2ac1e482eb080a 0x13c19c869509ae 0xac05883050d0a)) (q (w 0x52c09e844504e6 0x18fc34f85f10de6 0xae01c8069003e 0x20a027c33b02e9) (w 0x13c10d40518456 0x98a034c121054e 0x86a055c27f0242 0x1a2056c2a703c2))) (q (q (w 0x1a6153815106de 0xa7a057c2470055 0x17f40908051000e 0x3ca028c02b015e) (w 0xa8c04140af835a 0x37410185d681bb 0xaea055c02b0156 0x35a06ec11b050a)) (q (w 0x50e25b80ff876a 0x2ac30183290a31 0x262055c0510056 0x99c15683a30916) (w 0x1a6034836f0bae 0xab41d1848b0785 0xf143f3409984ce 0xe8c1e8838f0916)))) (q (q (q (w 0x135c0a182bd02a2 0x20419c82610c0a 0x180c15187d70c02 0xac01c80690bfa) (w 0x262034c0ab00a2 0x48415182bd01f2 0x144034831b0d0e 0xac058807a80a3)) (q (w 0x1a0c2c6402b80a2 0x1a6003808080a3 0x48404cc1770c29 0xc342b840ab8ae2) (w 0xdbc42e41438546 0x2640b6c1230297 0xac1d181430436 0x2661d1802b0156))) (q (q (w 0x392055c1770da9 0x5dc424414384fe 0x264015825f04fe 0x1402d41ad8436) (w 0x66c20c838b0312 0x10c3fa83bd010a 0xd641b086b1066e 0x112423240058246)) (q (w 0x5e60148179010b 0x79416d857b06ad 0x62c0ad84c502f2 0x2a4358839d0072) (w 0x8c20c4c18b02b6 0x66c0f281690aa2 0x140c4804302f2 0x131410a803b07e2))))) (q (q (q (q (w 0x5dc0ad88490152 0x9ac34a81ad0156 0xa3414e821b054a 0xac16c80390316) (w 0x1ba002c0990746 0x5f40144043876a 0xb6c1b140298796 0x1ac41b0822e8157)) (q (w 0xa4021818b02b6 0x9d434a84d7042a 0x5dc0ad86d51092 0x1415b82bd096e) (w 0xb6401c84ad0316 0x1604c802b0746 0xb64002830d032d 0x1852002c02b0746))) (q (q (w 0x62c0bb80210296 0xa610d81230056 0x2122021c24102a5 0xe2405740998076) (w 0x154c2ab809104a6 0x66a057c4d70aa2 0x52e1e1807f07e2 0x47c1e48403101d)) (q (w 0xd0402e411f8d62 0x10bc2aa80f3023e 0x13840e685910b7a 0x52c1c1838b0122) (w 0x1114057823102d2 0x98404c804304fe 0x1b5405484c504be 0x48c26b82150052)))) (q (q (q (w 0x86c34a82d900ee 0x12b4146829d054e 0x840ad85f10d3e 0x62c01c800502ee) (w 0x141ee40298056 0x90c30140058052 0x241b7823d0053 0x1419d849902ea)) (q (w 0xec13581230546 0x86c01582a705b2 0xb64263803b1092 0xac00282a3054e) (w 0x10e13580ac8077 0x1eec00a831700b5 0x854055401585b2 0x1814306860709ae))) (q (q (w 0x1761e484ad0c06 0x1741248309016d 0x12640ba8359002a 0x354150833b00de) (w 0x12e412f803b0086 0x1401c839d04d6 0xa9c16c82a3053a 0x1610d81230056)) (q (w 0x37a00ac2ed0cbd 0xcec15583c3072e 0x48c01582a705b2 0x17a002c0050436) (w 0x14015820907be 0xee0bb86f2800b 0xc6a021c1ff01b9 0x1a1c0e4805d82da)))))))) (q (q (q (q (q (q (q (w 0x1a1c124805c80df 0xac002821b0076 0x24609081f280bb 0x24430b82490075) (w 0xac002868700ba 0x162ba802b05ba 0x302015c01f0d09 0xee0e583a5072e)) (q (w 0xa2a02ec56f0345 0x13941c981cb067a 0x71406c82568123 0x14c19583028133) (w 0x10ac02e82bc80a7 0x81c16640a98412 0x2b608a82890572 0x2be1da83a507a1))) (q (q (w 0x2a402e81a30222 0x11400182090856 0x141433840a9800a 0x30615182e2816f) (w 0xf9c0df85b500b1 0xac06cc0ff0546 0x3760a98041047e 0x37e31582430c59)) (q (w 0x374079c0d90105 0xbdc3d040dd8152 0xa9c0a6821a81ff 0x48e01b80dc823f) (w 0x52e134838706d1 0x1a540a581230de5 0x1401c863f0592 0x2a406e80ff05ea)))) (q (q (q (w 0x1c1cc86fe8247 0x1419180a901ba 0x1f12054c1230152 0x5361418081048e) (w 0x364343814b0ce9 0x5340b6c2c9048e 0xe407f81230152 0x1a52054c0dd000a)) (q (w 0x1bcc13c84af00a2 0x6e41e480ad059a 0x63404840518962 0x37610480050cf6) (w 0x8b417881ab0bc5 0x171414881f5026e 0x3741ac86d505b6 0x5740448093011a))) (q (q (w 0x165c2aa85990a9e 0x50405483c90b1a 0x824028826f0806 0xe42588005041e) (w 0x1394032803a81bb 0x37442b843b0122 0x5040548259002a 0x54c25880050412)) (q (w 0xaa434a403b8072 0x16442e184e109ae 0x1bcc22284af070e 0x824028826f0076) (w 0xbec020801f02b6 0x2a400282fd0502 0xee01c81530962 0x54c11f80d90d09))))) (q (q (q (q (w 0xee01d8051803e 0xa24056806101bd 0x1e540b283da80cb 0xfc07a40918a46) (w 0x244153821b0566 0x2a6180800305be 0x165c2a7821d0112 0x50425483c907aa)) (q (w 0xec200806504de 0xc12c87eb0072 0x13941a280a8815b 0x18b2056c0ad0876) (w 0xec12180ad01b2 0x68c1a485b0815b 0xacc01f885d03b6 0x824001821b054a))) (q (q (w 0xc0404d805b0122 0x2b431587010152 0x3ca032c03b00ca 0x19601d80650316) (w 0x2dc00182430615 0x19405b824d0646 0xae201dc0050076 0x19608f82b70be6)) (q (w 0xea048c7050075 0x2a6020809b8caa 0x14054809b0645 0x52c34a409b8122) (w 0x2a637982cb0592 0x7c054816d0595 0x1401d80910136 0x9040ad403b8072)))) (q (q (q (w 0x2460a9801f059e 0x24204dc28906e5 0x840c940918076 0x54c01d82348153) (w 0xa2438040918122 0x93c1098028815b 0x212415181728053 0x18ac30084c70412)) (q (w 0xa601d80910052 0x180206ec3010ef9 0xec014824d04a2 0x93c30b40298122) (w 0x2de05b850501bf 0xec00280910052 0x86a048c1ef0053 0x3ce15b82bf0232))) (q (q (w 0xf2442c40f585ee 0x130c01c8445095a 0x3d41c3827302b6 0x1401480410412) (w 0x3d6048801f0de6 0x3d434a829d00d5 0xaa035c0290082 0x3d617b8081048a)) (q (w 0xce401585e707b5 0x3d40a58695053a 0x1bcc256844500d6 0x1401c801f059e) (w 0x1ae04880290076 0x18d207ac2a3038d 0x141407a40ff8492 0x46407f86868233)))))) (q (q (q (q (q (w 0xa404885050c82 0xa6002806b0076 0xa428282510c2d 0x1401d809100d6) (w 0x93c10981928053 0x564002403b898e 0x1c3d040298052 0xa140ff82cc800f)) (q (w 0x24601483ae80d7 0xc30b40ff85e6 0x19c4320824f0466 0x3fc12680ff0122) (w 0x3a2048c0910ce2 0x4540d940e982f6 0x3ac04840ff81e6 0x7fc2fe40918052))) (q (q (w 0xa414280ff01e6 0x6940e8831c81e7 0x5140d7405d80ba 0xf5406780cd058e) (w 0x164412a825307a6 0x3842de85c30aaa 0x9c40dc84ad09c2 0x12b434140cd89ae)) (q (w 0x1340eb40cf8792 0x66c28f83fd01c6 0x13610e81310272 0x32c1ac822f0da9) (w 0x163442d804d0112 0x110c067852f0a92 0xbf4066843b087a 0xffc20d842b0792)))) (q (q (q (w 0x86c03b803f00ba 0xe1c25682bd051a 0xbec14082710372 0x135c10780650406) (w 0x2ba01fc2010d2a 0xfc1f381110566 0x1040ad802100ca 0xa40028039003e)) (q (w 0x3cc0a982cf0122 0xfe00280910a0a 0x13604885050009 0x13401f8051059d) (w 0x8400f8848807f 0x141258505003e 0x54a01fc03f0122 0x244002803f0a0a))) (q (q (w 0xfe13f87a0800b 0x1601480eb0009 0x26c17980298a02 0xd3c00980ca809b) (w 0x64c1b7809701de 0x13408d826d0bd6 0xbca026c01f0042 0xa41744051852a)) (q (w 0x54c028804d0316 0x97401e404d803e 0xf621580450702 0x31c06d82c700a5) (w 0x16342c8855504aa 0xe41e4802f10ae 0x31a017c00509b2 0xbc223843f0eaa))))) (q (q (q (q (w 0x100c016815d0126 0xbec140803d05fa 0x9bc0a084b10372 0x941e48575009a) (w 0x54c10884d90072 0x56c14780410412 0x1a540108193000a 0xb617987b704f6)) (q (w 0x141e484b10329 0xa4c031402f8072 0x14340f881a9004e 0x155409985470132) (w 0x50409f858d0b2e 0x1426c826f0072 0xf604680930422 0xd617082170069))) (q (q (w 0xd41ec81670b19 0x24c046803d088e 0x12c40dc802f0172 0x1426c83c90282) (w 0x2aa017c039080a 0xbf41b286d50742 0x1364108802d005e 0x9413d83c90d2a)) (q (w 0xa0400287b70aea 0xe425881b905f6 0x7c1798153009a 0xa4097817e804b) (w 0x104054820909be 0xd4a016c04d004a 0xc84177402f89de 0xa5c06a403581de)))) (q (q (q (w 0x137c2d1806105f2 0x134012802d0052 0xb40c581fb02a6 0x8a012c01f02a6) (w 0xaba011c6870512 0x45400186410512 0xf62818004805b 0x8e01682430045)) (q (w 0x92016c03d0049 0x82c18d40238046 0x8e0118045805a 0x322026c28900c1) (w 0xf408b818b01f2 0xc6a028c0250046 0x8c01e805104a2 0x1401284ff004a))) (q (q (w 0x8c05686708047 0x8e002802509fe 0x3542eb806f00e9 0xc0bf82090aea) (w 0x15d4121868680a3 0x14c14c82f880a7 0x3e41b783bd0676 0x131c02881210aea)) (q (w 0x13fc0168023004a 0x13fc0228025000a 0xb41068025000a 0xdc011c005004a) (w 0x9428082f2804b 0x960028503000a 0xbca016c4ff0009 0xde01280230bea))))))) (q (q (q (q (q (q (w 0x3e40e78013064d 0x27407780cb0caa 0x8c18d812106de 0x44c1d34013804a) (w 0xd04022c5eb077e 0x1419a837b0012 0x9240094051804a 0x15d401180ed006e)) (q (w 0x4c058807b004a 0x8a009c037004a 0x40c02740378caa 0x1f400885d70092) (w 0xdb406580d1044e 0x48401b836f013a 0x7c01180050c2a 0x1400984ff004a))) (q (q (w 0x46c13685ea806f 0x1f9c1c180448093 0xcd400284d30072 0x9cc02880410682) (w 0x11600980250092 0xd04022831f0069 0x1427f8025003e 0x91407240358026)) (q (w 0xdc09682f70056 0x116011801f004a 0x1a5410a852b0321 0x62c0ad80e5017a) (w 0xbec14084d3004a 0x1425d8023003e 0xf2401b8403001a 0x4c256803505fa)))) (q (q (q (w 0x29a006c0450072 0xb94078808708d2 0x4cc36a836105b6 0xce42cc853b0d2a) (w 0xac2c68595070a 0x91401982eb0fce 0x12ec201800d0082 0x1426980390792)) (q (w 0xd417e82fb006e 0x1141398023003e 0x17e4042400d8026 0x20fc2704049803e) (w 0x13e2568389058e 0x63c06381ed03ed 0x4a42de85410aaa 0x4f4027803309c2))) (q (q (w 0x111400284d304e6 0x58c00583390d2a 0x89c3ae818502d2 0xac05885bb0892) (w 0xa0417d8045048a 0x9f42568333006e 0x10400983d7094a 0x9400f800d0092)) (q (w 0xe401a82fd0046 0x15ec01780c680a3 0x29429085170aba 0x1441c282c30116) (w 0xccc09a84a50a3e 0xd8425e84ad07ae 0x134c139813d009e 0x1a5401c8445000a))))) (q (q (q (q (w 0x89c0b1800b0672 0xac05885bb0892 0x10413e86d5048a 0x8c00f800d0092) (w 0xbec01a82fd008a 0x2e00980370502 0x63c0f683b30165 0xd3c00585970a86)) (q (w 0x6c0198039027a 0x5a40b180170022 0x89c3ae8185096e 0xac05885bb0892) (w 0x124020827d048a 0xd417e8023003e 0x2e012800d006e 0xe0c270859300a1))) (q (q (w 0x12b402282730016 0x4c2698039088a 0x4c00284ff000a 0x1e32a80068017) (w 0x1bca006c27f01d1 0x2c006867101be 0x12340eb400d8aea 0x15c2d78147033a)) (q (w 0x1640f381e30032 0xaf41de81070676 0x31403580ef0782 0x341b781210006) (w 0x7c00586410406 0x1427f800d8aea 0x4e20e83b68023 0x840a188490c29)))) (q (q (q (w 0x46005801f0022 0x30a009c37d0025 0x12b428d40178242 0xf2410a800509a6) (w 0x41c1d340198072 0x6e1b780050782 0x5c40b787550361 0x10f42218199042a)) (q (w 0x16f400d838309c2 0x12b41e486d50032 0x14001814f09a6 0xaf4146817f04c2) (w 0x85401681ff0242 0x1ac1bc8201002a 0x15da00ac0390016 0x56c17e80150026))) (q (q (w 0x3bc00b802d0502 0x7c008836f0242 0x14084800b001a 0x60c2eb400d801a) (w 0xc6c128800c8023 0xb3a009c00509fe 0x5600680130496 0x2c00a80eb02a5)) (q (w 0x4403940138026 0x62c00585750406 0x13fc009836f001a 0x8fc0154005800a) (w 0x4c002803f02a6 0x80c008800d0016 0x16009836f0016 0xa4002400d807a)))))) (q (q (q (q (q (w 0xe6a002c00d05e6 0x734005837f0726 0x160058005064a 0x2e04f82f70452) (w 0x12006c4070009 0xf940024011884a 0x561f180048027 0x1200bc2d70009)) (q (w 0x57c002401988ae 0x8e1f080048037 0x12012c44b0009 0xc4400240298d22) (w 0xbe0db8004805b 0x1201ac1df0009 0x1aec00240378cca 0xf63e580048073))) (q (q (w 0x1201fc3a90009 0x20bc00240458582 0x13e03680048093 0x12028c3070009) (w 0x108c0024053840a 0x17616a800480b3 0x12031c1550009 0xfdc002406581a6)) (q (w 0x1be1a5800480db 0x12039c10d0009 0xeac002407585a2 0x1ee15a800480ef) (w 0x1203ec0fb0009 0x704002408586ba 0x21e01c8226800b 0x13c00280530399)))) (q (q (q (w 0x88400d85ae800b 0x175c0288124809f 0x146104807302fe 0xa601487bd009d) (w 0x88a027c84f0a31 0x70a029c2f70072 0x11c0cf408b83d2 0x5c0ea805507fa)) (q (w 0xb9c01f806303b2 0x141048059050a 0xc040dd807a802f 0x16400887510412) (w 0x168c31f403f800a 0x7e401f850300ab 0x92c0ad409180f2 0x8ac281861502a6))) (q (q (w 0x4ac01b40998122 0x19c08e8347036a 0x54424c833d00fe 0x16404284830176) (w 0xc041cf87510006 0x19340024037800a 0x5ac1e7812680cf 0xa4c0d04085800a)) (q (w 0x24c04680270002 0xc5407840018422 0x21400080b9093e 0x157c03385670062) (w 0xdc23385cf0a9e 0x1a5409d821101ee 0x13413d82870396 0xb6c1d087b7073e))))) (q (q (q (q (w 0x56c36a83650f52 0x17c434f81530d62 0x16404c80030a06 0x1403c80910456) (w 0x9e01f80828003 0xaf4087839700e1 0x1402c80110412 0x43c1da83e68063)) (q (w 0x16400882090062 0x2dc0418031800a 0x405b80d90002 0x17401a8012806f) (w 0x54c10586148027 0xc402a4035806e 0xdc0a9803501b2 0xec06e40318002))) (q (q (w 0x40c980d7072e 0x9c01840358062 0x9e000803501b2 0x54c018803f00a9) (w 0x92c1094035804e 0x54c01a802101b2 0x60008031004e 0x1ac0218299002d)) (q (w 0x5e022833b0022 0x140b0802501f9 0x9602c80650ada 0x9e2ba801100a1) (w 0x400880250325 0x96000857505a6 0xcec0ce80570379 0xc031801d00e6)))) (q (q (q (w 0xb9c0088045002e 0x8ca00bc0050406 0x15d427f86410006 0x175a00ec001004a) (w 0x9341874025830e 0x76000801d09fe 0x992018c2dd0325 0xcec03d849b0012)) (q (w 0xc201ac2090436 0xc6027801d0002 0x4410480350bad 0x7404180378242) (w 0x30201dc0010062 0x74018803b0242 0x92c010401d8002 0x64c00e861502a6))) (q (q (w 0x41429183948043 0xef41d3833b020e 0xf409080590782 0xc61b7809704da) (w 0x25200bc01700a9 0xc43428017004e 0x400e81530042 0x4841018024802f)) (q (w 0x15d403080310626 0xc000812100b2 0x152001c021002e 0x740a98001006e) (w 0x48406080210006 0x7c00080030042 0x12001c0070003 0x3c03a40078116))))))))) (q (q (q (q (q (w 0x82402480070202 0xbfc0088077005e 0x402c84ff0082 0x200bc0030a02) (w 0x914167400b8016 0x5e00b84ff0056 0xe400b84870001 0x400b831909fe)) (q (w 0x92430b40178a02 0x5c00ec00103de 0x960f786868043 0x7bc17940278002) (w 0x5c01380010042 0x40f780288043 0xa0c12382f28053 0x9c01080030052))) (q (q (w 0x892001c0170002 0x5e00080590a22 0x12400b82b30069 0x89a00bc2090002) (w 0x12400b82bd0f56 0x16417f80110412 0xc282808f0002 0xc012801d0007)) (q (w 0x3400040038002 0x4c001c003001b 0x4400082ff00ee 0xb3c12280030082) (w 0x4e001802b0006 0xc000809d010d 0xe00987170026 0x3c24d807f008d)))) (q (q (q (w 0x440248851000e 0xbfc03b802f0412 0x1e000800300b2 0x1bca007c02d00b5) (w 0x4281850103de 0x2240364011803e 0x1b543e1852d016a 0x1ac41b3810b0066)) (q (w 0x1414029815b0c2a 0x8e4051822b00b2 0xc00880010546 0x3d40344013800a) (w 0x204141861704a2 0x4400980030002 0x1bcc1418080802f 0xc0008013002e))) (q (q (w 0x4406c801f0022 0x13fc35840118006 0xacc073401380b2 0xc05f82990562) (w 0x124c1d940178022 0xc1e083c300de 0x5200ec0110002 0x12dc00e8009069a)) (q (w 0xe439f8181044e 0x13c43bc81a700fa 0xfbc2528351073a 0x155412d859907da) (w 0x8ac0ad840b0976 0x4400180bd0d2a 0x2600282db0002 0xaf200ec06d0001))))) (q (q (q (w 0x16c00b805f03fa 0x540118019091e 0xb1400e821f0892 0x3ac004856705ca) (w 0x2fc30a80330816 0x12c36a80110002 0x8ac0ad818b00b2 0xa004c0050006)) (q (w 0x3c075401982ae 0x12ec11d400f8002 0x200ec0050006 0x123c00c401f810e) (w 0x540078023002e 0xb94162801f043e 0x240b4801d0ace 0x102c0c580590096))) (q (q (w 0x8ac0ad86150066 0x440008003017e 0x1600286d505b6 0x1400d80a1044d) (w 0x3ac00582730002 0x182c00984ff0002 0x16ac00984ff0c2a 0xa6c11c40058022)) (q (w 0xe00880030546 0x522002c00d000a 0x4400085f5000e 0x68003000a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h73 h96 h105 h107 h109 h120
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1222 96),Z2649,Z3942⟩,⟨(R u71 Z368 71),(R u96 Z1538 96),(R u120 Z2886 120),Z4044⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R u64 Z3267 64),(R u71 Z746 71)⟩,⟨Z954,(R Z2299 u41 41),Z3722,Z954⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1335 u89 89) u92 92),(R u120 Z2684 120),Z3975⟩,⟨(R u106 Z486 106),(R u96 Z1585 96),(R u57 Z2923 57),Z4099⟩,⟨(R u96 Z803 96),(R u101 (R u71 Z1988 71) 101),Z3385,(R u96 Z803 96)⟩,⟨(R Z1020 u92 92),Z2388,Z3791,(R Z1020 u92 92)⟩⟩,⟨⟨Z185,(R u28 Z1397 28),Z2762,Z3997⟩,⟨(R Z593 u92 92),(R u37 (R u1 Z1666 1) 37),(R u57 Z3013 57),Z4122⟩,⟨Z882,(R u106 (R u105 Z2147 105) 106),Z3509,Z882⟩,⟨Z1086,(R Z2484 u128 128),Z3875,Z1086⟩⟩,⟨⟨(R u7 Z316 7),Z1500,Z2796,Z4022⟩,⟨Z675,Z1818,Z3183,Z4151⟩,⟨Z912,Z2232,Z3609,Z912⟩,⟨(R u71 Z1167 71),(R (R Z2591 u113 113) u122 122),Z3908,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u120 (R u96 Z1226 96) 120),Z2656,Z3949⟩,⟨Z440,(R u96 Z1542 96),(R u120 Z2892 120),Z4049⟩,⟨Z758,(R u101 Z1934 101),Z3317,Z758⟩,⟨Z969,Z2349,Z3758,Z969⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1339 u89 89) u122 122),(R u120 Z2691 120),Z3980⟩,⟨Z503,Z1594,(R u57 Z2948 57),(R Z4106 u107 107)⟩,⟨(R u65 Z840 65),Z2011,Z3408,(R u65 Z840 65)⟩,⟨Z1025,Z2435,Z3830,Z1025⟩⟩,⟨⟨Z190,(R u28 Z1404 28),Z2773,Z4005⟩,⟨(R Z597 u92 92),Z1728,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4128⟩,⟨Z892,(R u106 Z2156 106),Z3563,Z892⟩,⟨Z1103,(R u57 Z2490 57),Z3880,Z1103⟩⟩,⟨⟨(R u71 Z322 71),Z1508,Z2817,Z4027⟩,⟨Z689,Z1857,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4156⟩,⟨Z917,Z2243,Z3653,Z917⟩,⟨(R u71 Z1174 71),Z2615,(R Z3923 u107 107),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2663,Z3954⟩,⟨Z452,Z1568,(R u120 Z2901 120),Z4058⟩,⟨(R u96 Z790 96),(R u101 Z1938 101),Z3328,(R u96 Z790 96)⟩,⟨Z999,Z2371,Z3778,Z999⟩⟩,⟨⟨Z160,Z1367,Z2722,Z3987⟩,⟨Z546,(R u96 Z1634 96),(R u57 Z2955 57),Z4111⟩,⟨Z864,(R u120 Z2051 120),Z3456,Z864⟩,⟨(R Z1046 u5 5),Z2463,Z3839,(R Z1046 u5 5)⟩⟩,⟨⟨Z264,(R u28 Z1414 28),Z2784,Z4010⟩,⟨Z609,(R u106 Z1752 106),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4140 u107 107)⟩,⟨Z901,(R Z2191 u41 41),Z3574,Z901⟩,⟨Z1120,Z2541,Z3888,Z1120⟩⟩,⟨⟨(R u71 Z331 71),Z1519,(R u120 Z2833 120),Z4032⟩,⟨Z702,(R u37 Z1873 37),Z3231,Z4161⟩,⟨Z935,(R u106 Z2263 106),Z3665,Z935⟩,⟨Z1194,Z2627,Z3933,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1254 57),(R u120 Z2678 120),Z3959⟩,⟨Z480,(R u96 Z1581 96),(R (R u120 Z2909 120) u128 128),Z4064⟩,⟨(R u96 Z798 96),(R u37 (R u7 Z1962 7) 37),Z3339,(R u96 Z798 96)⟩,⟨Z1009,Z2375,Z3784,Z1009⟩⟩,⟨⟨Z179,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2748 u113 113) u125 125),Z3992⟩,⟨Z577,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u57 Z3003 57),(R Z4117 u107 107)⟩,⟨Z873,(R u120 Z2056 120),Z3483,Z873⟩,⟨(R Z1073 u69 69),Z2472,Z3866,(R Z1073 u69 69)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1495 u89 89) u125 125),(R u120 Z2792 120),Z4015⟩,⟨Z657,(R Z1761 u97 97),(R u57 Z3118 57),(R Z4146 u107 107)⟩,⟨Z905,Z2223,Z3593,Z905⟩,⟨Z1128,Z2565,Z3900,Z1128⟩⟩,⟨⟨Z360,(R u96 Z1529 96),(R u120 Z2841 120),Z4039⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z739 71)⟩,⟨Z947,Z2268,Z3716,Z947⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z2644 u113 113) u123 123),Z3938,(R u120 (R u96 Z1217 96) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 (R u96 Z1223 96) 120),Z2650,Z3943⟩,⟨(R u71 Z370 71),(R u96 Z1539 96),(R u120 Z2888 120),Z4045⟩,⟨(R u71 Z748 71),Z1931,(R u64 Z3270 64),(R u71 Z748 71)⟩,⟨Z958,Z2329,Z3724,Z958⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u120 Z2685 120),Z3977⟩,⟨Z493,(R u96 Z1586 96),(R u57 Z2925 57),Z4101⟩,⟨(R u96 Z804 96),(R u101 (R u71 Z1997 71) 101),Z3390,(R u96 Z804 96)⟩,⟨(R Z1021 u92 92),Z2418,Z3809,(R Z1021 u92 92)⟩⟩,⟨⟨Z186,(R u28 Z1398 28),Z2770,Z3998⟩,⟨Z594,(R u37 (R u1 Z1678 1) 37),(R u57 Z3014 57),Z4123⟩,⟨Z883,(R u106 (R u105 Z2148 105) 106),Z3515,Z883⟩,⟨Z1098,(R Z2485 u128 128),Z3876,Z1098⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1505,Z2799,Z4023⟩,⟨Z677,Z1839,Z3204,Z4152⟩,⟨Z913,Z2233,Z3620,Z913⟩,⟨(R u71 Z1169 71),(R (R Z2592 u113 113) u122 122),Z3916,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1227 120),Z2657,Z3950⟩,⟨Z441,Z1551,(R u120 Z2895 120),Z4053⟩,⟨Z771,(R u101 Z1935 101),Z3319,Z771⟩,⟨Z970,(R u106 Z2366 106),Z3763,Z970⟩⟩,⟨⟨Z141,Z1341,(R u120 Z2692 120),Z3981⟩,⟨Z525,Z1597,(R u57 Z2950 57),Z4107⟩,⟨(R u65 Z843 65),Z2022,Z3410,(R u65 Z843 65)⟩,⟨Z1028,(R u64 Z2443 64),Z3833,Z1028⟩⟩,⟨⟨Z191,(R u28 Z1408 28),(R u120 Z2780 120),Z4006⟩,⟨(R Z598 u92 92),(R Z1734 u42 42),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4129⟩,⟨Z894,(R u106 Z2158 106),Z3568,Z894⟩,⟨Z1106,(R u57 Z2493 57),Z3881,Z1106⟩⟩,⟨⟨(R u71 Z327 71),Z1509,Z2824,Z4028⟩,⟨Z696,Z1865,(R (R Z3208 u125 125) u128 128),Z4157⟩,⟨Z921,(R u106 Z2260 106),Z3656,Z921⟩,⟨(R u71 Z1175 71),Z2616,Z3926,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2667,Z3955⟩,⟨Z457,Z1569,(R u120 Z2904 120),Z4060⟩,⟨(R u96 Z794 96),(R u101 Z1939 101),Z3331,(R u96 Z794 96)⟩,⟨Z1000,(R u106 Z2372 106),Z3780,Z1000⟩⟩,⟨⟨Z161,Z1384,(R u101 Z2729 101),Z3988⟩,⟨(R u28 Z554 28),(R u96 Z1635 96),(R u57 Z3000 57),Z4112⟩,⟨Z865,(R u120 Z2053 120),Z3458,Z865⟩,⟨Z1062,Z2465,Z3840,Z1062⟩⟩,⟨⟨Z267,Z1469,Z2788,Z4011⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u106 Z1753 106),(R u57 Z3106 57),(R Z4142 u107 107)⟩,⟨Z902,(R Z2193 u41 41),Z3575,Z902⟩,⟨Z1123,Z2562,Z3889,Z1123⟩⟩,⟨⟨(R u71 Z332 71),Z1520,(R u120 Z2834 120),Z4033⟩,⟨(R u7 Z719 7),(R u37 Z1879 37),Z3237,Z4165⟩,⟨Z938,(R u106 Z2264 106),Z3668,Z938⟩,⟨(R u96 Z1210 96),(R (R Z2641 u113 113) u123 123),Z3934,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1288,(R u120 Z2679 120),Z3960⟩,⟨(R u106 Z481 106),(R u96 Z1582 96),(R (R u120 Z2910 120) u128 128),(R Z4087 u107 107)⟩,⟨(R u96 Z800 96),(R u37 (R u7 Z1971 7) 37),Z3341,(R u96 Z800 96)⟩,⟨(R Z1017 u92 92),(R Z2379 u109 109),Z3786,(R Z1017 u92 92)⟩⟩,⟨⟨Z181,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2753,Z3993⟩,⟨Z579,(R (R u96 Z1656 96) u128 128),(R u57 Z3010 57),Z4119⟩,⟨Z875,(R u120 Z2057 120),Z3486,Z875⟩,⟨(R Z1075 u69 69),Z2476,Z3868,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1496 u89 89) u125 125),(R u120 Z2793 120),Z4016⟩,⟨Z659,Z1773,(R u57 Z3123 57),Z4147⟩,⟨Z906,Z2228,Z3594,Z906⟩,⟨(R u7 Z1148 7),Z2567,Z3902,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u96 Z1530 96),Z2843,Z4040⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z740 71)⟩,⟨Z948,Z2269,Z3718,Z948⟩,⟨(R u96 Z1219 96),(R Z2645 u123 123),Z3939,(R u96 Z1219 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1224 120),Z2651,Z3944⟩,⟨Z386,(R u96 Z1540 96),(R u120 Z2889 120),Z4047⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),(R u64 Z3276 64),(R u71 Z749 71)⟩,⟨Z961,Z2339,Z3733,Z961⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u120 Z2686 120),Z3978⟩,⟨Z497,(R u96 Z1588 96),(R u57 Z2927 57),Z4103⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),Z3397,Z811⟩,⟨(R Z1022 u92 92),(R (R Z2430 u107 107) u109 109),Z3820,(R Z1022 u92 92)⟩⟩,⟨⟨Z187,(R u28 Z1402 28),Z2771,Z3999⟩,⟨(R Z595 u92 92),Z1712,(R u57 Z3015 57),Z4126⟩,⟨Z884,(R u106 (R u105 Z2150 105) 106),Z3524,Z884⟩,⟨Z1101,(R Z2486 u128 128),Z3877,Z1101⟩⟩,⟨⟨(R u71 Z320 71),Z1506,Z2804,Z4024⟩,⟨Z678,Z1842,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4153⟩,⟨Z915,Z2240,Z3632,Z915⟩,⟨(R u71 Z1171 71),(R Z2593 u122 122),Z3919,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z61,(R u120 (R u96 Z1228 96) 120),Z2661,(R Z3952 u107 107)⟩,⟨Z446,Z1553,(R u120 Z2897 120),Z4054⟩,⟨Z773,(R u101 Z1936 101),Z3321,Z773⟩,⟨(R u28 Z972 28),(R u106 Z2367 106),Z3775,(R u28 Z972 28)⟩⟩,⟨⟨Z154,(R u28 Z1346 28),Z2697,Z3982⟩,⟨(R (R Z541 u73 73) u107 107),Z1598,(R u57 Z2951 57),Z4108⟩,⟨(R u65 Z849 65),Z2029,Z3432,(R u65 Z849 65)⟩,⟨Z1032,Z2457,Z3835,Z1032⟩⟩,⟨⟨Z247,(R u28 Z1409 28),(R u120 Z2781 120),Z4007⟩,⟨Z602,(R u106 Z1749 106),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4130⟩,⟨Z895,(R u106 Z2161 106),Z3569,Z895⟩,⟨Z1109,(R u57 Z2497 57),Z3882,Z1109⟩⟩,⟨⟨(R u71 Z328 71),Z1510,(R Z2829 u56 56),Z4029⟩,⟨Z697,Z1868,Z3211,Z4159⟩,⟨Z926,(R u106 Z2261 106),Z3658,Z926⟩,⟨Z1182,Z2618,Z3929,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1248 57),(R u120 Z2674 120),Z3957⟩,⟨Z478,(R Z1578 u32 32),(R (R u120 Z2906 120) u128 128),Z4062⟩,⟨(R u96 Z796 96),(R u101 Z1940 101),Z3337,(R u96 Z796 96)⟩,⟨Z1002,(R u106 Z2373 106),Z3782,Z1002⟩⟩,⟨⟨Z162,(R (R Z1388 u89 89) u92 92),(R u101 Z2736 101),Z3989⟩,⟨Z568,(R u96 Z1646 96),(R u57 Z3001 57),Z4113⟩,⟨Z868,(R u120 Z2054 120),Z3477,Z868⟩,⟨(R Z1070 u69 69),Z2468,Z3854,(R Z1070 u69 69)⟩⟩,⟨⟨Z287,Z1470,(R u120 Z2790 120),Z4012⟩,⟨Z652,(R u106 Z1755 106),(R u57 Z3111 57),(R Z4144 u107 107)⟩,⟨Z903,(R Z2194 u41 41),Z3589,Z903⟩,⟨Z1124,Z2563,Z3896,Z1124⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1527 96),(R u120 Z2837 120),Z4034⟩,⟨(R u71 Z733 71),(R u37 Z1880 37),Z3257,Z4166⟩,⟨Z944,(R u106 Z2265 106),Z3670,Z944⟩,⟨(R u96 Z1213 96),(R (R Z2642 u113 113) u123 123),Z3936,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1313,(R u120 Z2680 120),Z3962⟩,⟨(R u106 Z482 106),(R u96 Z1583 96),(R (R u120 Z2911 120) u128 128),Z4093⟩,⟨(R u96 Z801 96),(R u37 (R u7 Z1973 7) 37),Z3353,(R u96 Z801 96)⟩,⟨(R Z1018 u92 92),Z2382,Z3787,(R Z1018 u92 92)⟩⟩,⟨⟨Z182,(R (R Z1392 u92 92) u123 123),Z2758,Z3994⟩,⟨Z583,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u57 Z3011 57),Z4120⟩,⟨Z877,Z2059,Z3500,Z877⟩,⟨Z1076,Z2479,Z3873,Z1076⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1498 u89 89) u125 125),(R u120 Z2794 120),Z4017⟩,⟨Z661,(R (R Z1813 u97 97) u107 107),(R u57 Z3124 57),Z4148⟩,⟨Z907,Z2230,Z3595,Z907⟩,⟨(R u71 Z1161 71),(R (R Z2588 u113 113) u122 122),Z3904,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1536,Z2850,(R Z4042 u107 107)⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),(R (R Z3262 u123 123) u128 128),(R u71 Z742 71)⟩,⟨Z950,(R u37 Z2285 37),Z3719,Z950⟩,⟨Z1220,(R (R Z2646 u113 113) u123 123),Z3940,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1225 96),Z2655,Z3948⟩,⟨(R Z410 u41 41),(R u96 Z1541 96),(R u120 Z2891 120),Z4048⟩,⟨(R u71 Z751 71),(R u101 Z1933 101),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u71 Z751 71)⟩,⟨Z966,Z2345,Z3756,Z966⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u120 Z2690 120),Z3979⟩,⟨Z500,(R u96 Z1589 96),(R u57 (R Z2929 u41 41) 57),Z4104⟩,⟨Z833,(R u101 (R u71 Z2000 71) 101),Z3403,Z833⟩,⟨Z1023,(R (R Z2434 u107 107) u109 109),Z3821,Z1023⟩⟩,⟨⟨Z189,(R u28 Z1403 28),Z2772,Z4000⟩,⟨(R Z596 u92 92),Z1724,Z3052,Z4127⟩,⟨Z891,(R u106 Z2154 106),Z3534,Z891⟩,⟨Z1102,(R Z2487 u128 128),Z3879,Z1102⟩⟩,⟨⟨(R u71 Z321 71),Z1507,Z2806,(R Z4026 u107 107)⟩,⟨Z685,Z1843,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4155⟩,⟨Z916,Z2241,Z3652,Z916⟩,⟨(R u71 Z1172 71),Z2594,Z3920,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1239 57),Z2662,Z3953⟩,⟨Z451,Z1566,(R u120 Z2898 120),Z4055⟩,⟨(R u96 Z787 96),(R u101 Z1937 101),Z3322,(R u96 Z787 96)⟩,⟨Z993,(R u106 Z2368 106),Z3776,Z993⟩⟩,⟨⟨Z156,(R u28 Z1349 28),Z2700,Z3983⟩,⟨(R (R Z545 u73 73) u107 107),Z1605,(R u57 Z2953 57),Z4109⟩,⟨(R (R Z859 u89 89) u113 113),(R u120 Z2049 120),Z3451,(R (R Z859 u89 89) u113 113)⟩,⟨Z1038,Z2462,Z3837,Z1038⟩⟩,⟨⟨Z261,(R u28 Z1410 28),(R u120 Z2783 120),(R Z4009 u107 107)⟩,⟨Z605,Z1750,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4131⟩,⟨Z899,(R (R u106 Z2169 106) u122 122),Z3570,Z899⟩,⟨Z1111,(R u57 Z2503 57),Z3883,Z1111⟩⟩,⟨⟨(R u71 Z330 71),Z1517,(R Z2830 u56 56),Z4031⟩,⟨Z701,Z1870,(R u64 Z3221 64),Z4160⟩,⟨Z932,(R u106 Z2262 106),Z3663,Z932⟩,⟨Z1183,Z2619,Z3930,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1253 57),Z2677,Z3958⟩,⟨(R u106 Z479 106),(R u96 Z1580 96),(R (R u120 Z2907 120) u128 128),Z4063⟩,⟨Z797,(R u101 Z1941 101),Z3338,Z797⟩,⟨Z1006,(R u106 Z2374 106),Z3783,Z1006⟩⟩,⟨⟨Z178,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2742 101),(R Z3991 u107 107)⟩,⟨Z576,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u57 Z3002 57),(R Z4116 u107 107)⟩,⟨Z871,Z2055,Z3479,Z871⟩,⟨(R Z1072 u69 69),Z2470,Z3861,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z295 u69 69),Z1472,(R u120 Z2791 120),Z4014⟩,⟨Z653,(R u106 Z1758 106),(R u57 Z3112 57),(R Z4145 u107 107)⟩,⟨Z904,Z2195,Z3591,Z904⟩,⟨Z1125,Z2564,Z3898,Z1125⟩⟩,⟨⟨Z334,(R u96 Z1528 96),(R u120 Z2839 120),Z4038⟩,⟨(R u71 Z736 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4167⟩,⟨Z945,Z2267,Z3674,Z945⟩,⟨(R u120 Z1215 120),(R Z2643 u113 113),Z3937,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1331,Z2683,Z3963⟩,⟨(R u106 Z485 106),(R u96 Z1584 96),(R u57 Z2916 57),Z4097⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),Z3384,Z802⟩,⟨Z1019,Z2383,Z3789,Z1019⟩⟩,⟨⟨Z184,(R u28 Z1396 28),Z2760,Z3996⟩,⟨Z590,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u57 Z3012 57),Z4121⟩,⟨Z879,(R u106 (R u105 Z2144 105) 106),Z3501,Z879⟩,⟨Z1080,(R Z2482 u128 128),Z3874,Z1080⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1499 u89 89) u125 125),(R u120 Z2795 120),Z4018⟩,⟨Z673,(R (R Z1817 u97 97) u107 107),Z3158,Z4150⟩,⟨Z910,Z2231,Z3596,Z910⟩,⟨(R u71 Z1163 71),(R (R Z2589 u113 113) u122 122),Z3906,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u96 Z1537 96),Z2858,Z4043⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u64 Z3265 64),(R u71 Z745 71)⟩,⟨Z952,(R u37 Z2290 37),Z3721,Z952⟩,⟨(R u120 Z1221 120),Z2647,Z3941,(R u120 Z1221 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
