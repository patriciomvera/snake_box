import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (lf 101716705222823) (lf 44535120437257) (lf 69826572574823)) (node (node (lf 1187857) (lf 15301640244) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 51132995510293) (lf 139105067180221)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639145) (lf 1008927827197264028) (lf 3244315)) (node (lf 8264866511433774596240) (lf 106115691405495) (lf 57731273498697) (lf 3539285))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 58827831894059) (lf 1794255) (lf 1974385)) (node (node (lf 1234000593027235859) (lf 13087801408) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132504104607917) (lf 972895731106496662) (lf 140204578824383)) (node (lf 121506840682651) (lf 9224227824150620029082) (lf 140202699579551) (lf 3309867)) (node (lf 24741763391523) (lf 7084410014100092207262) (lf 15638257833) (lf 3514795))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 13758931085) (lf 1085498367650955440)) (node (node (lf 86321931657363) (lf 117661166649416) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608667668) (lf 123709622509721) (lf 3227907)) (node (lf 12819095707) (lf 35738221912093) (lf 1013431976714764496) (lf 3506487)) (node (lf 125905692565637) (lf 869299194305118368) (lf 16040943843) (lf 3506545))) (node (node (node (lf 9887797112474236461060) (lf 11543412780) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702695) (lf 62128917192721) (lf 1900760)) (node (node (lf 118209782145171) (lf 15301640276) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 14967070875) (lf 3244303)) (node (lf 35736342700049) (lf 1564735) (lf 1062975421309026468) (lf 3342663)) (node (lf 127005338443943) (lf 125907840344261) (lf 139104396091621) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 99135754527527676485877768) (lf 69826438324271)) (node (node (lf 5435957257) (lf 17046683700) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 52232641372183) (lf 139104999932092)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 69825498701911) (lf 3522845)) (node (lf 2617548835) (lf 106115691372719) (lf 57731273269289) (lf 3490135))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 1925339) (lf 111225898279995991999184976)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 53332287348821) (lf 140204511707326)) (node (lf 8117414157133615939724) (lf 1548349) (lf 53332690051153) (lf 3457327)) (node (lf 29140078370853) (lf 96716463925156082222497824) (lf 15638241481) (lf 3424615))) (node (node (node (lf 40134925950981) (lf 13892911144) (lf 40134925950981) (lf 40134925950981)) (lf 130303739076749) (lf 647239) (lf 2056371)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (lf 1396149973103861782) (lf 15101272217) (lf 3449251)) (node (lf 14966841503) (lf 106115557187757) (lf 1013430876934635680) (lf 3506491)) (node (lf 56627600613411) (lf 565315) (lf 1941613) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 138550008840236) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 123709085556881) (lf 15571026104)) (node (node (lf 1253401) (lf 17046683732) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 1810525) (lf 3457297)) (node (lf 106113677910173) (lf 69823350956091) (lf 1612349146718330918) (lf 3457353)) (node (lf 6715398561535624495238) (lf 1026930679425286276) (lf 139104396091565) (lf 1105972)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 128105521160329) (lf 8560226109437932765320) (lf 140203773485287)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (lf 132503030849709) (lf 122610110882003) (lf 70927023726655)) (node (lf 102814874558611) (lf 1414164371881812010) (lf 69825364418591) (lf 3211559)) (node (lf 11208532131) (lf 140200686117023) (lf 62129453998121) (lf 3244383))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 6241787981) (lf 111225898279995991730552880)) (node (node (lf 46730922074131) (lf 1597524) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 53332287348761) (lf 70927023743073)) (node (lf 4228112411) (lf 68723839311931) (lf 106389051217826615441096736) (lf 3391797)) (node (lf 55528894308389) (lf 96718788228421268019740704) (lf 132506789159081) (lf 3391851))) (node (node (node (lf 40134926082057) (lf 125355600674856) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 1695943) (lf 137454121795762)) (node (node (lf 30238650343447) (lf 14362992726) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957927) (lf 6376087579) (lf 3383707)) (node (lf 35736342749209) (lf 139100906021037) (lf 15772475619) (lf 3408193)) (node (lf 30239724199971) (lf 1728707) (lf 62129722662957) (lf 3383707))) (node (node (node (lf 918828891648401540) (lf 548916) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 132505178546321) (lf 16980599003)) (node (node (lf 84628054144109948558278664) (lf 138552827412566) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737953558553) (lf 68725987057749) (lf 3326231)) (node (lf 123708011454623) (lf 69823350956063) (lf 131407143526567) (lf 3195211)) (node (lf 57727112224777) (lf 98531217785703672605851654) (lf 130307497500845) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 32438747504683) (lf 1695949) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 13087752250) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 119311441649815) (lf 1720445434923302974)) (node (lf 1286173) (lf 105016045559979) (lf 140202833862871) (lf 3424553)) (node (lf 15235080355) (lf 140200551866543) (lf 128108608659625) (lf 3408225))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 1417261) (lf 14832771277) (lf 132507057856721)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 48933972287513) (lf 70926889525313)) (node (lf 10805829783) (lf 33539064438813) (lf 106390194929469984315408416) (lf 3359031)) (node (lf 125905424130211) (lf 106115691389089) (lf 7449976939) (lf 3408241))) (node (node (node (lf 7379454313395251101828) (lf 11543150636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 62128917192781) (lf 827477)) (node (node (lf 47832447049751) (lf 16912449615) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 16846135515) (lf 3195149)) (node (lf 35736342732825) (lf 139101174472861) (lf 130307497681093) (lf 3522881)) (node (lf 88859811120685952352403462) (lf 55531042054213) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 1433759) (lf 1695796) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 8855378520966094717072) (lf 17114816699)) (node (node (lf 84628054252200188107194376) (lf 126459138850916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339638497305) (lf 139103053766813) (lf 3473689)) (node (lf 123708011454621) (lf 69823216705583) (lf 1071984270166769830) (lf 3211601)) (node (lf 89464347826474012186542088) (lf 8486430125394151096454) (lf 1957999) (lf 14362402902))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160359) (lf 99135754527527676485877828) (lf 62129856897071)) (node (node (lf 1140957193) (lf 15435874356) (lf 1140957193) (lf 1140957193)) (lf 35737416572945) (lf 6241820693) (lf 139104127525053)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 12416639129) (lf 1826911) (lf 3277083)) (node (lf 8265006124671624773784) (lf 106115691405487) (lf 57731273498665) (lf 3359063))) (node (node (node (lf 4630683653) (lf 131951596797976) (lf 4630683653) (lf 4630683653)) (lf 58827831861283) (lf 1925327) (lf 62129856716849)) (node (node (lf 14161191059) (lf 13893107776) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 999917878962077846) (lf 140204578693311)) (node (lf 121506572230797) (lf 9224227824150619963546) (lf 8265145767599913156766) (lf 3391789)) (node (lf 29139809902627) (lf 9371810785588483047582) (lf 16175145189) (lf 3539297))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 85772108734610) (lf 123158724870216) (lf 85772108734610) (lf 85772108734610)) (lf 1499191) (lf 14564384969) (lf 3252619)) (node (lf 14966579355) (lf 33538661785629) (lf 1013431976714764448) (lf 3522871)) (node (lf 774711505958748292) (lf 869299194305052832) (lf 16040943787) (lf 3539313))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 101553901283135817486237712) (lf 1900728)) (node (node (lf 118209782210711) (lf 15435874388) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 14698569883) (lf 3260687)) (node (lf 53328528744465) (lf 35738356244535) (lf 1062977070777794724) (lf 3375433)) (node (lf 127005875314855) (lf 125907571875973) (lf 132507057823949) (lf 11275395112)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 128105521160357) (lf 99135754527527676485861384) (lf 140203907735787)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 91882494582086001678942224) (lf 1540282755513507910) (lf 1139548160517701820)) (node (lf 10404368998033204142098) (lf 864792845495894168) (lf 53332690001951) (lf 3440927)) (node (lf 2885984291) (lf 106115691372703) (lf 62129454227529) (lf 3539287))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 1053962173398220994) (lf 111225898279995991999184944)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 48934106603593) (lf 140204511576254)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 53332690018337) (lf 3522863)) (node (lf 24741763391493) (lf 96718788228421268288241712) (lf 15638241449) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 11274977320) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488486564) (lf 778319) (lf 1859795)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501730326) (lf 14564270233) (lf 3482023)) (node (lf 1318945) (lf 106115557187741) (lf 15504023779) (lf 3195197)) (node (lf 30239724216359) (lf 581699) (lf 62129722712165) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 12214255668) (lf 112711552868493) (lf 112711552868493)) (lf 16040452267) (lf 132505178579089) (lf 15571026104)) (node (node (lf 18143619768341) (lf 123159664394326) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813353) (lf 53332555817045) (lf 3358995)) (node (lf 123705863954589) (lf 35738356211759) (lf 1612345848116068390) (lf 3490121)) (node (lf 8486285992611741450374) (lf 1630279) (lf 132507057627309) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 131407411994799)) (node (node (lf 11879456905) (lf 131953610063926) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 119311441748119) (lf 69826438225983)) (node (lf 120409073885339) (lf 1414164371881811994) (lf 105785658223678075989245982) (lf 3260711)) (node (lf 11476967587) (lf 105015911309487) (lf 132506789404901) (lf 3318163))) (node (node (node (lf 73735) (lf 13087506460) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 5167947789) (lf 111225898279994892218925104)) (node (node (lf 15944596496389) (lf 14362894422) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827363070096) (lf 48934106505241) (lf 70927023743041)) (node (lf 6375596059) (lf 33539064504365) (lf 106390194929471084095537184) (lf 3424565)) (node (lf 55528894341157) (lf 96718788228420168508112928) (lf 15638012073) (lf 3441003))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 1827023) (lf 1024101)) (node (node (lf 47830836387863) (lf 15034081376) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091751) (lf 1558297154291458074) (lf 3178761)) (node (lf 53328528793625) (lf 139100906021021) (lf 15504007331) (lf 3440961)) (node (lf 56628540137507) (lf 1859779) (lf 62129722466349) (lf 3408255))) (node (node (node (lf 9961593105864873607174) (lf 1597492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 132506252353681) (lf 16980598971)) (node (node (lf 84628054252200188107210772) (lf 125359358771296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772715033) (lf 53332555767837) (lf 3375385)) (node (lf 106113677893785) (lf 34638576148527) (lf 1071984270166999238) (lf 3244363)) (node (lf 89462576903014139050622984) (lf 98531217821735768159698950) (lf 139104127393965) (lf 1695879)))) (node (node (node (node (lf 2483101701) (lf 10201235480) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 1679555) (lf 9372026984762365821102)) (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 122609976631447) (lf 14093889002892771967038)) (node (lf 85837127537679366701088780) (lf 105016045559963) (lf 140202833862815) (lf 3457321)) (node (lf 15235113123) (lf 140200551866527) (lf 16175145191) (lf 3440993))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (lf 26941055131685) (lf 15906513101) (lf 1085498367919587536)) (node (node (lf 46730922074117) (lf 16107724912) (lf 46730922074117) (lf 46730922074117)) (lf 12550824099) (lf 53332287234073) (lf 70926084087873)) (node (lf 12819112095) (lf 35738221977645) (lf 123710025212121) (lf 3408183)) (node (lf 125905692565667) (lf 106115557171377) (lf 1630363545496281130) (lf 3441009))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 62128917192777) (lf 827445)) (node (node (lf 84023517546408279781031942) (lf 17047347326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7010591510958326464662) (lf 14832853147) (lf 3244301)) (node (lf 53328528777241) (lf 139100905906333) (lf 1062977070778040516) (lf 3547567)) (node (lf 100616656707747) (lf 46734143692805) (lf 139104127639781) (lf 3539327))) (node (node (node (lf 1695903) (lf 688180) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 14698602707) (lf 16846250171)) (node (node (lf 119307817394327) (lf 131956697071716) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 139103322218701) (lf 3490073)) (node (lf 123705863905425) (lf 69823216705567) (lf 1071983720075411622) (lf 3342673)) (node (lf 89464347826477860678582280) (lf 8486466157489704943750) (lf 62129856929895) (lf 15033491552))))) (node (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (lf 101716705222821) (lf 99135164195684672269221896) (lf 69826572574767)) (node (node (lf 3288473613) (lf 16107044916) (lf 3288473613) (lf 3288473613)) (lf 62126769446953) (lf 12544200349672429617172) (lf 139105000063196)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 12953526441) (lf 53332690034775) (lf 3326235)) (node (lf 8265006124671624741008) (lf 106115691405471) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 1794243) (lf 70926084186193)) (node (node (lf 10403111059) (lf 12885590080) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 999917328870719638) (lf 140203773386943)) (node (lf 8117288054694580748428) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 3457325)) (node (lf 55528088969251) (lf 1581121) (lf 132506789388489) (lf 3359079))) (node (node (node (lf 22541666164741) (lf 109962437656616) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125901) (lf 15906480269) (lf 2056419)) (node (node (lf 83572884127876) (lf 125357748158536) (lf 83572884127876) (lf 83572884127876)) (lf 34638307581975) (lf 14564384921) (lf 3326211)) (node (lf 12819095703) (lf 68723570810909) (lf 1013431976714698912) (lf 3359035)) (node (lf 1368103) (lf 869299194036617376) (lf 15772442795) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 125355869110316) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 132505178579145) (lf 1769656)) (node (node (lf 6715326495144419672198) (lf 16107044948) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 16846119067) (lf 3293455)) (node (lf 53330676293657) (lf 35738356244527) (lf 1892455) (lf 3408201)) (node (lf 127005875298467) (lf 125907840311429) (lf 132507057823917) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 10200973336) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 119310502125765) (lf 140203907735783)) (node (node (lf 5436219409) (lf 109963377180726) (lf 5436219409) (lf 5436219409)) (lf 97318524526761) (lf 1540282755513507862) (lf 139104060407996)) (node (lf 102815008792731) (lf 1531963) (lf 69825498701855) (lf 3359011)) (node (lf 2886000675) (lf 140200686117047) (lf 62129454227497) (lf 3359067))) (node (node (node (lf 10000375941) (lf 10469408796) (lf 10000375941) (lf 10000375941)) (lf 102816082649251) (lf 1679437) (lf 111225344864161882050265136)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 8855301943827497320616) (lf 48934106603545) (lf 140203706269886)) (node (lf 1302559) (lf 35738222026797) (lf 53332689952801) (lf 3309873)) (node (lf 55528357437477) (lf 96718788228421268288241696) (lf 16175145161) (lf 3506535))) (node (node (node (lf 40133852274697) (lf 117659019165736) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 909391) (lf 1859763)) (node (node (lf 30238247673875) (lf 688207) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 1008925627905540248) (lf 3522821)) (node (lf 18144022470681) (lf 139101174472891) (lf 15772459235) (lf 3350935)) (node (lf 56628003282983) (lf 1614019) (lf 62129722712109) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 12482723892) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 132506252353737) (lf 17114833147)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 31339772813337) (lf 53332555816989) (lf 3227927)) (node (lf 106113677910169) (lf 69823350956087) (lf 13208364209916567142438) (lf 3539273)) (node (lf 1384489) (lf 56630687899719) (lf 139104127590605) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 10201096216) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 140203773485231)) (node (node (lf 14026940553) (lf 138550679928886) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 122610110881991) (lf 1720445434923434078)) (node (lf 120409073868947) (lf 1414164371814563866) (lf 123710025195735) (lf 3375401)) (node (lf 11476983971) (lf 105015911309471) (lf 15638257893) (lf 3342687))) (node (node (node (lf 188423) (lf 13892812828) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 7315496973) (lf 132507192107241)) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 53332287332425) (lf 70927023611969)) (node (lf 6375596055) (lf 33539064504349) (lf 106390194929471084095471648) (lf 3473717)) (node (lf 88255274414894044227608580) (lf 106115691421881) (lf 8855486620552901755048) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 131952670539816) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 1958095) (lf 1024085)) (node (node (lf 47832447000599) (lf 15302516836) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 14967087323) (lf 3326217)) (node (lf 53330676293663) (lf 106115557073053) (lf 15772442787) (lf 3473729)) (node (lf 56628540203047) (lf 1613893) (lf 132507057873125) (lf 3441023))) (node (node (node (lf 1302673) (lf 13422362676) (lf 1302673) (lf 1302673)) (lf 26941189365801) (lf 8855446076609906966728) (lf 17114816747)) (node (node (lf 84628054252196339615170568) (lf 131956428636256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542185) (lf 53332555702301) (lf 3408153)) (node (lf 106113677893777) (lf 34638576148511) (lf 1071984270166999206) (lf 3342667)) (node (lf 89464347826477860678582308) (lf 127008023060679) (lf 8855504637150434525356) (lf 688135)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 58826892337187) (lf 1794253) (lf 9372026984762097385646)) (node (node (lf 7674638256168252833928) (lf 12482936890) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 999917878962176198) (lf 1720444884026638398)) (node (lf 85837127663781805736280084) (lf 7010609527555859234970) (lf 140202699612375) (lf 3506473)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 132506789404873) (lf 3473761))) (node (node (node (lf 1237127) (lf 11274715176) (lf 1237127) (lf 1237127)) (lf 33538393350181) (lf 14832738501) (lf 1085498367919587504)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 123709622509769) (lf 3187075)) (node (lf 14966595743) (lf 35738221977629) (lf 123710025212113) (lf 3424567)) (node (lf 125905692598437) (lf 106115557171361) (lf 16040960235) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 13087637548) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 53331750363153) (lf 696373)) (node (node (lf 118207768879251) (lf 14362001492) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552530086) (lf 14967070931) (lf 3162383)) (node (lf 35736342732817) (lf 864795044787617948) (lf 1062977070778040484) (lf 3227973)) (node (lf 127004935774371) (lf 97926681079912863791333380) (lf 130307900350637) (lf 10200743943))) (node (node (node (lf 1695919) (lf 14362001460) (lf 1695919) (lf 1695919)) (lf 26941055115281) (lf 14430134419) (lf 16846119099)) (node (node (lf 7969714099905612644488) (lf 138553766936676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 139103322218653) (lf 3522841)) (node (lf 123708011454617) (lf 69823216672815) (lf 1908841) (lf 3375445)) (node (lf 89464347826477860678565896) (lf 1646665) (lf 69826572574827) (lf 15301640199))))) (node (node (node (node (node (lf 1204357) (lf 16912449543) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 99135754527523827993837576) (lf 69826438324327)) (node (node (lf 2214731785) (lf 16912449588) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 1761367) (lf 139105000063164)) (node (node (lf 32437539397651) (lf 139654083887216) (lf 32437539397651) (lf 32437539397651)) (lf 12953526425) (lf 69825498701915) (lf 3391773)) (node (lf 8265006124671490523280) (lf 140200686117051) (lf 62129454243881) (lf 3473751))) (node (node (node (lf 78582687194285503361908741) (lf 139648178307096) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102816082665643) (lf 1925315) (lf 70926083956785)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 1777753) (lf 140204511707358)) (node (lf 8117414157133615939732) (lf 9224227823600260169882) (lf 1843297) (lf 3359023)) (node (lf 55528357404707) (lf 35738356260897) (lf 132506789388457) (lf 3408231))) (node (node (node (lf 40133852209157) (lf 11274936360) (lf 40133852209157) (lf 40133852209157)) (lf 103915728511141) (lf 663631) (lf 2056403)) (node (node (lf 85772108734596) (lf 126457259802696) (lf 85772108734596) (lf 85772108734596)) (lf 1396149973103861798) (lf 15101272265) (lf 3350935)) (node (lf 14966579351) (lf 95509714816837451367415836) (lf 1013431976446263456) (lf 3391803)) (node (lf 30239321546787) (lf 869298094524989600) (lf 9224444023324234498218) (lf 3449251))) (node (node (node (lf 95117487743109) (lf 131952938975276) (lf 95117487743109) (lf 95117487743109)) (lf 11745452199) (lf 132506252353741) (lf 15571026104)) (node (node (lf 7895918115861830975622) (lf 16912449620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 9224371956933029675162) (lf 3326223)) (node (lf 53330676293649) (lf 35738356244511) (lf 1612349146718330950) (lf 3424585)) (node (lf 127005875364007) (lf 918844288368394372) (lf 139104396091597) (lf 425991)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 119310502125705) (lf 140203907735727)) (node (node (lf 82209907429036952849055752) (lf 12214501430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783085) (lf 1540279456911376406) (lf 2089087)) (node (lf 120407194837147) (lf 34638576050203) (lf 69825364451415) (lf 3227941)) (node (lf 1306066984232058915) (lf 140200686117039) (lf 57731139051561) (lf 3211615))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 5436448837) (lf 111225898279995991998988336)) (node (node (lf 29138736029715) (lf 688195) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 53332287348809) (lf 70927023841377)) (node (lf 2080595991) (lf 35738222026781) (lf 106390194929471084095537232) (lf 3375413)) (node (lf 29139809902597) (lf 96718788228421268288176160) (lf 16175145129) (lf 3539303))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 8707709974640019669132) (lf 1712335) (lf 1728691)) (node (node (lf 47830433718291) (lf 1695828) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091763) (lf 1794139) (lf 3547567)) (node (lf 35736342749213) (lf 103916399599773) (lf 15369789603) (lf 3375425)) (node (lf 56628540153895) (lf 1630403) (lf 62129722662989) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 12885426228) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 123709085524113) (lf 16980599019)) (node (node (lf 18143619751945) (lf 131955757547606) (lf 18143619751945) (lf 18143619751945)) (lf 35737953558569) (lf 53332555767885) (lf 3277079)) (node (lf 123705863954585) (lf 69823350956079) (lf 131407277777095) (lf 3162443)) (node (lf 57727112241189) (lf 98530627489893313900199942) (lf 139104127590573) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 12175328519692063703106) (lf 140203773452463)) (node (node (lf 11879587985) (lf 105565599039546) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 122610110881943) (lf 1720445434923434046)) (node (lf 981871590655615122) (lf 105016045559987) (lf 140202833862875) (lf 3408169)) (node (lf 12013854883) (lf 140200551866551) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 319495) (lf 10469670940) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 14027432133) (lf 132507192107217)) (node (node (lf 46731190542357) (lf 15302418532) (lf 46731190542357) (lf 46731190542357)) (lf 12282388643) (lf 53332287332377) (lf 70926889525345)) (node (lf 86441664369572614550798358) (lf 68723570860085) (lf 106390194929471083827036192) (lf 3522869)) (node (lf 95119098552483) (lf 106115691421873) (lf 1925227) (lf 3375473))) (node (node (node (lf 110511187435657) (lf 138549740404776) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 1712209) (lf 1024053)) (node (node (lf 47832446984211) (lf 16107823216) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 14832853203) (lf 3178765)) (node (lf 18143888220177) (lf 139101174472877) (lf 1876069) (lf 3506497)) (node (lf 88859811084653856798556166) (lf 46734412161093) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 1433745) (lf 647220) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 8265082710607389065360) (lf 17114816731)) (node (node (lf 84628054252200188107210760) (lf 138553498501216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542169) (lf 139103322218715) (lf 3424537)) (node (lf 123705863938193) (lf 69823216705591) (lf 1044962122311188646) (lf 3178833)) (node (lf 89464347790445215167578120) (lf 7896134315035445444742) (lf 9298226494919463764140) (lf 1106004)))) (node (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (lf 58827831877675) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 999917878962176150) (lf 140204578824415)) (node (lf 85837127663781805736230924) (lf 9224227824150620029098) (lf 140202699612319) (lf 3522857)) (node (lf 1351717) (lf 140200551833759) (lf 15638257865) (lf 3490145))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 90671650296583557193433100) (lf 15906480325) (lf 1085498367919390896)) (node (node (lf 46732801187861) (lf 13422461000) (lf 46732801187861) (lf 46732801187861)) (lf 837769598262853778) (lf 15101272279) (lf 3195139)) (node (lf 10671579287) (lf 68723839311925) (lf 123709890961617) (lf 3473719)) (node (lf 125905424130181) (lf 869299194305118384) (lf 15906726059) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 91277957943850287122169894) (lf 62127843385361) (lf 15638143161)) (node (node (lf 118209782161559) (lf 15033172052) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 16846151899) (lf 3211535)) (node (lf 53330676293661) (lf 1135011022429847708) (lf 1044961022799544484) (lf 3227975)) (node (lf 100617059377319) (lf 97926681115943859833552900) (lf 139104127639725) (lf 10201653272))) (node (node (node (lf 927837191354318982) (lf 15033172020) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 981902380672499858) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 139653278580836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953526455) (lf 139103053652125) (lf 3195163)) (node (lf 123708011454609) (lf 69823216672799) (lf 62129454243941) (lf 3391829)) (node (lf 101716168335525) (lf 57729796874309) (lf 62129856929839) (lf 15301927012))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8c148807e950308a418f47018cf60c7a360c10b00061b0438044d989b2135435547eb8c920b7216dc7eb00fe0ad401e803f05b51fae44d87ea94ff0ad41a78a7a94fb0ad453dc67b04560c7a53cc60b0d5129de21c84430c7d29be33d85bd0d510a5e1a5829714dd29d6288850f12e10a5e33c838706960a5c4ef810d063a0c8415d8a590d5129ce0de856294e3184435449e1839e18042b647b587ea128a371c7b50dc50c8e30689e114a90c76191864906390d261a48a6f870e0f0a536c59d0c1a1902535c45508a215e2534c4d709aa1272533c38b071201fa532c03f008215e2531c39d073e01fa530c45b0c6507860f086170ae9297e2d2855a94bb032424f47eb8fd601fa52dc54b0a9a187a52cc5c3046906fe0df855c94af1abc34c475d8f8a1d7252ac60d0ae50b3e32482cf0d511e162c283ed0806122c3c187628d9303540ad848d0a661b243c249eb8c8e0f44344868709ae27aa529c4bf093d1dd649e8714882f1dd420b4a5192720eb2527c5e50ac5293651188e88cd70c1433547398de61f4439c82ca949711742044a498f3614e2523c2f106c60ea449c829e948b16b4263866893270344066892e8e37264c38d4a13897e199214fc0d505910a3e14f828f00fd1bf625d8a128def1f1c37b46cf8d9e1bf236fc6df00e5290e0d882f914830b0439880f8947f196c4444a3d87da159a51dc66d144a23a251cc7530e7a27d251bc59f0cc11b2e365871a946b10ec21c868c926724cc0fe47198f8e1c62519c5930ab928c605b8a12945f259c29c493392661c62516c45b0a7128ae1978a2a8ee71dcc20b4a2b82b20eb2514c28505f601440fe80f9144f1c6c3df86f8944b19b4511c65d1111288625b816501e5287e2798a1d896a0f642424a1b860e286626286649427056c5094a178b52198250ac4b91427014407c4a118606283e2648664941b0d5c3464a0b8be61a32504c5ed0ab9281e0ed82dc940b0cb41d54a0380de0942500c1cb06e60b1a37dc7a10df5246e322854d12361a124ffc9330ded27f6262898093f70d44115824e93f3164422d840881bf037c17049f78a960fd42cb857693ab167c4ea49f5839e0b1a4f9c583039e07d24f8c5950ae926fe0e7858903f126f64de8687087a26fa4f7c5a30cc51dbe22c8461082e01843b787c90dad1e0e3e8878293db0ad41c0832093d7110c2df842a93d3136c08b49e78c16175c31d49e58a2a11ec24e4295852a01fa4f1c5d50a9a156a4f0c6450d51269633689a493bf0aa414b807e93bb11c403f49db812e099403f46bd8d7a1dbc20b49d98512118431949d78b7a186c138826b063d26f634686890bae179c4de49d587ea26743258576830f18042c389128307060c03a818693a7050c270852493a30ddc16449cd844e01fc1cac10d072a0c82113c2271399273e30086288ee31dc420b49cd87260c7a4e5c98b0765267e195899e93930e641cd807e9213146435546f184520c92363c6730cf224221c2c6f1082e1b1c3ba438387060e124e3c5090d3127161a9868893870e5c16f49c18b5a19824dfc66f137b19c421549bb86760cac42d4979871e0e4403f47a592f21e924dcc65d136f195c47349b5934226ce43d89b18cb222024d7c54b0ab526b62f7855c8e0f1f3438349ab8bc2157214ec29d0bd2190a4d4c43f087a1a124d3c4c90cd5269630686a8934719b434249a18cb61974470499f86c60ea2193c679064d26761fa84a093370c244c84999871a1aa21c2c38500fd265e1c482e2932b098c09d807e93271b2c39a4991899619aa384c6cf0e111c963df8724931b17a434346c98d921e6a4b2c4cb13191bfe3e586fe8e471f34391477f8a7225943bf498f8bde1a1a4c6c5a90ccd262e16089150ea124fe49f8706916322c400b498988da104a4c3c7f7119e01fa44cc8990fd6005a4c2c66d0d4d1c4e3da87129307251c1d549818b2a198249dc363127525fe4ae879692fb17b42b0843d0d1925ee49b87148e871d0c24686cf0f1525e63e887b692ef03cc4bac7390fa21bca4b9c6030bf625c603984170dbe1f2c3b8496f85ba0b840a280e692db168c330496b8cda1a1a4b4c5950cc5259e3ab879f8f421e7a4b2c7cd0f3125464ae87b6928f1a5c3e7c9470f9d1d663ac89510d311ea63e387a892c71b3c3a149618b5615724afc4f302be14ca4aec7d10f9d256e17d83b092b3152c2cc857492af04fc05280e48da31b443c1848c92ab1804315495382b20eca4a8c6cf0fb5253e2a58574929b1f5439ec7c70e79252e3ea89498f8e1e124a3c7d10e9d1cde3678736928b18dc2a247318e621f3437a494380e6014c36e87c90da525063b086e780e61b1c373423784a209340c98236927f1f343a8493d8fa21e9249dc2ef04f6073c1d482c712731d3c49bc7d10e7124d62d7866292671f1c3a94931823e047402f8107020a24be00180730d7e1f2c36f46db80c6041c36d86c380061b0636186c0925b197445f492b8cb62312494c8c50cb621d2493c47b0949249632c88c492471b3c3ac49218cba21d248fc0c9059124763e6877e923713dc27d842a923301d403b83a0922f000c20b86c10f8a1dca399c6c90e6524563e6873082ef05dc0b5807e884f109c00b4913839e15a2488c0d50962123a487c0d90a16123227ac45909ea14e2486c2810755242e17482f11019) (ReplayFast.packedGroup 6 0x56c27984b7007226f23fdc9f512f607d2364c7ed0d92203443d886d105a0d8c05b815914561d3c3a989370dee0a7c50a8875098621f23dec6890d1a19bc33885f3002a004c44c476b802a004c3b546c9874a0ffe18586648673014425d89f8858b1a24346866f0ce217cc099c0150f79041e4368339020e21b417984a71072201c45e88d9016e04cc26384c311ee23c4279815b01aa03cc37986f50ffa24dc38383730ff60b2a083c86d05e6129c4168133098e130c43e80d5016e21fc279815b0d9203cc28185090de6289449b829f06c2041a099c887016e0bcc253813305890d2628186aa858b129c43e84bf10fe0b140ad84f3016e0bcc07c86f30dea1be437b89370e0e2474365879b023e1214299853900ba0f2422588750fce0ffc0478a0106911ffe3fb887486730ce441647fd8de61bd449b8707058e1f2c3fdc11f038e01741a447f986ee010c3be89370ff227423bec77d0f2e1056242853907aa115c20a47f98096011449b82c70f96071c4c947f7942e26d23f9c5d111011fc607a897513a11f961ed84848fc721b44168027110d0f2e3a08727091d009e05b80270267035409986f301ea0b1602888748267035449b8783053e27445438361144a140c083c6ab111100e622d86f71491009e05b86610afa21d4028803902b605340ab887f0a92115c01380f50de61be449b870b13a2289434285c90c72221413f8632804f115c028857d020e009c1bb82c5144a1a142e48639110a09fc0fd86330e321eea083c0510e2a1d8c047840908160f2c22483db1326072c13a81fa804f00d402880b7126e1d143e589f50fde10243b6871f011e041c02f83db0356009a083c87110ee1f8a01cc87500a219842be80b701f21bcc37a86f90dee24dc3a28707123a1b2c3cd803910fe13cc29c8533143a121408e845d08b604cc1e483db020e042404787e513a2144c3c886c30ffa168c40147e5816e13cc24283c90a72111c3f283730fc5023e0e381a103f100e605b805101f21be437486f3126e1bdc2be85490a86115c281840908160f6c3f8803913a228943428639087611e4040808f06ea0dcc3f78137839e0b2a047c6e9081200e40478105026d1fc63748051081211241e586cb006a03440478373058a07ec0fc827d0342264a047c7cb13ea1ba420487ef04fa017404747ef889225041f947ed85de0bc440547e5816e13cc29c8485088e0f244c9443f8b2a152c2af855d087e01623f1c99304320c423f0c59b0cc11f7e03a82ae8fa303240e289d48f9b06b40fe47cb83960b1a3cac6110ae50b6e3738794853718442a885c6851b0a6c14682da8f9308a438080148f8f0af453d80128f8b19f427344db8a9a1942193c2b5072e0c9a212c2bd0576109208ac4db0cfa04543dfc2bb0649045633e8425022a0af41924115822a10923dec0130f611ece1a789cc802f201400b47ab8ff61eaa3d0c7df0f411e4e3f687928f1b1fa43c647b18fee22c23c4c7f90f111dc640087708ed71f843b547698ffe1da23b3c7e30ecd1d7e3f2875e8e9b1fc43a6442b8fe610aa1e7c041079d0fee22883fa87ef11441fb43f988a20fe21f9c44907e50fc622483f087df11241f743f387960fca1f8c3cb07e10fbe1e583ee88571fbc2154015802a10aa005c00b0855004e009842a802f22ec00b47ab916a005a3d0c817002d1e4e45080168f1b21cc00b47899166005a3b8c8b9002d1dae41980168ed322dc00b47679086005a3afc85d002d1d364568016884b109400b43cf879e005a1e8c3d1002d106e20d801687a70f4c00b40038e9a000a382c74d0e091b563a686d480e71e4c039470f8f8a1c3a376c7c50dd91d6e3e2875e8e971f2c3b846bf8f961afa3a3c7cb0e951b663e586d88d9b1f24366425f8eb6097a013c75b004d1c7e3ad871e8e571f1c3b346e58f9a1b92394c7cd0e8d1c9e3d087888e1b1e843b546dd8f7e1b72047c7bf011d1c2e3df87bc8dd71efc3d546e98f7e1da2269c7d109a51b863e886e0831f1f440c740a18fa202822ddc7b30b751b963d885ba89a71e34269425f8e56097a370c72704bd1b76394825e831f1c340c741378e1604da050c6eb0141023e374808e80e71b9403946cd8dba01ca362c6e100e5009e366802680071b140014349867224c214bc349052d264e01a899294531644514476f888e1dba4e6c2b5139926f625a8a30879b0f344de49d788aa275a49dc32d1275250e0198942950f12b454349d98d76276248dc3d31235267e174899e951f0c1c4c8434985420d224eac4c313a927ee2ef89fa844f0ad411341d9806e07620ebc03703ad118e223846287bb0f241ee45138896144a1efc3c907bd014e019805287e700e41f943f180720fc21f7c03907dd036e01a80da94b7115452d49db860a24d21f3c45513b501661e683e6807700ec02c4479889e11e223bc44f08ed11d6227847481cf00f407340e5807a03920f5c03f03d5186622a861883d300fc0f4452588a6149223fc3d108fd0fa61e683e88c37115430d461d88aa1872291c4530a450fee1e783fa87ef0f3c1fb461f88aa187a1fcc3cf07f129661358a5893a7114c4e94957807a255a468c4a511a12a361c683c4951714642a14a8987ea15ca543c0d509191b8e37180728d7f1afc0014a85839e07e2541c1cf0bf215a23a2c7d10e89265604b89948523)) (q (ReplayFast.packedGroup 6 0x19404e440d8a96188435386ab0bf209c41698a630c5e0ab42bb8457081a103c2af809d033e20ca515c369138d234e19482fb050a0eac1d9836106d205944448a2510fe1aa434286ab0b7a145c45885ed136122c643c88d2915b16f430c47ed85f60a1434686890b9228ec1b4887d0fda2164400874f0eaa257438589c70d3221fc28185430a8a131c22b88750b2218ca31cc2fb050a121c456832914561d4c3aa872b0e1628c45128685116221fc25f863891631d6c4584a3185f60a141b488391106228443a805109721644502887f097e15244c0845711020f642054a2b87660eac0b2836106d221fc4448a25121122b617d82850d1a1a242e48a3b06d21fb442c832d100220e43aa88830e16228443a8591140a18cc43f8457097e15223f6c8790d1219c4337868d115a17cc3f64a0585f60a140b2875b076127de25b8a21091a27363c186f28fc71f8c318494b8f3e1f02439c54b0b2a15723adc7570f3e1d4c39586f705f621ca213c5950a961d6c26183f513ee15cc01f82d703ce07944ce861b08fa109c2de893187c6156a48bc5730aee09bc30d48f787ea152c4fb857304de186c0f485bd0322157246cc65d1019234628186951296122a45cc2650c31217e27584ef082d20e61b483ab0ffb1f3c39a47f98a9616544d647f38a061fbe22b85448fc71f043cf85388f9717f43a547658a961ba438586330c6217242fc855b0ae60f541f584028eb7130c2cf86668e6b180434b4027804e1cbe47387258cba221a1f8c6c50eb60fc2390c72b0f75113e2618a16804f009c187c89d0cba21b2112c59f0ae904a61ab85e90d19028603986e30e421c0c112810b0629017e025816301f100b6028859103f9009e227844505e6009c016837714761a2434283290b9219743fa88af119a22943af886106b206a441b80b505821cbc39a87250fc6017c13f88e50bc226d202fc37506e61b14121824100be0c3c10d86c31326028202ec21b031d00b617981070eca28ec344868506520d5c1ac85c90cba22bc46688e910c220dc0d4802d0e7627d447187cb00ba09fc09488e480bb02d416087350e4a090c120805d00be086c4c982c88fc709f402e82428c7318e4330476585e619743af8861035200b439d86f50eca1f4c14f89f513a20b1c34c869711ba238c06481c50a0617e44ea88bf00a21f8c3448359106e02d437e88df097e150a3f1c9d5117e19143238a53094a127c2ba88df07d6129c2cd89f911c900b63af88610666233c48a8729058200b405a88368ebf233c1ab82c5915a0b12240c85f10ce179c005875e820f1974452402785e622d4083837714761a24194886f06b221ec0138858820f22d4179886f10f621642408a250d120ca41ac8027905a041c3fb80268903216443d82f3090221fc3f188850d920ca41ac882d020e1524236802790ea12e401347e390b20bcc13f87e3053e27d443e8883097e26042a485430cc21fcc22b85030afa23423f1c85904fe1cfc39e870b0faa1a6428185430a8a041c263845706b220e443a448190b221ec43b88710fce0bcc25b8481110a1b241948359105a041c3f180b702b613cc2d687fd0ff203e2364c8790d1a1a242eb85e711b1120643d84b710b221dc43887e705e609fc3648481053e27d44e882c710fa220c06480cd01a207140e389d510ea014401c859108b620b41ac868d0b9218cc3dd870b0e5622e44fc81630fdd120643d82f30e7e1d0439e86e90df61e7c3ea86990d2e143428385090bfa21f447b8481116322c43ff48f790f221dc43887e702b6058c41686df06b21d2c344842d0cde236633888d3802a004c005878c91a318cc4a88698907320e434648bb802a004c00587929173116c25b879d0df21f5c29c8a150d2e13ac27780bb0bfa245a45bc71f0ed922d6437887906ae283434488ad0bbe17cc33887ed802a004c3c646c983961814163894d0d2d1116459880c8253166c3068663076a1aa2016c3590d1a1a2433786710626040c0938129005a111400980c4889f1b244dc844f0cba2272227c2c3074a0c2c3f68363089e197443088b51001113e1b182c3074a0c2c3f688b3089e197441b8a2b116b1d3c4d0893713ea25a4471444f889e22ce32e881a8d931b2444348a18b3e226e2618660900b191435346c991421b241ad88050f7b226c45687bc900b113c40647718b22116c02483db0815113e1ad844e88a311644b8444f8fda1a2434686450c8e19b43378671147617242f985e90bde113c45687711009113e1b18453089e114446b8545050a234c0b283b10e9e24dc4e8829f019223423b8c3630026005400b8769050a163445983cf13a20a7c4fa82c701921e243b881c5097e12942bd852500f2186a459c73f126e1cf4385874f0faa18cc1d8869908ae059428185450f5522c626188748d930b0c36448ad8d121a3433786710be6002a31cc57d0b9215242a184570c7218cc483851911dd2286436880d06c620143f683a50586216443d830b10021d3c3a98757126e1bdc395879f053e27d443e8883098612fc43a887f02ca120444288998b36198a439c16509011d7e00980150ebd21764ea88749087192c24e4481896e01442c8845b142a102c2408538907316442e486329067016c121481784f60cb41d583130e521d42402c3a505860ffa401c93713e9200613d8a048073) (ReplayFast.packedGroup 6 0x2b8e330859b0b5a0fe2554c6b515512b8617f866495bf0db41644941897e146424e84a30c8e11f45098909060205140724131823a047c09880630db21b7a1f7c5690ace07344a083ee95bb073c4fa856d0dd61cfa059c045016603e256dc0d3019e24ba4f9c1ad13e6200c38a4ad98b12073c177856b0f5e258c4fa4acf85e62b3a56bc6ab0c8e127230ac6150d512b5637b879a95a70cfc4364ad18b120fb420484570c761fce2fc85668d2b1e0c4ae848b0fe61a52567c0510b12073c4df808f059607ec0d5827d13252b362bb857304de07a2565c4bf0cc12b2617d80b702b22852545c4bf15150f2e1e582ca958f1c9c3a0495392a218c21aac82d06aa21620a6c28512a50416082814d023925ce319862b08c211644b94ac590ea167c4414ac386ee2b064fa8abf929a1cd21bac25b04ae07d2068c0d106e92af630586750d4d2ac628c8ab0957709dc1b783aa95730cc419b886e8c13182434b4ab7850605841d9415382a6034407b4ab5871a0b7a47bc8f707b92ace2a585970ab92ac625e8542955f013407c4aad8f06123a1e9c54f07a506260fe818903f52aae0cf81fc86eb0dd41644aa982ca0eb2553c369050a0cac1d54133919e04ca552c5e10d092a8e13e81fc82af012c0ab80f8802f17a42f9801691af17842f6801791ae00540058013002d2a8644285e11101297e2f48a5e953f219c2f08864953b19bc33888b09537177c45847678c661d9c23086de95330cbc54bc15f07592a561b48800952713ac2994033806a00cc07b4a91888e11343184a7b886210bc2424a5f8bde23ea529c3d107a6194247bc045004a07f2424c59711ed1f2e2f7868a826b054409a80f289a713ac28384d286f714341bd47678c6618ac22c87ca804f009c524471390921d9a268c65d1079075e2fc8574831b0d8c1d6874f126e1d144ae89d1058e0c441898a1d0d321a5c06680d104b60634268810b03ae1c4c3814a49907a28c632e884a8ecf002c00a80130ecd28761b4873491770d5c45d4027804e1cba3adc28505f605943ad83b28fc7056c279845b0fc51b6e08e84f50db6047a4aac4c7142d234e29b86230d352346318852d0d3522d62fe85cb0c550dee1bd8698902f0f8452f43678f3e1c7211bc3e10b2e156a035c06b046d049602180f880cb19bc2ed868a804f009c032889d1036223c43d8125114a20cc3af82ff10c20ccc1b384418b7223921b3c87b136a1d7c430827f035215f417c85950b52238c45f802d0e2e1c6448a87bb058222d405a82c586b220da092c89d10360b144728125136904ce0058132824b0e9444e887b10360be446785a30bc21a3434286450cde19c451d855d0ab60da4018836710c20d740e188170022005408180c5088204921b3c031119e091c0dd86430f6210dc00942c590f626d417c8285058a21840d4832b06ce19844c08a170afa238c45f8839005a28ec47486cb0e321a143aa87bb0b920eac31583610bf21aa21b3c2f9050a0b1443081a90656233445787f5094e234401688bf089e131c46e88df02ca0ecc4e5874f0ea21d5c05680af016a02e43a2895d0e461e7c41b8a2b147623a434285c90486090402d821b0432049435f810306260d841b386ab0dbe140c230853691a3129c0d4832b05f21c5438b86cb0f0624543aa82c107660eac075816506c20da446f8a3b11d212fc35588dd0a061232162c32b119e0b141ad8837016a05644e589a1033e17bc3428873147620e447147f98ff22382032c65d00c91af6121824100c2087c35e86d691770f1c1e0838b051d22d634686890b92255451d483385fe198a3fbc8a311751dae005876a8fe70fac2fc85728fdb1d3c4ae869a8c7306a44e541d986de0dc43624065804e2364032886d10d622140ec886f05fe16e64f789b4886b21f425f887e83b322140ec83858b4626d20ecc2fb110a26d436483290bc21a14322866f0ce228ec2ad88b106d210dc31d86430bf209cc4c140f1816e13cc4de86f5123a2872032c02711b20194435886f10da22d417f88590cca198c13f84a70afa0e141948359105a03c443e8435098e21d402881d9110616544da41d987da07642dc862b0c62172422b86850a8a234451d45b98bf218044448a25133110d6266840d8b5226d2078c0b7094e21dc4388487097e130c43f80f110e90e1634686890ce21c420ecc3ed0f6e1eec3c1872b09161fcc20440f182b613cc028845b0a721e8c3ce87090d9e1c2c08e811f01e218cc318809f020a042421a80db0b720e12032c86d11b20bec142886b0c721fb419487e910fa234c3a787530eaa257438c870b00ca21fc20684c710ea0fdc028859103fa07ec0c481d91112289434285c90c5617e435385170e2326d4207c5ed0bb622c20ecc1c510ee21c41b4883911061a5c34c85f904b617f4281850f0af207642a285950e22115c440874b0b9e18ca206c6610a92150c2be84570a0618cc2e4868514760da434c406591a61d5c3cf87550e161d44391874f12ba1e0c31c887d0eb621d43fb8a2b1112289434289b50b52198c2e48165095a21dc43887e706520a141d285ef0bda176c1ae88b1099e019444185870c5618cc4ec85f90c0617ec22c86a7082e140c37382cf81a61232032c85910f21fa4310854b081a140c28f84dd0a6e194422b82b905a20adc16785770f1a185c20782ad00fe))) (q (q (ReplayFast.packedGroup 6 0x2eb42c8805103da116c25d8bab0d62188417388870b6a220c4b48881169219243378a9d0ce62ebc03582dd03ce0a3c2f98681077e0f0404b82ae851f12ec5dc8b3e80d721e43f483890716299c39085c90ba221641ab828f00d52ebe43c87e904e609fc5d788590712299c1ab85f300d52d2617c82e705f62eac5d6886f110e16d44418969110221e43f4859100a2116c25d86b117621c8413f885906ae22ec5a48b3f905a1dfc43d472188b61ac459f8720976317242e88bb093db0d3415a89ed16fa0b7a59fc3d910f516d60f683fd0c4215942da887b0c02164422d84bb0d622ecc3388a9d081e2ee4416815b09e61f8c29c8baf0f2e0d8459f4bb986b213fc3464bb38c02164425d86b117661edc4ae873506c22ebc3f1882d176f0d643448687176b13e42074baf84e609fc5d783be9767164422d86291632172413f8bb18d0e2ebe1ab8858975b2eac5d68baf176220f417d886f081a20ca5d8c2f905ce196c42885a90cc52ebe42282f910e92eb61738b8910ea198c2d5892a97570b9c331883f175316ac4da4293877e0f041498168907f20fc43582f3107920fe17682f9107d273e2c28601139d1dfe0ad84f30efe02dc50f44998932199a5c0c45d02ce14e201fcb81007d2e9e33c83970d5116ee2fd821f0b752e961738b5913692bae35d816508b62baa5d1c65910f52c762fc8b1c90270ae407342b1892a1a9a10ac6a70292148a01fc813101d00f601e803f05c1084e10982150561281e15b8a06974316cc3314b9f8cba22125cec9b910f52df60528b7c97172e2c43d4b9b8cba237a5ccc88105ee229a5cbc5ef0469088632c83dd06221d741104b9589d21a225c9c8a5050221825c8c8a7050221925c7c655110d194e32b865311012e365ad89b497170bdc452490b871e183c35448139216204a5c1c65510f52e065c08b82971316cc5854b8788aa114c3534b8185ee2e025c1cb8311152e162bf8568903f207c47588df09622372475c4b7095a23aa40fc81b103e12a440e4b8390de0bb44094b81921621aa5bfc6b5138d0f362f083cd0d0e19142b04b7d827e039a3b9c0b9008e03e2110c77304421b1207fc5170cee1aaa01dc03b020100a607f8029020121065be884105ee202a5bec2f505f2204a5bdcb7910820ba441f4b7985ea0bac44542158426024c10a40bf817e02d440d4b5185ee0eb224cc1e30b422d442ba84990c9a0b825bbc8370cba20b25bac8df106b197443f476b906a1daa4e7c3ed095e14244e748398d6620e23c4c051097603e2136c26904da0672260c5ef12d50f462158013002a0f441e787890a32129424e84c101c92dce00a8b7296cf073c5b34b738026002c21582bf14a52dc622d852e93bb19b431989a513be0e3c4ee4b6f8a32127212ac25704aa15a25b6c5e906b9164e2c989ae82eb13fc2f3868a82d305d40b4807e93bb29b431989dc962f135426c8b170d4d24be28c86a68c67183435381490d51021e04480870a6d043e08784e6850f12fc4a086610b4216cc1fc41cb82c60a1c07b86330e161be20e3c1cb038e24ba5b5c14701c92da615085e50ab6157432181c1086e01625b3c0d509660f2a52ac519093a128c323847d01ca051435541e98c1a0c8c52a85790aa609b40f4497f8d3225fc2994b5f81aa2d7a35fc0b101761afa390c6330e42102a5b2c5ab0ccd2d8e278852e96c30c245ac45058a1614144b847f38a061fca5afc3ed091d2d761808934969305d40b48a6716912d6e1808b598b56198a5abc3011649063e0c7871496ab18142fe897096a70eb44ff80f6818f116c2c280c696a316842bc4b4f898616cc33346958a961a525a6c58507da10225a5c6010acd2c1e2d68b0696930a3c1df4b4780b217b421e8b458d1619142ae4b438a9e157c2ae85ed00b12d0622d853692ef25dc16449518d36254458c4b3f92ba1cd2311c6230d2d2cf63ea89c696770fec26183f89673152c20f85db166f21cc593cb270ab5018636686d700c12cce2f78b3292a70ec455c862e84f30dbc302827912a61a6a59ac36d058d2cce0de88728e8f0dbc13c83b0868f1b7c3a3834688a311842284b31927a159a597c5a30ab610dc321863b04ca187a596c5ad11351bf605a86fc94b7190c31d826514b52cae368874e965315dc0c88acc964f00c402c4b258b42198a3d2c7a50c612c8e49c82c896431a9c354850306c214dc58fc96707612c7628186a69637132c50b4b1988b61644318485b8ba218aa3dec7bd10b5256e0b2895a8f4b1e942b34b17871e18624e7c5670f5a1c9c24540c78d62273a061c0c3000e031a152c175054a0f1a58ac4c7146d2c4e13f802c93e709ec4f94b118e3600b2587c5a90ab52c3617d8165050a014422d859101f21be437b870b0ea61e6c31883b10d2614da585c2e70cc52c2624689cd01e52c1e2638660960b27342474b038cda1942580c15b01e52b661f68ad895ff178434383cd15fb19142ad4afb887a158a57cc9f512720ec257bc7270f592bd63a983a8944f07f451380f695e70bec142802c8fe71fcc35343cb87da0f2a578c93d0ad52bbe2a58576926724cc1d94aed94762a924d5c5a713552b4e1988ad295d70ebc3198ab98e161d5244bcab9112d2ba6136826f0d512b961338ae495030aec5404ae7857a04441904ac7853e2b1c5434ae5832a08d214ac2a70529) (ReplayFast.packedGroup 6 0x2cf4447432590c21f2c47042e98a6610c429b42bb8ce61a2a06dc6ed01b50a961b4832b0759082e10583b085330c145ac424f869a1a1a120c33b121908c60b38289076508b600d894284530fb42454213850a0eaa108c7d5049d083e43c865d119d06e617a81b8841b0cec2e9810c84172ae431841dd8b9e105a0edc1a9058106de19e8a968337073c166412385d627d2090c2e91669043613d81a90481037e06682ca80fb192c252407185761884397867306a601c403e84190846228c18286870d122d642fa822905320c9409083c680fb003c152807b820e21ba038c72f021a048c34783a50ce60d4c15d862100f61a2c27f807d01be01c42aa82310b8e076c18f40df90f2196c46a407d8a9e077203dc68f074a19cc1a982030c42037c20c842300f601f421088cf03360e8c5ad865911a9066e0db867305760044540831f0bea066c2d58ae30ca2113c23f42078ce627120dcc33b130506de0dc81b70be9080e27e868883b709c430e40df857619cc1a98621074a080c0388231063e0d842aa86510852050400885c90bb611fc06f80c50d660e944328b91110223e4448833b0c022eaa06fc3a50602076c17080df169e124c06286670afa21945c8888111e62314410833b15d5080e1a986730e61031632d8ba280e305041a98673057600240088015022613e4192868b00e2065411685f504260c2406241238e5e0d4c33982bb0c42002400882070282080c09188ff0a9e06e42d586510aba17b42ed801513ae2b8c4cd80c4824719cc10383530576003c0088b5f0d0e1a2427e84f9002a155411885bf0b7a1c0432889c90d4e0484091847f0922198433285b3041e08441c1420788aa114c35388da8407155c39783530ce60aec3108011147e2d7c34386890bea13e42aa85bf0b7a194410386a708fe124433082030cc9081e39785570c42196c33982bb0ca20d4c008887911122d7c10386870d1227ac2fa84f9033a16f423f820b0d4e124433042078ce60aec3288353001e2d7c5c389c90d1227ac33184fd064a06742d9820d040e0484091838388ea0272109c1b90b56084a152c30505270d2c1528383052507760dc8960821b18842a981dd0b4229ac2ba8613164a0c04086872e822b1974473410d8aa60aec00780090ce60d4c328810d16be184434489eb022a0052086c3530ce60aec08649d7883a044c26b8070821b275c0864bab85d22eaa5d7c4c7097e0aba314c45b0c51184e1828b24821b154c15d86470d16135c27f801504621c042e38613063e04341d14b798b3e2a220ddc1bb1079234647080bd10411f2654f88c8884b24dc166434f8e3e07ea0ddcb7910de0bbc4354141869e003c0048425045205040dd89b48cf7099430d40df8606037a127c7530f7623441d84141801e0024212834f00de05043e441bb837619ec12748fd8cae23f247dc885050a20f23d9c80d110a21d4016883c87170e2c43e467b8bba2eba136c8850cb623ea124c28512a50506114800f001210941a782bb00de01a400a838313921554380867b02821ecc1d1826d04e209242e34baf8be20052480c8850e6a220a2bfc57f120223e42c388fa9203160c2c689008aff214442a857f10a52eb65d6858d0b2223125d6c8fb0b1e23224e5c0b502b2272a5d5c36d13052d9e26284cb055d2d7e33687318d0e110c3444091809e292a038c1270256024403846f186ee0b1a33ec731058110961a781130cfa10943784b5589fa28943444b498c8210ec31e4b478cf2242a5a1c307018913c6278848484a301b41284a798cba223a3dfc67514f11c0633d87be8b7f16fc3804b3f89f21a22377c6e30dde036a59ec42711c12cee0d781a30d852cde17e82de92eb25d41644b2f8e2a24dc1634af58e322bd258bc36106c61aac33c830e8f9b163c3e648fd8cb623f20ebc1c503ad1f1608987c4961b1acc59e41cb8096072a0c6c2f103192c2e2f18b2e954f19dc5864a9189762c2a24cc2f5154d0ace2d08498855b0ab403b82b28c471ac431147678d621d9a0e5c461039525ce5488972831b1acc0c644098b121022469c6b111a51f8e25c87e287d32d1c1f44b0d88522c5a228c44d16a9111e223845092ef0bb44bb4505889614120e3c037038d2546358895096171aec5864adb806a2b6a53ac44b14e92be61778af88eff12e43bf4ae380122d0a502c6bb14091d6e35d875a954f1acc55347c985761f2224cc30109312b4e2558b5e84f31acc13c47478d661d1a020c04115c52ade17d8ab6953f0bcc5b3403f81d200fa519c54b1465225e5698896846f152c11b48178bc6205a515c6b5145528763598a1c8903005c24045938bc2164a00bc5df002d235e2ed88d694bf297c54f429b8cea0a6a3cac5510f292c060208b3a87f701041fd43f980820fe2577c19503d529462c3828503e910264df88b7081119ae2d5866a896303542588b008807116c2c2840293db2944163496f93fe03ca390c875139e21f22dac7530761053617d814c8b33052426e8524872713a429741e78b322bba035c06b03ce0e4c51843f78bb61a1a1c9c1e7134216ac585438b8cb623b21c0c3810ce627b201ec03d12dd0e262a58573122e107c2de8b36855f01041fb41e783ce26d20efc2b503be0e4c16e428f96ae220a0f3c06b107a2d6c5d5406b85ce198c03582f9170501ae17c82fb10de)) (q (ReplayFast.packedGroup 6 0x24dc3a783b10a5614b455f88830b2a03743b28874905f0d4c33982ef06da26744ea88830a96165406e8651167211ec458840f105d2756177836d13e921764e886f101920714251849f07f2192c4f8406d828201b41e747658b221d92108c28505de0db435a89f50c02161c39e821082ab0a2c177836d0d6a04444fd830f0d321f6c4b189f502aa19743b8c8830fc222121f8c35b10b10556177836d0d6a1a643ed89630de207144e880c913ea280401b87d90e4e1c34491828509320ec40aa816710e221dc13c887d095211245e3877107e109e6441827913aa12d443a4279850a21c443b888304f221724fdc28b0d6a04441a986730cba05d4442862312a3220c3e5c98113691cb6157890e82eb05d4344868709f2175c458462386da180434d87d70dd6061a13cc2ef06da1ad42c88b1f08b625440aa816704f217f4373885f0c4629f20e0c72d13e901b633983530f9613e427f806d038227ec005472d8c021cf43ea869a851729b4145888e8c471e5c4ae8698851729b45d8408d839e1bc2039c08d00e6188c396828a94bb14245e14849926e21224cec64f14ba0b22424c91f0f6905763da899d13a6193c0ae4597811214e206ec3f50b2e152c4248b2915fd030606080dc963f0a1458f8b409797168c3764bad95ee15aa5bdc15f15320ec41d6830f04f60a14194867310c226344724a499056263447d4037806a00dc166411196ea29b408881bb96f606ea088ca4914da2f2c088807a961b2e744a4c65d171d243e2ca8bcc822304445b384cb098a0db42538bd310f622bc46688dd117e2b644718899071223945d688e1050a2c340d887190e7a25240fe890f009e01245e34bd58cba21625e9c36d16e6197443a8ad914d6220a088cbb1111d037615e80dd02212f3e27f8a9c96d7044c5b54bcb94da13142658b670cbe01ec5248bcb111e237445f836d15b22f3c4714bd1907619cc2f988aa97972f2c5e7c9b5179b152c56685770012064421f4bcb97960db45d84bcb96e62ec45778ad912412f262f7883a97631974435408b81162ec25e3c2c70592035c0e3411188fa04425e2cb6513692f0e254895e97830d4442c4a6d94da2efe1818664977b0a1441c4bbb89c611fa4c5c2f5067606a44c58b3c8b3321b4515887c82bb1664190414f9576053c1d6815d07652ece19d81da9763023429b4195856a0652549c50715252d2e2c28b4a975724d44724b918e4222125c3c65d0f612dce32e887c96e30cbc195882c95df220c32e88e294db2dd45368aef1112220c18184c509961c842dc8884966b19544654aef95de29c241dc67310752bbe53684c50cba2374265830311c622fc4e788e513de2682133c2b5063e0b741338aee832b065459a410d8676043257fc5e10b4a15720cac2e5032a0c7a248c15f15320eb4248886c90572bfc415885916df0d04416482b967a0cf44154b6b89f2049a59ec33b04f60eaa59ac2e5063e099c0f54aff87560eb413d815f1055057614181d8829f053c0ae86c48893142424543f188920fc2575c43d146526ee4dd886d065a216254bc1550a6528ce2c985e100b200c45194a7d8d622dc2538c65d11d129b65b384cb060629ae44c89b5071316541c44a678caa215a3e7c65d11b918e654c87cf1455154e13d863883cb154c0f24111822202aa531c357131d218e005801510c5297e33a8677002911562158454947f11c45364a2d8cea29c24f5c1c10ac1277e35384950ae526b633b851d0d4d225e0de89ac90c7004c3d047698016004c00a876890770d4434343d180160f420ebc2850b221b2c38581f503ae270a414c829112e20ea3d5c8630bbe1eaa4eec5f91385275e33686a8939318ec04d863c83cb07942bb49c5938a12a425a88c0938b237425788be93870a1458c499b8b4216cc1fc482f89fe0aea2bdc6110aa215ea248c491067a0cac417433791ce0cdc44e433f914a0cfc4734995914a0cac44e49798bb6158226dc67509b524be1cb82b505c9249e1a98320923711f432844bd897a151a486c4fb12191eae009800b002a1eaa48bc00b038524362f689a291f3183449748f3856a270a2cec60d0b3a18ea46dc67911b51d3600a874c91b70ad432848d5897e2dba467c5f50d561aa4290860f00fd23161c686ab092e0b7c17182b715d207aa45dc8df09fa20da455c6890bbe13e409948a38d7628b2434c4e910d1225e27c85df0e2521e628e892690d317244d1486585021f1a418c2d30aed1f1e0b286bb07651f164738861106e19b41ad898e8b1f0b5425145818b1e21142c088528b1f163c2c188c686470c8c30682d30af114d6274853485272dac24e420f841e0a4a0a0c20f02810f3610783cc87a3083c1e8476b841e2dca0b4c20f02d11c0610789dc8ddb083c57f4295841e0a52333c20f1175002e107800a8027083c009428d841e0a3200ac20f002918761078a668c27083c4ca45f5841e298a2e7c20f1391171e1078978852f083c14b4291841e0a422aac20f13bd153e107891a80ff083c03f4177841e05da26fc66d0cf20c3c44b832b1155124e34487310d0e080c27b876b0bbe20aa248c831066a0c3a22ac20f14fa1f1c0058a5288a711ec33884e68863152c0328916884712dc25c88c28843137c328441988f61f1220bc5a315950f1e339830e8747297c43485e512090e0e47188dd117e) (q (ReplayFast.packedGroup 6 0x40c2fc8503033e2de443988bf087e2ce42f684bb1146002c274845280ab20dc0c1862111be1ad440d816517160c34339812b06c20db444782b50642040c03282391502089c0c2884b06020b7c5be80e101c62d3c3d88987022e0a3402a8067013a107423a4185867a02d40a682850ea2272c38381b1023a13a419240658ce60ad41908103063e0cf405a8165171621845c988650aa6272c3a8884b03661c1c18088e1023a077c50384e900ca08d2095c837067a02d435a8165171606dc3a7875112ba2454160812b030a212c4da87351666238a0c2c6b5119a1fd40c288e300df0554037412b8d6a2e2c41b81b70e9e257419e80b502ca21845c98553109604ac44789ed038a2342095c6b5106e06dc3a7895d0b15018632e806102560d841b68369111e0504187412b80c2046432e88df0d6a00dc40d8165171606e41878995054a1d3c4ae89c7143a1a5c46e88e30bf201b4425818d0566223a036c8df02ca2e2c35a82a50e9e257450e88e3138e23743a98719126e0614579812b00da22fa0c2c19f03621fe2095c8df02ca2e2c35a82a50e9e257450e87530e3218841c1406982261d6409580690309083624f864b112d06e6030865d17a105562c3815480c3197446f86b5006e206c0b28b8b0cfe21845c9833b10ca1d5c3cf81b906c20db41b4837106de223c18782b50ce60e54190831f0226018442580710602077c16f823516fa16fc5a782bb117e13a425d88a280c3085c5c5833b11be21943a887230232059446687f50352154c086820d047e02e42e480610576020427f8987045e04ca06ec8d3111e03740f6818c91a7237c35a8b8b067621943a7895d138e237447187530e32188416182b3109606a41c1caf3070506e601b865d10362e2c430833b11be21943a987190e9e257449b8b930d6a05940dc888f053e27b446e81c501ba23464da89830e6a17e44ac88e281bb223c40d884b0352262c5798af90cb622fc47180dd11a106e601b865d10362e2c430833b11be21943a7895d058606e4425858b8d6a1cd45ab88e283732e2c430833b11be21943a987190e9e25745c986210d6a06a457981b90c020e0e46f865b16fe0e0a125caa515d6164a115c5df0456092a0eec6e708aa1d9c45a81dc88ab162c2c68942828319cc1f18141056a29fc493811308a9116627784590a71217635a811090931ad41d881110a1a234a417c50d08a120ae27f84f910c51ff62fc82b28fdb15342ae45f392e2114437243e389fe17cc345424582261d640958069048a061409d831c80e701cc34b43d38b52158c2ae83e307a500de01b888914e200de01b887f006e2e6a1f4c5ab0bde06f41f444a98a9a25e2145c54d0bb606fa01bc28b006e12a43f680368953132c45f84c511ba2d9c1848bab139e29ac471428b870a00dc184828b095212d432e87d190fa2d3c43a428b851600dc3e887ed86122f123e8c36d06121314265865d10fa21d45bf87d90e4e11241f68b2511050fa61f485628f9715342ed855c84af143454b4073876214e412b80728f6b0a044518967075d1d964b38bc28d932164364882c889b1134225869a8eb30d4c5b546c982be0d041d6467b85de0db45604037806e2dd231cc937123d188e28484af14f9124641684910ce620b40af882b07620d4452444998d6a18e21f7c88301ba21d21c2c65d10dd00de01b886f006e041a090c6b50ffa2a62088c4510d2d00de01b883d006e28c2036cadf0fa2048201bc11100da0a2c01b8b0c849b195c43d4037806e140c284824d11ba21ec35a82ef06da2dec3aa870b0e9e24dc56f89f50242196c06488e3038a23843da87e10b2a152c45f88e513ba15d2126c0370a12140c177815f09e61974108824d06da1ad4441887d0ee223ec1d8874f0eae21243cf887504f312d4451424d85de0db435a8ac1110900de177836d0d6a00dc3ac8b7a806f1ad432e824d070a221432e82ef06da057c35a828507621d3c3ab89370f3e00dc52e82c9058e03240e2827910f90e163118884849b197427982ef06da057c35a87e10cc2220c2d6880310ea1e5c25a853283af0a1425a8b191296228a0aac601050a142428686b50762082c3a7845b08c224f41f7406f850a18043f683b080db2ddc0368b9d129201b6145836d0d6a0444037806d061e05543ed869914561a5c28188dd10f6075c4728211870a19820ebc2ef1586238c2fc82ef06da12643a789b5126e212442e415585de0db4491896313ea238c3f088e5093221ea036c06f051629b41a9867302aa142446e806d11ca030634487310d0e13e42eb813280db030443d82ef06da1ad4108806d11c50556037835302aa23940e0cbcb13690556145806f05de0db435a811103821f2c471406d936a152c2ca80dd179a22fc036886103522cf40eb875480df0a2c35a811114da055432e882f061e01bc177836d049a24dc3a78a950a5b0fc442c8885131a14ae5e786c8849b27d43b8406f8a1221f44da830f05de1ad456182850c42140c1b6824d00de1cfc49b874f076214ac296861b910621d42ca876480df0c3c177836d10ba01bc2fc89471001093606e888280df0fc418789d10192127c23d8647094621741fc856f16721dac33d861b081e2164037826b049920be32e81550516044453689b50a1221f41a9867302ea23ec442850305de0db435a882f0e7e) (ReplayFast.packedGroup 6 0x21ac1878301056a0d4c1a8893505be20b442c8885019202dc140806b144227fc3e34089865220f40b286b5022e20b4044888500d604940c6c9670759022627980b702ca12dc3108ba5075a1d443a987570e0e247437b879f023e02242424117865220f40b286b502320d4c1f8830f022e2214035828110ca063441c874f10d6220c4ae86970ffa166208bc30f02ca12dc35a887710e21f9c5d283ad16ba1d3c3ab886b126e1d144ae879f01a2274437880cd0d2e166454983130622096c596810b043e21d4381870510be2e04371407180aa036c41e887f0d6a038c01b81c1110a06dc1b0836d06d221ac1878301056a19cc18f82df03be281c190813f014a274c5be84870fa2116c038882d022e27a43bf842905762e5c440407180e226c20dbc05510fe038c06d883d0382221403584b70d6a06dc41680b709e604943d1879912462474364848507aa26d42d585ef14e5049627980b700d6059425b86b51526297412b853908b2228c43e846110ea130c2d981110de604943be41b780aa21fc07180db107a0704442806b02ca1ad443887e7039613bc27581b70f2e1e8c4ae892307620a2403241b780aa21fc07180db107a07040e584e9036e21d40de89b482bb2d3c261830110d618e40ae41bd907a16cc43f888500d6059425b86b500da04ac42c828107621d3c3c1895d0d36180444181b3086106de02a887f01c6036c41e81c1039613a44428165096e1ad45a089b5025721fc284887d0a060464442806b107a0594038830f00da21644dd8281031a20e4147886a80db06f403640718b5619fc038812b036d072e08c888500d6059425b86b510ee1f9c33f81cb0f2e1e8c4ae8923076209cc140828910b207cc1fe8185061a06e4105c50d12fd07ce4da83e90bde06f412841cb80d6059425b86b510e21f9c54982570a6614e422c88a30a06142423088750fa221f42d984c3060221ac088874f0762053c14087db10b219644b182c91102032410641118d6a21c43f3895d022106e60b286b515520ec43a38281068d06de339840f0d1613fc458854d05161e3415e891a8113007c044414f8d6a0ec41448848825713e420c40db81c6015443f8165096e1ad443b87e703da0bec0958329029e23ec44283b30eb61d3c3a887530eae21d44ae87070dee1e7c0c28353105a02dc279815714ba28840aa811d04ae0db40ec809f01b5061643a88850d6a0c3c2cc83690e6a130c34b89010d322b142fc83f51512140c421414f86520bec0b284b70d6a21dc3f38185105a02dc2798195159202cc43a8b2d10fa29743d187990cb2248c384891d029e047c242875d08660f720cac0b705f61bd437b8707123a1d4c08f848507660eb455d8ab7003e10cc13d8130830b0bec35a835307e20c3c13d836910021d3c3a9895d0e321a5c2cc85f9165a21d402881fd0f9a07cc2be8589110207144a788828257038c17d81ed00aa21fc0b28037030a20b427981c1025605541b0836d06d221ac1878673136a0ad4190887f02ca07b417d84f3025623ec05b84b70d6a16a40db887d16fa142452e81950d2a1e5a0dbc5a9110a07b443f84b70986109c44181950b0e032451380f300861bd437b891d0f3610520aac2fb00aa21fc0b284b702aa26d20c2c0e305f607b402a887f096e1ad443b88710fce048447d8885030a13a427784eb036e0d841b6836906e20dbc435830f0ce6050415d82b50b9216fc493831f0226085c572840f05ca2204064858d03961d9c2f987b8836f13a444281ed11f60bec0b284b70d6a21dc3f3895b140a1d3c3a988750f06257438c806f11062b140d98431110216340fa81c50af217e410585290d3506ce1f583f5089221f2037c6b500dd061602a812101c60bec0f6887f02ca12dc01b812b136a05541b0836d06d221ac18782b50ce62b9c493831f022605d20aac3fd110a07b443f86b510ee1f9c4bf850902aa21f4441842707dd05d63f485a9081e1a2c1e984ff032622c43c685c5126104ae44288fb10ea1ecc1b38278824314ac0ba40e380aa00dc406405580aa041a06ec2590ad103062f6868a811312dc242853901f2022453d840108c6014c36a877a80db16ac2f78b4480cf16ac3e540658d2e20bc34c405580aa26e2022c04501f1015601b865d1036237c5c581650d6a01544728065061e0da4152874f0eae25743cf89c70d2e23742fc89a10b46178422786610c7618f42538457013614e423b84e9086e2bf4552406591be1ad40b2867300c220dc05a833d00ca0d444308553109616bc5ae888f06da06dc3a789b512ba2dfc34b85e1154a23742fc863b0872226c31e82a708ed01960308837067a02d433986b502ca2f2c4c688e110c206cc2a982c110961ccc5ae8753111e0db455440618ce60d4c06040558cba237c35a8037103605945c5805500c20c3c1b482a50e9e257450e869711c617e4032835d00da26d4599884a80cb237c35a8369103605945c582a50e9e25744e388dd143a1d4c38c832902320d6c4308b9301b9018619486b502ca2e2c1a88353025621845c9883706c20db443289cb016a223c3a981b303520ad437b88e110960c0416f8b650192129c07940558cba237c35a8037103605945c58061106e02d419e8055061e0da454c8121093226d43a787510eae238c46e85950e8a257448a879f0a960c4c34b86990582))))) (q (q (q (ReplayFast.packedGroup 6 0x19656489ff029900fe03282fb05ee0e9401f883d16b619645cc406f89f61a12036c28110b501a62d385e10a9e156a032c8d905ce283c00040338b62262200ec4ab0451006e2f0854f1355000e25583ed091e2bdc2b640018d1e0e9402a887f074a1a3c01b8055041a203425b816510e21f9c32a888700e2067c35a80a5006620f404481c1110a00040a782810e9e1d4c3aa875712ba1bdc385879f1526116400d84e9003a000c07c806508c20134043862f10ea1424300887d11060614347867302b9019635a8064803b17242e8868b110219144b04003874a1a3c01b8055101a02ec0588165096e083432a8071110e0294019808903822214000814f0e9e1d5c3cf801b09d21d54385828100de20b443b88710fce1ad400e84610c5e14dc2fe812b10be22040d38002803b0e94347803700aa20340b284b7041a19540388887014a00cc04481c1110a00040a7874f0eae1e7c35a84591526257443887e700c9006e35a84591526014c05940018d1e0e9402a80370caa221c4068033107a01c405280890382221410684b702ca21dc43887e70d6a21640008069061e007427484eb09de01b4440801b0e9e1d4c4ae86f7030a2abc032401b907a059443b88710fce1ad41d88747051201943ed87d90fae1b3c4b1879f0e1603cc07c801b00e6143406880d3168221ac18087d080e725c4228894308aa172c314401d896e059400e406980021a3c1d2805510b201c401b880d041a195444380a5006620f404481c1110a01bc43b87e7061a01a4274806d136901a625b81650d6a036c09280530371000634783a500aa21640388037101a083432a8887014a00cc04481c1110a01bc43b88710fce02b4034830f090602c425b81650d6a014c039874f0eae1d144ae879f000101ce25b86b502ca25fc283850d00a602c43a386df0dfe1afc085818b062a1d24394879f0fa601ca034c68f074a01540388037101a083432a8887014a00cc04481c1110a01bc416867307c601a427482bb0bbe091445840698caa1a3c1d28055110e01c401b880d041a0294019808903822214037882d0ce60f8c25b8165033e1ad402980690e9e1d5c3cf8a9308b202ce12b811080d30c34416820d101a059443b87e7110e1ad41d283b1037209cc096822b116213e4034406f896e059443b88710fce02dc279801d81b60072019c3a50d1e00dc02a80710caa221c052820d101a12dc0b288710fce1ad4019882d00de0fc41948353035606b40d0814f061e22043a787530eae1d144ae86f70f3e16641bd8a9301661e242278874816702c4360831280df1a3c1d280550caa221c01b880d041a01c40528033105a07b425b816510ee21c43f386b50242221447d8a0500de256c43a8883158a1d3c3a9875502aa1e0c4ae86f70e1613a427584ef0366061402282bb0862172444081a50b1a22d44ec885f10ba000c05880cb039500ce0f684b70d6a0e9408c80b709e612440db8032814b0834406836106d20db4436886b056a02cc41e830105be24d40648885014a0ca41a98351105a216405b886513fe2882052c36d10d620f41808935110a0da443682b506c20b740f188830c020b7c50381df0ce60dc41b7880d02ca21dc43887e90fce1ad4190831f027e2df403f848701021f440ec86e708b6161438780a504720a0411a86310b6e1f0442f879f04f1029641e8301126a221422d8a07056a0b7c3398321014a1e3400c8859036a05043bf882c81670da4436837106de0db425b816510ee21c43f386b501660ca41a98351105a216405b84f3032a06ac13d81a1022e017c079809f15b600d2059c36d10d60da443682b50ce60d8425b81650d6a1a3c190831f0206274c059827b035a22045e5888501c220b45738113081e05d415d84e903ad03860b280b709e6045a059c36106d221b4339836d10d60ad4190810303da0dc41b784b702ca21dc43887e70d6a21640a08a81131a20b444288fb016e13cc54880b30f2e1e8c3cc879d09a61b3c384871f123a1c2c022805f01f2046c24281d903e20774219875d11ed02ce05b8a9110ea13cc1b6886b06e20dbc25b816510ee21c43f386b51526297422c853910fa118422384c303b21b7c070875d0db21e3405980190f021f0c24283dd0b1a22d2092c4b702ca1ad4092414f82ca1ad4554823d0761007635a84b702ca014c01987470d9a1b4c1d8897f0a0e053c3cb87a30f322574367891d0d2e03e400e8484829f059435a84b700a600cc3a3827908b2053c3ed86cf045a03e20ebc6b510ea09e422d81d70f3a180430d420d841a2032038c68f074a01540388b8e806b00d4377404581760112106c2fb174a20f2105c5a31101038623e80e1093d01ce35a825700e5030627f80c083e7123c4e680f4839725bc1d841bd88b61dfa092c12500671d5c3cf8165096e1ad406d8032836f059402f82830dee16d2092c7530eae1bdc3cf859701f1014e1448461145e0ec200ec3c9003a0a1422883d700a5028611186e480031a5c4bf850d0a0e112c30284590bfa019400080a081b71ad41054033896e14e4549874f0ea21d4c4ae891d0dee12dc019844d01f2121453d83c901b5045e1a083b3127e0472071c6890ce61ef2059c6cf0e1202cc031811a81b7100403284630ef21ddc3a586090d9901c6071805510fe036c41e8071065202241b0836d06d2) (ReplayFast.packedGroup 6 0x8c618086630cca16cc26640d180aa2e3c1b0820910d6006c51286ab0a06089c41680b702b203fc128883d136a2554486840f0a9e21d40598a150b2a1bcc0688882845f2d7c34385bd11610556355815505c9089e00d8a2501fe13f43888684841301545c7836106c621b4104887f01aa006c51286ab0a0627dc05b882d06a6081c27c822e8413035400d8a25095a1aac2818a870f161b3c01982091059082e354868909b21cc434385bd033106de2e1826b0c31066621581b682ab2ba40f5806d8022066432884dd08fd015632a83610036015425b8887144a08c202ac87d06c2006c5c78a251212089c43f820b0d7605941b1886b10ee0d944eb86ab0bf2140c036882d016e13cc4af87a312461b3c384815500a901b635d862102ca006c5128251107a23ec3ad87c710ea1d543ab844f11421c2c3cf88810afe01b429983f1172909465ad89b084170d8400d8a25121221fc1b1886b0fd20c341d28885119e1aac354851d0c1622c423585e700ea1fa459681cb16be268c43a883d09fe20b41ae80f10416076202ac055006508ae484873109b214020dbc013036d01760d081c900b9089e32a8361044e08ac25b823190fa242443f422b84561954113887d10da0d8432a8887121221fc35d86ab0a0614741178353178220b4432896712bd08be5af868714de22c2115c3610caa08ac117823111090916279811c84631954113836110fa21b459686ab0d522d74443887f10ea1474306860b107a014444188b10b122d7c2f389a906a62f04416827b137a03c437c88810d96168c5558562845f22141b086550456089c1d2887d061e2cb435586a90a3a1484307860b01d2221c3f4887f10ea22c403f8b5f0bce11ac1a981cb105a20f418580f113de2202115c227121221f2113c66d0cf2227a0ecc46b054607620ffc5c30b8202a619380a911b506fe5d281be83a716442c6887512aa22020e5c2950b5e190a0cac4bf14a903463c1801c81672c9c2ae4087858e0b240ea81d31325015601a811c8037015400d84c70002285c11f81ca80d316cc44d40558d1e0e9402a81ca807f014411840318b42198200dc087074a006c000824517522b2a00dc087044e02cc01f868f074a0abc000824511ba2e2c43d89b50b5608ac044829f10c224dc3a780d1045e01a42f0801b126a00c42a781ff00b2079c052410b82b202d44bb408784a226d408580b3007e0e940ca830f010e105c12b4087832a0bec1d2808704af000412240878d1e0e94043800110f6095c4724231865a08c2065c0cb0221042e059803f136a06541878251074a000412281950d1e042c17d868f00020abc1d2887b045e0e2412bc995177a238a128c0011095093e2ed8132848b1a3c02a887a848321ec11fc65b11c108d6296882c846309ec57a87cc845f0004472422d816a2902113c36d136a089c000822b96b6223a113c03f01660da418789b5032b000434783a5109621ec02a810b01b62f24472883710c21acc0ac80b50329088e4478b5d11c9083619d887a84130d4c10141e5894a255c27341e38de603d20efc1dd10a6164446341dd8b0a161c42241d98bd6190a0ebc5af0cc102ce4dc81ca813f1cfc375856a80af25b4442403f874a1a3c04f812f039600dc00081d7111e26d432b88e71302238c02b85ab007d015e34783a51096015c05988e483af1a3c1d28a11006d072e000887a825f132401b409f8002206a01ac12f013e00d20dfc2fb05ee20f20dcc2f112ea00ca054c0a9177506de005801514a506d619781b389e6057c1d7896704f1014e0b38052832b0bd40ca418b85ee062a0d3c5cd0b75069635d87b480a71aec02941958676154a0c5c33d1395061617a8b3c82eb1aec4e1415d888620a20aac6bb0461053e2ca8b38829b0d6c1f141418cda1a22096c3570981046e2ab83a280cb19cc1274041975e0102019c159016e03ca000c00100ca26d4019811b0c42252400d865d025904fe1028642825b220c3b88969175e07fc0f3411b806626d4000868f0cba046c44183fd010d00ce32e803281a31acc12040898bde153c44b403f8612269a019c56500ca26d42d5855700021a3c01f8621082e0fec5c78aa1003601a42a781bf014a01642638a45041200ca01fc065136a16ac01f8001171e2b2c5ad887d025a12b4442886b0d660db406a80d1061e022450e412d8b5603844d3880c825717c42ee88b0824b17a441d411b90ea2c5444140d181b6034441682810227056405b81ca81a32f0406840e18612203202bc5a30bc2153c2ae8bcb09920104085846d00ad0196268800100ca02b64aa89b480af104c31d864300ae091c13282aa80cb19740568001129200fc34789b510ea042c043888511f6220c0328329022226ec0898a9d131d0196359883900ca038418741178026002c3a6411389f6282a088c32901b62dbc06840ad8cba02b2085cbcb0b46178420b854f055e15742ad803100b2107c2338b0b0c861cb412381e5038502b60568001101a13244b689b0815b19740564087810e2602065c32b078e0ca419e833b092502b600080ad1362032c071c72d097e2602068c859061a19cc41d80e30e62177c06840e1905a036e27e820681a313dc45840cb910a21ac44180b38d6619ea056c00114222032052c41f161502264a689d0810f2ebc1c4407380a207ea038c6551209)) (q (ReplayFast.packedGroup 6 0x1954481811b15a10226018808901c602b6056803f07f209ac460884d00de23ba071c0310602284c5b94089806201041358b7280df056402a81ac806300fc1d280e902aa01bc01882af16e6022407189b481132ec402a80d5136a00cc0f386f3038a1092037c0e9074a05540378949007e05641fc819501122ec402a811d0417197447d83a881132ec40ac8055023a19744da83a9110a16ac044828110b107c6565856f130906b614281ac80df006c4a48a25160e01bc4da85e10b4607be2a780b283ab0c3c08286cc83a7242428c898504e22af447c806f03a60a1c1d0825b028a0fe4252864f08f606620e9c06f0a322af4484848707360f4427b847b09ce0c6c344406f8bce01ba0d6c3a913fe2b22043c08701f1068606481b8807f06fc32e803e82ef0d4c1cb82b5041501b61cb806c82d7059435d8b50827724342ed876a81b713f44d180db04ae175c0bb876b02d6145c07f83a10c1e2612029c9090a32014c09d898504e20e820bbc4fd1346036c12b85d70ed6145c4a2898480a7242428c8ab1123226142a28637051900fe43887e7105a006c4a48a2500aa03a40bb887f02ca12dc0e9803f0d760eb43a787570f3e11640d084e909fe13e402985331162140c2db86a70d5617e41178611072e0fc4441886d050206b443e82310a0a20f410c81cd0dc106860bb887f096e074c01f805502ca1aec1d687530eae1e7c22c86f7105a006c4a48a2501d21a244d1820707e221b40d6887d046220f43ad804510ea26d414085c902ca1aec1d687550e161d44391874f0f0621c43f38877081e16a4267866303aa220c2a582130bf2092431584610d7a07c40d081ef16a62b6c112c2190dc1084e35482d3044907562c389730a160b3a0d6c65911022d6c227883d0eb621d201fc1d302ee21fc25b8165105a006c4a48a2500aa221412b8b5d046a048441e835304f621b41d487570f3e06b427484f91162182c55e86a90a060e7c298852308ae2cb44f388750b4600fc44041d382ee21fc25b816510e21f9c416801b1292289402a83a501d221ac0e986bb075a1d3c3aa8757126e1c2c3cf8459042613a427f84f900a6228c29988b110ea140c2db81e50d4e21f430880d50a0a220c0ea82cc84271aec4358165074a03a434489a3040e0fc42e4886d0502291c43e81e510ea116c31785f916410796261806907fd074e4a4882d110a095c0bb801b144a0e940908353035a13e4341876b0c162af4354814912320e842918263165a11dc31f41ad803606b4442418f88f614740f24177905a2524109801b16aa0fc41448885050213f44d187e900aa05dc1d4814b1516089c1ce85f5031e0abc32c8881081e176c28b89850c3225a42ca854b106105de00d8b5507e20a24442828109fa268c2e487e90eaa1c2c128883d03a605dc145c40f136105de27e851701fe26141ce85f902ee1fbc316428989fa268c3f482888427252441680db09fa268c00d8b5507e228941458621050221b443587e900aa0e94074821302aa21f45638a470a06052c355854512320a3621d8478851713f44d187e9110a0a2612b85d71162145c4c2860f0c6e05dc2a2428782760e82141c59b0646198a135ca13097e146446a84a30c8e0b54484425b88da146425e42598fc2166c30685790aea12544024031942612fc018830a8427284c143830a82ab131c33086650b660c2a08ec74f0f06197443a888315a621f2043c04d008e021a054c6b90425020e3f0859b0c1a0ac40f44035816e1b3c07c80b702b21b3c3848033023a047c041803480ab006c511865d00a901b635589d7056a01b41058b7d028e0d4419380e700222962036c6ab13ae0ad4479892f04160c04036835102aa29642b880a8843726a42f689ae841303a425384b709721994330830b0b66266c4608195118503465a0804d01a1063e263846f0a9101560df8361003601541d38b8f144a086c256820916e220b443680b7031e0ad443580d506922c22115c4610a71086e00d8b8f144a0154194836110fa0824115868884130d8400d8b8f144a01541948131967e04c20c7c36100362e3c51280550652082a098c22f13ad034616d851280ab01545c7820910d6006c51284ad090e0d8407486ab0a06034443f81650462063c41680b702ae04c40648b0882af221447d86bb0eca1f1a098c18f00aa2e3c0748487041221ac0688231107a21fc0b283610036289435589d7074a269430581550c9a0adc15c82b50f1a21b400c8365026217a42f3835d11621354344413186c22694441887f105a13cc05b86ab0a061f9c43b84ad0d0e268c1ae84d90a0208e421681310f1600744da881710e904c6367870902ae04c20c7c055171e03a4243820910d60344118883d10fe05941b0801b144a1aac28184ad031e086c35d828516560eca10dc9d7110a182c12b88b109f206b657689b4831f046402a8b8f01d2121c104886b01a208c441e887f02ca0d8400d8a250d56140c4388877095a063c35d828507661d443a987570e461bdc3cf804505d214cc29b84e909d6118410386890d0a21b41f885c906ca1af40d08ada831f032441e83610d56275c43888770fd2121c442852d134a183c305812104f6220c0aa8353056e0ae4436878d06ca006412b88b109f2147c342807f154202042c181ad15b6072410d818f03e9095e2f384ff1345) (q (ReplayFast.packedGroup 6 0x3cc58b86f30a061b42020c3a5002e019c29380690cda239445f887b0b5e198c0eb808309762c044da866d0d1e017c02084d709b2135425283610192042a033c66d11ca074c46f4063802e20da023c34110ca1d4c37b84b10eae1e7c3aa86bb02b212ec45184f509da1aec25d8b41050203e4079813501a2011c066851306d61e443c786c30e96074410e85ff0db9011600b804500a72e344254045802e218400b820d008a005c4474045802e0154425887b00a6018c11f81650cda005c1d285ab0cc2129c03388e50d762e4c02280d511ba01a445f845b034a2c8427485f90d0a17244a9406796b216ac3368aa504ae178427c813300ce182c102863c80c719b41b08363061e0d4c10387310d0e13e4537813280a7005c43d866d02320e9407488bb11be1a1410380db02aa014c18788e511ba2e4c523814b0cb62384486813b0a2e03fc2a2891908f1017e3368aa480b708ec1884055802e2e72022cb230759005e00d8a23037e005a01fc4f91161007e28f810e802f005c32e803e802f005c031801e807f005c00d8949144a007c19486870d122d7c0228055074a03a441e882d01960d04280887f10b2135426c898d0d4e0e641cb8885115a0c2c5028565158a198a00bc65d1292006c512801f06521a2427c820302321a1c2748b5f008a015401f830f065a05743d58165096e005c35d828507621d5c3cf85330a06016a00bc0170902175c433403f9292006c512801f06521a2427c820302620e6c01f852300b708bc353403f803e0ca44a4801b144a05dc34484f90d0e2d7c1d280e9090e22c40f282090bbe00fa022c65d1292007c022805f00c6006c512805501d201b402d85b30cc221ac416887d094e022202fc01f00be018e5b8830e80bf01a402dc01b144a007c194811110fe21d4416834110b226344c7888511021aec0de40459292006c512801f06521a2410184f9008a01a4098822f042901164a4801b144a007c194868909f21a1c5af8a9b1292007c194801b144a080c211803f8d1213e4101812110fe08bc43a8859110a059422d82810d762c8201ac0d512ed007e00d801f144500ce55c83aa806306240fd81cd15b5007e0df801b007e02dc0ac811900aa0e940748031030601c400f88eb006619543928a25046220d427980630cba1fa443e888502ae23ec01a86bb0a060ea42cf86ab0ea21d4c3ab85f50e0e247437b879f023e121407c853900b60f544da804308ae02744d785ef055900d601f8159006200cc074801f00e2015447586550e4a08c400d8a25106a21f44418885107a055c47d86bb0b0e140c1d481130d4e1d3c24485f9166100ce01888350cba00cc2d683fd006201c4074801f0caa00fc2798b5d11d6006c05b815900aa1f9c43b8871107a221c512806d061e00d41d4874f0ea21d4c3a28707123a1bdc122811f020a121402f8045021210cc11040358fd209cc13d88590bd21a1431e86430c1610e423888b10bea1362019c03101d2007c2668210803f01c4018803f003e2d5c0198085114201ba019c59b05061f8412c860d0cc6125416986ac803f01c401f801f006600d4042c06300fb113c4da406389e612dc0ac805500c6082a01ac4f3096e05641808b4f006a018e3ab865d0f3e02b4442403582b201541d686bb173d00ce0188834803f01c41618031007e056402a8b5d165a108c41a86550e4a007c1d487530cba1bdc43a8ac91079007e2798b2d016e05640198707123a197408f84850fce21dc43a883d010a007c21983d904f609dc031888110b21b5c5e481d480672cb449086f5006603243cc87a704e613cc59683f9090e006c05b81591592211c42980e300fa214450f8581006901f657685e10c86115c21c85310166140c03e40e3908e13cc05b81590afa168c4288035143d01c6018801b007e02dc0ac811900aa0e94074807101c6252441a8a2501e22e7c35d83ad0ea6197437b887d096221aa078c59b0fc2183444c89a50c66133453286a70616148c14a84d5147e18f434485cf16d9038e0388031003600fc0ac8055074a03a42438949144a08240f28083106a13cc5cf86bb075a1d5c32e879f015b228c43a40838b361f8412c860d1132020c10089ad13be2d243268551033101c6018803f015a01c4018803f074a03a40f28835124213cc0ac8055173e1aec0c6827880df230c427806f11e901c60388031007e02b65d888eb00aa2dcc044c0d5037101c6018803f074a03a45968071061627bc494865d107a21fc078888080e31974038403584aa00d43c0407180362cb44a48a250b5e24d41fc8031084600fc08c886b00e226c4020caed00821402038c0550a3a11ec0d084a4808317844d48439027e158a018c031094e12e40208b1513022492020c031094e199425684b900e20c040568041160e09ac46040718062129c3328661095a12e41d280e9061616cc4cd8195118100c600d803f006202245ab8b1501c6046c2438071055e28944da8b15029e152c4b48595121a15dc16982d101fe066208dc0890062252408d838b04d614640f8411b930212fc5b940e380820a0a044c9b501c6022401f895509a224840378b9e80e3299c59a806f00e1038e5c68030811326d458380890062168c07185e1121a07ba071c5a316ba00fc2688b350c42056402a8ac900a21bcc37c86f7127a1ba43a983a904f6) (ReplayFast.packedGroup 6 0x19740554103853228ec00d86710cde191408140ab9476006c06180aa82071fdc2d58a0881870a6443740ab8ce60c3c51d801b0ce219bc32386490c8a067420788b110de20f45dc85610aba07841ea83e1087a0f942be85a310ea2834346888510b20ca413f80ab060e286c3328721020502ae435883d039e2034061883f00e602ac38a419d9476006c338866f0c8a21ec20788b110de20f45dc85610aba168c2d481a505fe2b8441683d5087a15f44428875141a180442c827f02061ac45c887e3098a2032081c4a7059e08f4406887d00a20fb42038763127a2d2a055c745126e27441bb86f101920c4c18881c50206085c0ce80ab05110e6e03c87de866b0e6c07486710cde19cc3228133113a212c2f682f90b4616a44728bb9117e20dc02880bf066a076c4308a0d087a0ba42b084bb033e044a0edc2f904fe06a458881da87370e6c40d4135833e06a409a8860873728ec2d185a9060e286c47288bf0cca23744e782ce872b005448b438b89ba10821c4c4e309ca194204cc34101320cba1c1c2f715790dee1638664856b0ad443b413185f204c20dac6bb036906ce35d81b285230bbc148400d8b12003208fc2f5023d0bee17789f2829b0bec0a6404d897601321b8c2f90df9034617680d081e7161c07940db8976036a1b7c2ff15190a7e176829e8303149c0c0436d8a4e14021b5c52709990da6293847686cf149c23a43658a4e14921a8c5270a450d262a38b74868f15145ba43418a862dd2197c54116e905ee0bd8b7482ff05fc5ba416f82de2dd20b8c17116e90cb628a8b74864b13dc5ba417d82fa2dd2191c46916e90c6e2398b74863314f45ba43158a362dd2180c51716e90bde28c8b7485e3119c5ba42e989f62dd216dc4fd16e90b4629d8b74859f13245ba42c7897e2dd20bcc17916e9099e1338b4702d10af62218afa83cf17b40f342bb898e2dd215ac65d119908265c988e483d308240f4422d82ee0694419822c856712cc5a642b183320b72156c71b05810a9e1798a01159d046e0f6811a854b060c353426b8d521a9c31e89c9029209ac131827907410516072814502720f0a151c5db13450a6e13f80f08467132c119429782ee06fc00781a516ce132c1818309045a2b8c0f5429587c22c3a0fac30503e90a4e38a893d12250a460e789f512f6294211eca1310fd01360268a4a812f0f041308139012e01fa0fcc00900222d0a0e5c1f9047a07ea002c00503950a3e00288ce841f00141074169800a05a20f7c00503dd0a3600286668513001420d4287800a1872141c0050c2509e600285f484d700142e74269800a171a133c005052d096e002829084b300141f34251800a155203fc00500fd092e1818a18849305dc0d2855e83b70d0c0ed4245802e1ec211dc293094105562b28154846f159445c41b78aca06da033c06715dd08d62b288ac8427084c577421b84362bba119ca3715dd08c61258aee845f1594133422d96522bba113c72d15dd088e4878aee844328cc577421d945a2bba10ac565118908362ce8aee841715ec577420986462bba102c565154d080e2b28b0083d307a4577414f829e2bba100c59315dd07d65928aee83e318cc57740a58aca02920f7c70115dd07ae5668aee83cf08dc57741e595662bba0f0c87315dd077e3ca8aee83af1f8457741d591422bba0e9c1e115dd07464fe8aee837f260457741bd8c2e2bba0dcc61115dd06b62b78aee834b165457741a18b3e2bba0ccc56503d506562b28618832715d4577418d8aee2bba0c3c57315dd060e3068aee82ef152c577416b8aca187a0b1c56507f105762cd8aee801f25a4577400d80a22a12002c7e9001e00340028b86810b021453a41599046215447787c91125055e336838d0d5505562be899103bd047e142811e829b0a143e3413f8ce60d34344410b860e042a09dc5a3106504d61ab83cc826312ec028822c823f057c19e83b2823b132c4e0411b974a00d2089c15b045900de23d849d13ca147401b411186b20f32087c307088100ee01d89ef11c100ee32d887a805300a401d410b8b5a2642084c3571319041633a861481ff005c01a88e881e7180c0e6856c81e306a40fa40e386c20b2206dc04d02c603da068c0b5096103362d286ec81971abc34b40ad81761f92044c0d50e7201c2039c58900e5021e54f88dc810b17ec2b34083974a2102038c0b7096101be00d88e9002e209a033c29b145a064c18c82690465015620e84290bed011649e818680830d8c4fa4035808a01540208b8d00ce005c336806300de01c4187808311be21ec0748837017e0cbc2538159115e23341d2888f06c600d432d816b11ba23843a7875303ca2ccc49b86f7117e021c4714083802e21ec0748837017e129c0ac84bf11ba00d45c6888e80e32f244da406f97521982033c0170cda018c41b83a511ca088c4c685e90b5e2d740eb835113460a7403384390a7e2cb4280847700d3246426c406386b60534455868680a71e2c24540478bba1fb2020c01700a60104022c017109501060208045008e056400b83a501d2223c46e887b016a00d4259881f02aa22fa01ac0d50069011e347801701d201a445f88cd0fea22bc430888f10f602d402388df1596266c4a04045808a018a020c055008a018c00b888f0082019e0ac801711ca21ec46e81d7016a03542538035806a)))) (q (q (ReplayFast.packedGroup 6 0x51202fc87b110e1964336862111022a842d1896d0dda017c43d801710de0ed41dd83590d56136432182d108720db2150c2a1107a0aa6184893485431884443866d054221bc5d188811542168c4b689ef0dda060c13582cf09961314173830310f60ca42fc887510fa21ac2c483ed039e15b43d787ad1246258c3938041003a0c3c2818bc106a62c5c13d882d02be0ea2150c307053f21ec4f789b084170874169820a852b0d041978099077a28d423c4267896a21ea103c6bb028200cc194836307660c3c0af8207105900ce35d89a3028217241948033017d098e406825d802e21ea0ecc1d903610946307864104c61aa2127c80d150e21ea06cc6c301b2085a06ec25d01b9052630581491579060e0f881830c7a0944135424188fa136a11fc81b17120a52119c03b11c908ae33783f6844f22941ac887b0cb62384060c00103de030434384f9049d08461c886aa828713840a1835082cf059c11541c38286070a0a4c6a902920d420f7c0010d11025e04b83be83cb161c4f041e183da121c1fe8a9f044d070618389ee83632f5443041ab871a1aac35686490cea065413782dc83270b3c5df417b87ae0c420b7c17b02de01fa0c7c23906b905c65508686813b027403f4025834a05dc0c94023804a008c160416b8cee29a40c7412985ee044e163849c80cf00042ed868700ce0792084c1db0576088a081c2ef06c6010449c880081530c941748132811f0e7c18a86aa80c30cc41b182ef147202a202ac17102fe01fa023c1cf00a20034039808f035609d413e81e0807700ec182884b05fe223c08481cf060e206c173805511d2044c10884a7008e130c46e850901aa1d0c16540478076084432f811302120c14425887b00aa22fc030819f035206c443088e10542011c5b48a4f0bca296c31e843702d601dc1b440618076044c084887b05fe223c182884b060e206c173805511d20034081871d06ee1bec44e8371106e01844db4113821200ec182884b05fe223c183881b0226021e15d82c7010d044e43d896d047d04260eb887b00760c1408482ff0576076c111823e821321ec4dc815d0226218415081090bd204a433786710c8610e4099411383ae129c01d82ff111e015447481c106ee0c1c40d887b022622fc0ea88dd0a1203543a1829e822721ec199803b060a212c183881b00a2044c11f41c1913a0934473834d038104d611189b482170b8c15b819882070be40818122819b073c1798b2f0019015643d803b13b6212c09a88bf1372042c40d82f90466015459681ef1066237444780d5039e0b2c3a086fb0cb60344470883706b2033209ac87b0466196c470813506521bb44738337068a099c41b4135860a212c183881b10f6014432d88e100aa12ec4dc811390f60c14425830710360b9c09a8bcb02260b12098c131106d08ce2d1824080ab0c6411980550cee19d409982f113b6212c41986630cc218ec447830705760b1c19a81828467015433b86750266178c120405592160aa402a83010466218418c82b480ab242c15486ab0d4e0cec134863700aa05fc15742a98c420cf435582a504d20e441c6810f055205fc18d888f1036190c1a480050b5a0b1c043884a867b0c5417b825100fe23740bf831b06de18fc3218005111e060c35285ad10960f1445f8307153e206a15ac90b04720ad4473805506760c54128807f0636190430581330bc6194a19dc6ab157a1a9c13481330c6e05fc221834680ab0ad402a8301027627bc14c896d054a223c183884b05760b1c19ac81b010f021c45f42b58cda0ad42f385d702660c6419283010cc605041da86aa86330c64473866d056a18d42f385d70d4e0c0409943198b46194a15ac66d0d0e268c17483250266182c55e86a906320edc31f42af868e0c9447385e50ca50a5617c884a846717ac2ec813283ef0bdc3554063914a006c474833f06760cf426f886100c620da0edc2bb058e0aba0e8c0950691070e2708364805b06a417c827f0059067605a81da805b00b4083c8b7067102fe35d8a6081570aec50b40278466074411340019476006c0008299020e030a000ca3b0036009c43d884b114a000419a81a48003000451d801b114a19bc3388133177220dc14a88bf0c8a156c331843d086e0c1c3af868d103602fc43083bb03b6190c47240279476006c1c2865d004d00f61678664804f009c1ab8bcb0002283451d8645153a20f44428295177210f41748875105a156c35881a51722286c406806b0071009e339830f1476006c00080ab033e19c433786490c8a19fc0e18395052a197443a886f10b220f45dc882d007a156c3318661106610f421b82e7060e129c435868d101a0ef41dd8051016e009c32187f1110a03543588434807b006c43788750afa168c0d2888504fe00f44068307143619945c882ce807b180400d886f01d201440ce886b05fe00f411e86b10fc500f643e803d07da07142b6877503ed0a56000864505290a9e15a82a680630ad401841c7856a071a189c2b515b50c4615a897085130ad43734217856a1b120f0c2b5132506460c881988387001c00881c2833b0ddc0e782f30ff5040e4bd800c800302ac338866f0bda004c0058015147604cc00087930bde0a640e140ab8156197408186710cde19144be81328207040c0558a3b00361914340855d03c2067419a88a4833b) (ReplayFast.packedGroup 6 0x130c15d880d10f621f42848ba311020094435865501aa2a1c443878b0d9e258c015807113a220b4187813f176a0192015cb89107d009643a8ba3110216a40068889003620cc437400d801a203401289b5004f2d840078303004d0096006880d00f20094437805f110a161401589b316c22efc41e88fb10d606ec0178089110e1ae4030830f0cf20254048887a812b1aac3538b1704e217e40b7834908ae18c440187b68123073c28182f710fa0fb456c801d06c21e1c04886a8811300bc015800d101a26cc5df886b16c220f40e780250376017c437888500f2161443d80890a060bdc43e83ed15b200741b0878713ae024637585f90ad902263368bbf07fa058c35586a7162e09c42fc816f032a0d2420f84290a9a08ac23c8919012a0c5c58180890192128c07e80a308fd02260e782cd0e7e1bac489402f801a203403c8267001a203403c81870cda00ac4d98b61107a2efc43581cf004a06ec02f886f11f622142c2802f126e2bc402083ed061e21f443d80890bf226b4354840f06c21a1c1948353036620b2044c05f110a0094437800d101a01e42c28187005626cc5b088fb107a00bc49b845b0d762efc0dd886b02ea27d43e187c1162e248c3cf85030726081a015c05f110a003440680790b0a009443784a704c60b3c43e887b030e19b44da8b61107a23ec015802f8cda1edc0178869017d01e643a84cb0ffd00be22d86bb0f2e1edc2978b1d02e9009643d812710f62e3c006880d060e26d40078a1b10fa259443a8665059e129c02f88850532055441e887b025a06c401283d7005e221413f83ed10e21f9c01587630f6e024403c89990d4e21ac28181cf175a007203cc3ed08b617e40ca862d0ace094c2e687ad0a0a1c9c00e402f883e10a411582a306b20db2015c3ed0f0624f43f9801c804b0fb422d87850806140c3b186a702ae24f42fc891310d5003643d89b101d2097401287ff00f221f4044809910f62b840b58665060a20f417386610afa21ac02f8885037e00ac458800d0e2a1c7449b815b005e140c56b400d839e014400681fb033e09cc13f81b1025a04ac44386b7007220b41aa8a02805f097401287ff011221ec3328305107a0b9c02f888508b612ec37d879f137a20b407c8277110d00ae43581cf10f603a4173888508b612ec1fe841f0cea15341b3802b005e08ec04d84a30a06027435481050bf208d42b0819f0526003204ec3b502b608ac3a088870f3e09da04dc49b04220392017c47d0482029c250402b8cea107c43d805109760ff41ea8059081600ac01787630eda24dc367871f02b626f40fd86ab020a20b4139852102d2027204cc0250ffe0ff40b189508113097403c887d05ee02243558269004a05fc1a4809b013210e41c686a701d219843328305107a05140d681b902d622c2044c07910fa0bdc01287ff07fa097432386750cee198433281291162058c0d686ad04d20ee4191834880f3009403c81bf136901e603c886b004a1ffc12e8a9f030101e60128ae104b9009612e805f004a21ec03c886b05fe26d400781ab05a20c0432a8887081e268a03cc025058e21f415d887504ba26d4161829903c220f2012c02510ea130c43d887d00f22b140a3886b01120fac488878b0d9e258c08380e2824f19b45c7410783ea0972071c86b01aa097441f8071105a038c10e8b8f01f30d641028140811321ac562887b10ea09740ef89b50532003c0bb80f9020e20fc0c681eb037a0f840e281f9002a065c52f8089071219441c5882d09ae1aac0b483b5024d08165af84d91161051e419825c80f3009443a84c304ba01e4085c299136901e643e887b04ba03a402f883d040a17e403c886b107e03540e78089105a017c44282cb0e7e1bac5c288810caa221c3368bb680f30bfc1c681ab0d3e01e41a88429032a2ba44cb82dd014e039a03cc38d00f2051c0858ab4840b21f443d89b504ba20f407485a90cc620cc173886b01aa073c16587410e4e093c32a8503130a221a012c05f110a2e8c440825d004a0a6441e827f036204b40c3cb83110d041e14c8106804b09740128181907a0a644d940778a0a08a2012c9b300a2017c442859103da116c253825d00ee1eec395833908160fac1ea8025020f08b4124402580be01dc12e887b004a041c5c7415b83da0d841c6886b107e27d2083c8850f761cac19c83ed10fa19b409681b1020e103c11a851d071e1aaa083c66d0f861c7c36787b7126e07b4438896b00ca0d64436882d054e26f443582e7042901de02f88850b2207b412e845b07fa129c074887b004a17e458c862d0d6e1724443896b134619b41ac84e9105a056c083820506da107c0ca823700ee01e41c781810d560dbc281883f0a622b544de410782ee069410d80b2804b014402f88850b22061c007802501f20b9c0e283eb020e07ea0c3c25d01d20ff41b5887b03da017c442845b094e061c435883f039e01cc38a871d126e1e7c4fa836113ae1ab4443850304ef1adc5b1418785fe26640d58649092e2ad207cc177034a061a010c3ed096601442c880f712660ecc3a986f70e321cac07c8189169a008422f827680bf0a7c02f880d17060a8212ec25d10dd03de58280f684ef033c36180d3042e09dc0184263898a098a02fcb8300bd051617f886b0ffe0ff44068163153e21f409482f70c8e11f435584a3076a)) (q (ReplayFast.packedGroup 6 0x203a01cc88f00c2239a009c03911c1002e009800b0191030e44a80c31049032612287a0818723c454f88ca807300e4453407980f206c200fc239003d019e11c8066817704940d840b784720e6a059c239041102c64c681b0815b2f240d840a584b606c2051c29d036102861ad81b0813b08e4155409b84720d7a04cc5eb036102562f481b0812317bc0d8408d848e06c2025c04b1545022e49e837504ea073406e822480b7022c454805b0236208c5b0826c8117221432e823281130b3c042c349068210e423c40798002298a039c45b0b220a1435d815f023e1d543ab870b0f3e05d405f85f90b921a9c34285030a6901c6137819880cb0fb44eb85f90f4900ce32185e50361007e1fe81b100de2d6c4078ba50b56206c00d881106c6007c0328823050216140da8033101220ac27f854d0bb602ca032c5ab000217845768bcb04d60d74305882a803f01bc5ad880f10220d8c2d5866107fa0dac40d8001043608840bb814f1046074c431828108f614740da86ab10120e8427c801e80bf04240df405b920e006c03d405791fe006c45340558cba000a01dc65d007501364728591117d011e0ed81be808b00540058013079d00e600b8820805f207400b88dc8057034405a867c8053195c0014025806a202a00cc36b15c1000e4da800d1112000c442801b10de276c0068889003621bc0018885003207044064019907a00640068889003621bc0018885027621ac2d1802507fa21c441f802b10fa21ec01c8163009a015418780450c8a192c3268029005e032425285030386011c38a871d12ba1bec4de882d06961bb4190888706c2295a023c58900a226fc023819f149e06c2014c003110a168c4f1800d1112006c437813b10d6073c012858900a200a4253801910e21f9c39f87410d961ba437586fb137e01cc4898153033e09cc12a85f90c0e293c3208b490362115c458827d0816133c0bd4055839e16240288377011a033439d873f033e1ca43658a4f00e606c40e5805a809b20f40068889003621bc0018885027621ac01c81cf004a1624014887b00a220fc25380190b460f540268377011a033439f87410e7a067c36586e90df61f54039840b137a09cc22b882d0c8204442fc80cb110d01360068889003621bc18780450ab201940c34045804a00e40068003110a168c2ab83fd014a02cc5508186807321ec0128003110a0ff45c78001046100ae0748029003200941fe848706d500a600180568033000c442896d001a222400d886f0006221409d886b004a0b3c163880d10fa21ec0f080d5107a2e940fa8ad30f1600ac4b189d110d9000e01283fd001a222400d886f0072000c0fa89b3001e06fc17f81db0445000e4d9887b171e00a44068025097200344448039008a0b1c43e83ed000608a43c386eb1695000e0128029101a00e402282c710fa013441e8a9f10d60034444801b10de0bfc1c0886d00a20fb425c85850c0221c43f3850f0a22000c00c856d0f5e1e9c3d686eb0e1a0acc203842f08be0f541ed87a900be1f5c02a405f805220343f380c9001a222400d886f05fe1804438836106f20b7c188805f0c9a0ae415b81a70b921e344f581b080ab180439a86250c4e017c129825f00aa086414681b080bf0c4405083128033032443881c50392073417082e305720adc143878d01020064189400380a20fb425c85850c022ab424780030ec61e1c0e682b3080e1bac217845f0109013600688890036030a022c00d1112006c437866b001a222400d886f00722b844358029101a1804012883d107e2a7c43e80450a060cb4207806510da0ddc046894d0d39011601c800d1112006c0128029101a21bc570886b107a2a7c43e823d00a220fc25c83fd02c6188414a84a305b603244168045016e078a014c0250b0a00344448601003621bc01c83fd060e26cc167817d143619a4570887d0b5621ac1f6883d039e07943d6872710f6000c00e80c90a0604040e8802880730034444801b10de00e44068307004a0ff450d8721007f003c4da403990f6195401c882d001a222400d886f110e0d645d18881045600040f78731007d00e643d800d111201ac01286b108b6006c01c877f107a030c440402f805e0c3c012800d1112006c437804d107a0a64182805f126a2204416888508b61ac43bf404d8cb221c40068889004a00bc03c86f70f361be437486cb0de624f402881ed09720b0c1fe888100e2117402685910b12221411183eb080a0f541008b8e809b07b416183fd009a0fac111819b039e15a403986930d22022a038c871001a2224012802f00f21bd448e830f0972006c437808900e20f6c05684f109d204fc44340718fce21c40068889061e00ac017802500f21be437480510972006c43782c906fa0dfc038828901be1d8432a81cf07e6221c4fc834d0ce605c2044c0bb01620b24038c37f00e101e602884b901b603d40a980bb016201c60e382ca805f0c3c015887d004a12e40068889003621bc163823d0cc20c1441e8051005e20b405b80f50de6196444081a512da0114442402f801a222400d886f171e0b6c09f402b805600bc5c7405f860a083a017c00d1112006c4378065027e0c94145402b804a0034444801b10de142432a8a87110e1e2c3c1834d027e1b3c3cb84e900e2188c4168121110900960068889003621bc43a87ff00f2) (q (ReplayFast.packedGroup 6 0x62c05a88bf0e0e1e7c342830f035e068c50b84e9094e059c36d4067936a2c6c43d88bf0cae019602b884b009621ec00288e5003629344da88e700c219b403940618f8a293202bc01b149a015c4da404b803629344da804b1096015e08d8b611035012e00d824d10f62934473866d000a0e9405988e50d7626d40d4804b031601cc40d8b1b117d012e00d824d10f60bd40d481ed074a018c52688e70cda001405988e50d7626d445787f516ee03041a9830f00c21d3c3a887530eaa1c8c48a87190e160b04032881b00ae02e405788bf0b52285c2278663094e2374185804b02ee086c0338213026617e426784f90d0a172408682430c5e087c3b7404b8f06161c0458a5103fa012c0e480ed0d861234285821680cb093443d80610eaa1c2c3a987190e9e1e0c17a81a911ce00141d280b311ca1aec4da88af0fea0a5c58d85870206022c45f81fd017e223c125804f0ba6173446e89c500ed01861d2801b049a21ec0318a4d11ce001405988e50d7626d40a6818510360d841b182971636223c2c388bf0496116c03288dc80af0014472801b149a0e9440d808315e600d2021c2f71499008e05a80bd004500ee0f6858903ba232201bc4f916ed00be1ce8104804b237406a888e8047089c5bb401f82f22dda00bc1cf03520a6c148871506c224f454189d6801b0a14028800b0966005c0b08151042e1d740068af3031206bc59d8313015e07ca006c7170e3a24543868b4d080e10bc01183de801703cc0e6834f0f5d0016006807b000a002c037401d8052004e061885680170014009800b0b4604bc33040138382002e005800d8c420154119400b800a031402b4005801a197400582a9136a004c187803b00f6212c00288bf001627bc4b680270606131444788dd06c62b62009c03b00f621ec42582f5000a22fc00589b513de25b40138303098a162444788dd039e0fb45788715173a02ec13d80f08017027c01d8037007601ec002809900160c3c05d801d0d1e27bc2d186ed05ce00341948353088a03fc0b28017035204c2005c66d000a007401d807b061a004c22280170016058c4da89ef12da168c55286ed0bc20dac135828f0c16007c09981d904ae063a00fc87905aa1362009c03b00f60c34006801f1036046c009400b8cda001400e803b00f605740eb8183054a0dac2eb85e70a3a002a00fc03b001a007c009c30b0cb627bc009401f807601ec00280990cda00742d7801f012a02c405189a3014210e41b6806906d1007e00b801f01dd001601d807b0b5a00142388465023a027c3368663004a09e4006830b023622ca012c7bf0d521aac005860f0a3e01fa002c09f000a16b400e803b00f619b433189e70cc2094417384a7099601fc0f88203005e025405880a3001a190c4d18329011a0284012830b04f2111426c8165002e002c41b89a9057a02d420880130086290a017c0050b5a19b4128807f0cc2132c331803b00f6279c0178643013a046c459800c805f19b40f882e7007601ec2f085e70026002c28f86ab06c20e7c03082fb006a009440d865d01c100164da802f003a270426180cb099601d42d6803b00f627bc066820d000a190c10180a508220f8400586770076003418589b90d0e01b44d184f9031d00be4e085ad0126190c01780cd8bc2027e4dc800c805f132c01d8036803b037401d801d005e25b401bc0cd002500ce19581a904f607f438a87170e321e0c48a875317660ea4075848e805f16e401d80db03da0074185809f006e09e418d8397061e0e7c1b082e7001a01ec32f82c7005e038c04c858901ea03a43d780df0cb60294019801281d303bc04c80f90bf203a207cc6a704d60c042ea800a81eb036c04f803b00f6007404c858901c60b1c01785b90cbe00340f6830b006e0e5c187827906c20b9c0ec80df0f5e03a42fc826b0bc603be32d801281bf09ec0d4832b12461cdc38f83a9176607f407780de81d3162451e40e38b72197c01d80db03da0074185809f006e09e4006807b0cea19dc350865b001627242f18012813f036c0f685b902ba075c0ed81e8806f003401b866d013e25b447e409f807601ec00e87bf0cee002c17886490c8a03342dc80db03da0c2c32f80130bc6156c321855d0c7610f413281910d3e0d1c172813904b100de066801d001a00ec355803705a2004c55289b88133206400b88be806f007401d896d00250076006865b006e036c16781d701c616244b685b9060622440e7809903ee1aa435588ed0bf2140c1f6856d0f5a1c9c00e88e081330034167896d0cda23f201bc0e3059e075c4b685b90606036c006803b00f600dc33a86770d461a8432d876905e203d4197828314ed00de06d800d007601ec2dc8303059e25b40eb80e306c2058c01b80990cb60e0c2c488ed11220fb40e7809f024500de1b0803701d10266167896d001a0264178865b0ed1026607182cf03ae25b42dc830301b6003401d807b01ea052c0b7828304e20e6431f830f0ed6196c04c893b112103d61b0834905ee03a632d88ed15b22242071c2cf12da24ac00640db8b720b9c01d807b006a003406d881b0cb60c24167896d10a1037e33082cf0889037615d89c081b7197400640d18cba043a066c65b001900ee01d800c819710a4065401180220ae415840cb8cea0522005c015001503262f682e913450186445888f002e) (ReplayFast.packedGroup 6 0x48003002200040398017005211140038019009d0006008803d0052003417f801b00160174002864900021b1c3f58b370072012a002c015007a003400d82ff0216002c002805d00be003c570805300ae0d442148195046e09bc1e280fb05c5002e005800d15c20dac007c00d0052003c000872e801f005401e8ae100360bfc085805300ae011c24b8062801b0054001800500160e9400e801700760034037804f00ba29e400a82eb039e0a6c38a865d11ba0fb4578400d802a005c00e80290022042c0018005001600340098079001e20543ee8819103a203c22d84af00660c3c1a68020801f06a41a1819d111a003c460401d8006286c4598029002e013c0038011000600660ce80790229005e036800280230054085800b002e00d400c8073003a005400b80730032007c02e803d0216001417f801b00aa02dc03282610022066407382b705bd006600a8017003e00f4002800b02c6286c16380430082018404284a308fa01d40724017807a000c00b8019006226e200cc03d002e0c1c015830f1436002c4e2803f005200dc22d802d00ba000c0228807117a225401988f0802f002c00b8019002a005c014802d0016030c01780210089005e0148037005a017401f803d0216000c1d2801705fe0094026844503520be432e80910046239a00bc029002e2094000802f008a04fc04787310101005e00a803f005200dc22d805d005a09fc01e810b00160774001800502c612ec17c805101221c7438c870d0f76102c1ea8049002e009c01585f9036e18b402d85c90c9a193c044865f010501260018045137100de0058049119500b60858857000200bc344808f0e6200dc3894021802a00f40028021004e00b402c403f8006195c01f403d802a01a4183803d0006002c1d2806f143224b44e787ce807f00fc0334069888a001c027800300ba01a4014872f00d600d2036c10b146101a6222805d000e013c001806900d719740ce810b109501a600189b9002a01ac0018001005e1a1c344808f0e62172401b80c70f861c7c08580910e250176001807913710126000800b005e0122027c003001624b2024c689011e1cc401b8116800f001c0014033802a0fb40d4858505d6073c204803305360f2c024804f0e2a017403f406385c60adc0384033802a0dcc3018adc80630bf40198068804b005400d80170061002e001865d002a2c3403e840d151e001c03c8833103608fc447802500da212c0e78587001625ec14d405f82da01da01fc001005e1a243438037010d00b60a181b7063900560048b0d011a042c01f82ff00be01e40018015026a0fac32e802c802b000c32e8b0d007e000c03c810b05fe00541a181d500be023440d88dd1096223c0d4800e805b001445f881b11ca00b44254035800200d40178688808b0004017808f00c5005604581a1000200bc0478689006e011400a807a81131284053823a80f702240f54009801201ea048c1a9162501e603c89b480bf017c4da408f845626d2000c0011369023614b89b48117079c4da408982ee26d2043c8d71369020e2ad89b480c71a2401b8062810300dc431407f81ae036203bc0b7078901ce183803c80df034403d4027802e009a034c01b00d100c6018822e8057005c0108031004e00ac1e083bf027a0962036c305174101a601783c0800f19740034067800a2412032c2dd10260b8a031c7310ed5016600b805880c30bfc1bd405b804200c418f40278042009a011c02305590166010802a80af006c013405580360f12029c01b0055013618783330005012e16c82d7012d011e16f84970055010602181128073046404d403585b62dda019c17316ed00c61a58b76805f0d645bb402b8d562932013c6a9149900861c38a4c80370e3452640178cf22932007c2ed0055003602d815880170bac09b40078466001c452400980aa001e4da887b001a001c40d801b149a012c43d89b50012011c0d28177031a003c08d805f05a6082c3558301004d00264da801b149a012c055800710360e9443d8083006a046c004888f0016058c163812905ee1994323858f0d55002e43d89b50016003600089b8801722bc46e80071036006c52683a5009621ec0418035000a23942c38063136a155c3fa80ab117e0fb4006828500a2002c259811b0012223c00b830f01ee00bc01080cf01a60d8413c86b9006602040308217016a2cec514402f8096006c1d289b5149a001c40d811b10f6020c01a8009111e023c45788dd000a23942c380630aae1fd405588bf07da003425986ab0a0600e4017807f010200c402986cf0ee500c62c3828500a212cc1f6800d00a603dc38f80308073012c00d8a4d0d560c044da887b004f04cc06489b8802f19e41cb8ba703ee06dc0ff8327032a2df4574892e8013206c161808707fd001e00d804b10f600144728a4d136a0e945b081931636009c425888f03760134003830f173a005c05640078036012c43d8a4d136a064c447800511ca2d844258285163601341d281bb004e0c3401c804106c619b40648017126e0a44048874f033e1a144cf83250152052c2a684a900b2001c00482bf160611fc17b81f712320222025c04b00ce206a025c00511ca015c4258285074a012c43d80630d76006c52689b5115e1fd40b28657029a239c03080650ea21d5c3368091015a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h106 h123 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3930,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1831,Z2811⟩,⟨⟨Z334,(R Z4028 u90 90),Z334,Z334⟩,Z1197,Z2135,Z3193⟩,⟨⟨Z597,Z4158,Z597,Z597⟩,(R u124 Z1429 124),(R Z2377 u106 106),Z3445⟩,⟨Z806,Z1580,Z2650,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,(R u101 Z1895 101),Z2859⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4066,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1223,(R Z2220 u123 123),Z3252⟩,⟨Z682,Z1496,Z2427,Z3524⟩,⟨Z865,Z1600,(R u124 Z2682 124),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1098,(R u101 Z1938 101),(R Z2910 u128 128)⟩,⟨⟨Z467,Z4106,Z467,Z467⟩,(R Z1309 u25 25),Z2256,Z3321⟩,⟨(R u71 Z745 71),Z1514,(R Z2482 u128 128),Z3578⟩,⟨Z909,(R Z1655 u128 128),(R u101 Z2738 101),Z3831⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4008 u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1161 71),Z2031,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z535,(R Z4134 u106 106),Z535,Z535⟩,(R Z1391 u123 123),(R u101 Z2317 101),Z3385⟩,⟨Z775,Z1553,(R Z2592 u122 122),Z3651⟩,⟨Z950,Z1750,Z2790,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3939,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1010,Z1843,Z2821⟩,⟨⟨(R u7 Z341 7),(R Z4033 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,Z2188,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,(R u124 Z1440 124),Z2388,Z3458⟩,⟨(R u1 Z814 1),Z1584,Z2657,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R u101 Z1901 101),Z2880⟩,⟨⟨(R u65 Z431 65),Z4075,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1228,Z2224,(R (R Z3259 u123 123) u128 128)⟩,⟨Z702,Z1500,Z2437,Z3540⟩,⟨Z875,Z1627,(R u124 Z2687 124),Z3787⟩⟩,⟨⟨⟨Z157,Z3989,Z157,Z157⟩,Z1121,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z493,Z4110,Z493,Z493⟩,(R (R Z1364 u25 25) u59 59),(R u124 Z2268 124),Z3333⟩,⟨(R u71 Z751 71),Z1528,(R Z2487 u128 128),Z3595⟩,⟨Z921,(R u37 (R u1 Z1666 1) 37),Z2753,Z3866⟩⟩,⟨⟨⟨Z287,Z4015,Z287,Z287⟩,(R u71 Z1169 71),Z2052,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z546,(R Z4139 u106 106),Z546,Z546⟩,Z1395,Z2329,Z3395⟩,⟨Z787,Z1557,(R (R Z2616 u49 49) u59 59),Z3656⟩,⟨Z964,(R Z1762 u106 106),Z2794,(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,Z1867,Z2843⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1212,Z2197,Z3220⟩,⟨Z631,(R (R Z1469 u25 25) u61 61),Z2401,Z3500⟩,⟨(R u65 Z840 65),Z1589,Z2666,Z3753⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3965,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,(R u37 Z1907 37),Z2884⟩,⟨⟨Z444,(R Z4086 u106 106),Z444,Z444⟩,Z1232,Z2230,Z3272⟩,⟨(R u7 Z719 7),Z1504,Z2457,Z3564⟩,⟨Z879,Z1631,Z2692,Z3803⟩⟩,⟨⟨⟨Z161,Z3993,Z161,Z161⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z499,Z4117,Z499,Z499⟩,Z1369,(R u37 Z2291 37),Z3341⟩,⟨Z764,Z1535,(R u121 Z2525 121),Z3615⟩,⟨Z928,(R u101 (R u65 Z1703 65) 101),Z2766,Z3881⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4020 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1175 71),Z2056,(R u121 Z3137 121)⟩,⟨⟨Z568,Z4145,Z568,Z568⟩,Z1400,Z2341,Z3430⟩,⟨Z794,Z1563,Z2633,Z3663⟩,⟨Z986,Z1788,Z2798,Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z1025,(R u101 Z1889 101),Z2855⟩,⟨⟨(R u71 Z369 71),Z4052,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,Z2205,(R (R Z3234 u59 59) u61 61)⟩,⟨Z652,Z1475,Z2414,Z3510⟩,⟨(R u65 Z853 65),Z1594,Z2677,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R u101 Z1933 101),Z2897⟩,⟨⟨Z454,Z4094,Z454,Z454⟩,(R u121 Z1277 121),Z2238,Z3279⟩,⟨(R u71 Z736 71),Z1508,Z2461,Z3572⟩,⟨Z894,Z1638,(R u37 Z2703 37),Z3827⟩⟩,⟨⟨⟨Z190,(R Z3999 u90 90),Z190,Z190⟩,(R u7 Z1146 7),Z2025,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1384,(R u101 Z2310 101),Z3373⟩,⟨Z770,Z1542,Z2573,Z3619⟩,⟨Z943,Z1726,Z2783,Z3885⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4024 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,Z2060,(R u121 Z3144 121)⟩,⟨⟨Z572,Z4153,Z572,Z572⟩,Z1408,Z2365,Z3436⟩,⟨Z800,Z1568,(R Z2645 u123 123),Z3690⟩,⟨Z994,Z1814,Z2806,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1005,Z1839,Z2813⟩,⟨⟨(R u7 Z335 7),(R Z4029 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1199,(R u58 Z2136 58),Z3204⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,(R u124 Z1430 124),Z2382,Z3446⟩,⟨Z807,Z1581,Z2651,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R u101 Z1896 101),Z2869⟩,⟨⟨(R u65 Z422 65),Z4069,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1224,(R Z2221 u123 123),Z3253⟩,⟨Z687,Z1497,Z2430,Z3528⟩,⟨Z866,Z1604,(R u124 Z2684 124),Z3764⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,Z1102,(R u101 Z1939 101),(R Z2911 u128 128)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4107,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1341,(R u124 Z2257 124),Z3322⟩,⟨(R u71 Z746 71),Z1517,(R Z2484 u128 128),Z3579⟩,⟨(R Z911 u90 90),(R Z1656 u128 128),(R u101 Z2742 101),Z3832⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4010,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1163 71),Z2034,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z538,(R Z4135 u106 106),Z538,Z538⟩,(R Z1392 u123 123),(R u101 Z2320 101),Z3386⟩,⟨Z776,Z1554,(R Z2593 u122 122),Z3652⟩,⟨Z952,Z1754,Z2791,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1011,Z1844,Z2834⟩,⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1205,(R (R Z2191 u41 41) u59 59),(R Z3209 u122 122)⟩,⟨(R Z621 u5 5),(R Z1441 u90 90),Z2389,Z3463⟩,⟨(R u1 Z817 1),Z1585,Z2659,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3961,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z2881⟩,⟨⟨Z436,Z4077,Z436,Z436⟩,Z1229,Z2225,(R (R Z3260 u123 123) u128 128)⟩,⟨Z703,Z1501,Z2442,Z3543⟩,⟨Z876,Z1628,(R u124 Z2688 124),Z3789⟩⟩,⟨⟨⟨Z158,(R Z3990 u106 106),Z158,Z158⟩,Z1124,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z494,Z4112,Z494,Z494⟩,(R (R Z1365 u25 25) u59 59),(R u124 Z2269 124),Z3335⟩,⟨Z758,Z1529,(R u121 Z2516 121),Z3599⟩,⟨Z922,(R u37 (R u1 Z1672 1) 37),Z2754,Z3868⟩⟩,⟨⟨⟨Z289,(R Z4017 u90 90),Z289,Z289⟩,(R u71 Z1171 71),Z2053,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,Z1396,Z2330,Z3401⟩,⟨Z788,Z1558,(R (R Z2618 u49 49) u59 59),Z3658⟩,⟨Z966,Z1765,Z2795,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,Z1869,Z2845⟩,⟨⟨(R u71 Z366 71),Z4046,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2200,Z3231⟩,⟨Z635,(R (R Z1470 u25 25) u61 61),Z2408,Z3503⟩,⟨(R u65 Z843 65),Z1590,Z2674,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1070 u69 69),(R u37 Z1912 37),Z2885⟩,⟨⟨Z451,Z4088,Z451,Z451⟩,Z1234,Z2232,Z3273⟩,⟨(R u7 Z720 7),Z1505,Z2458,Z3566⟩,⟨Z882,Z1632,(R u124 Z2693 124),Z3805⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z500,Z4119,Z500,Z500⟩,Z1372,(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨Z765,Z1536,(R u121 Z2529 121),Z3616⟩,⟨Z932,(R u101 (R u65 Z1704 65) 101),Z2769,Z3882⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4021 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2057,(R u121 Z3138 121)⟩,⟨⟨Z569,Z4147,Z569,Z569⟩,Z1402,Z2342,Z3432⟩,⟨Z796,Z1564,(R Z2641 u123 123),Z3665⟩,⟨Z991,Z1791,Z2799,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3951 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u101 Z1890 101),Z2856⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,Z2209,(R Z3236 u59 59)⟩,⟨Z674,Z1476,Z2418,Z3512⟩,⟨(R u65 Z856 65),Z1595,(R u124 Z2678 124),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1077,(R u101 Z1934 101),(R Z2906 u128 128)⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,(R u121 Z1279 121),Z2241,Z3284⟩,⟨(R u71 Z739 71),Z1511,Z2462,Z3574⟩,⟨Z897,Z1643,(R (R Z2722 u49 49) u61 61),Z3828⟩⟩,⟨⟨⟨Z247,Z4001,Z247,Z247⟩,(R u7 Z1148 7),Z2028,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,Z1388,(R u101 Z2311 101),Z3375⟩,⟨Z771,Z1546,(R Z2588 u122 122),Z3620⟩,⟨Z945,Z1727,Z2784,Z3886⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4025 u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1193,(R u121 Z2102 121),(R u121 Z3149 121)⟩,⟨⟨Z579,Z4154,Z579,Z579⟩,Z1411,Z2369,Z3437⟩,⟨Z802,Z1569,(R Z2646 u123 123),Z3696⟩,⟨Z995,Z1817,Z2807,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1007,Z1840,Z2815⟩,⟨⟨(R u7 Z337 7),(R Z4030 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1200,(R Z2139 u41 41),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z602,Z4163,Z602,Z602⟩,(R u124 Z1438 124),Z2383,Z3449⟩,⟨Z809,Z1582,Z2653,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),(R u101 Z1898 101),Z2873⟩,⟨⟨(R u65 Z424 65),(R Z4070 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1225,(R Z2222 u123 123),Z3257⟩,⟨Z700,Z1498,Z2432,Z3531⟩,⟨Z868,Z1606,Z2685,Z3784⟩⟩,⟨⟨⟨Z155,Z3987,Z155,Z155⟩,Z1112,(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4108,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1358,(R u124 Z2259 124),Z3327⟩,⟨(R u71 Z748 71),Z1519,(R Z2485 u128 128),Z3589⟩,⟨Z917,(R Z1657 u128 128),(R u101 Z2745 101),Z3854⟩⟩,⟨⟨⟨Z284,Z4011,Z284,Z284⟩,(R u71 Z1165 71),Z2049,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z540,(R Z4136 u106 106),Z540,Z540⟩,(R Z1393 u123 123),(R u101 Z2322 101),Z3388⟩,⟨Z777,Z1555,Z2594,Z3653⟩,⟨Z958,Z1757,Z2792,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3942 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1012,Z1846,Z2837⟩,⟨⟨(R u7 Z344 7),Z4038,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1209,(R (R Z2193 u41 41) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨Z628,Z1447,Z2392,Z3477⟩,⟨(R u1 Z823 1),Z1586,Z2660,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3962 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1060,Z1905,Z2882⟩,⟨⟨Z440,Z4080,Z440,Z440⟩,Z1230,Z2227,(R (R Z3262 u123 123) u128 128)⟩,⟨Z705,Z1502,Z2444,Z3550⟩,⟨Z877,Z1629,(R u124 Z2690 124),Z3791⟩⟩,⟨⟨⟨Z159,Z3991,Z159,Z159⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨⟨Z496,(R Z4114 u106 106),Z496,Z496⟩,(R Z1366 u59 59),(R Z2271 u106 106),Z3338⟩,⟨Z759,Z1530,(R u121 Z2519 121),Z3613⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),Z2757,Z3875⟩⟩,⟨⟨⟨Z290,(R Z4018 u90 90),Z290,Z290⟩,(R u71 Z1172 71),Z2054,(R u121 Z3132 121)⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1397,Z2333,Z3425⟩,⟨Z790,Z1560,(R Z2619 u59 59),Z3660⟩,⟨Z970,Z1773,Z2796,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3946,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1020,Z1870,Z2847⟩,⟨⟨(R u71 Z367 71),Z4048,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,Z2201,(R (R Z3232 u59 59) u61 61)⟩,⟨Z644,(R (R Z1473 u25 25) u61 61),Z2409,Z3508⟩,⟨(R u65 Z849 65),Z1591,(R u124 Z2675 124),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),(R u37 Z1915 37),Z2886⟩,⟨⟨Z452,Z4090,Z452,Z452⟩,(R u121 Z1274 121),Z2234,Z3274⟩,⟨(R u7 Z723 7),Z1506,Z2459,Z3568⟩,⟨Z890,Z1633,Z2696,Z3823⟩⟩,⟨⟨⟨Z179,Z3995,Z179,Z179⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,Z1373,(R u101 Z2304 101),Z3359⟩,⟨Z768,Z1540,(R u121 Z2532 121),Z3617⟩,⟨Z935,Z1712,Z2780,Z3883⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4022 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1183,Z2058,(R u121 Z3142 121)⟩,⟨⟨Z570,Z4149,Z570,Z570⟩,Z1405,Z2344,Z3433⟩,⟨Z798,Z1565,(R Z2642 u123 123),Z3670⟩,⟨Z992,Z1799,Z2802,(R Z3921 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1030,(R u101 Z1891 101),Z2857⟩,⟨⟨Z386,(R Z4056 u106 106),Z386,Z386⟩,Z1221,(R Z2217 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨Z675,Z1494,Z2420,Z3514⟩,⟨Z859,Z1597,Z2679,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3981 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1087,(R u101 Z1936 101),(R Z2907 u128 128)⟩,⟨⟨Z456,Z4099,Z456,Z456⟩,(R u121 Z1280 121),Z2254,Z3318⟩,⟨(R u71 Z740 71),Z1512,Z2463,Z3575⟩,⟨Z903,Z1644,(R u101 Z2729 101),Z3829⟩⟩,⟨⟨⟨Z261,Z4004,Z261,Z261⟩,(R u7 Z1149 7),Z2029,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z523,(R Z4132 u106 106),Z523,Z523⟩,(R Z1389 u123 123),(R u101 Z2313 101),Z3382⟩,⟨Z772,(R Z1547 u90 90),(R Z2589 u122 122),Z3635⟩,⟨Z947,Z1735,Z2786,Z3895⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4026 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1194,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,Z1426,Z2371,Z3439⟩,⟨Z803,Z1571,Z2647,Z3707⟩,⟨Z996,Z1818,Z2808,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1009,Z1842,Z2817⟩,⟨⟨(R u7 Z339 7),(R Z4032 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,Z2170,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,(R u124 Z1439 124),Z2385,Z3452⟩,⟨Z810,Z1583,Z2654,Z3721⟩⟩,⟨⟨⟨Z61,Z3959,Z61,Z61⟩,Z1051,(R u101 Z1899 101),Z2879⟩,⟨⟨(R u65 Z427 65),Z4073,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1227,Z2223,(R (R Z3258 u123 123) u128 128)⟩,⟨Z701,Z1499,Z2435,Z3536⟩,⟨Z871,Z1609,Z2686,Z3786⟩⟩,⟨⟨⟨Z156,Z3988,Z156,Z156⟩,Z1113,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4109,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R (R Z1363 u25 25) u59 59),(R u124 Z2266 124),Z3328⟩,⟨(R u71 Z749 71),Z1525,(R Z2486 u128 128),Z3591⟩,⟨Z919,(R Z1658 u128 128),Z2748,Z3861⟩⟩,⟨⟨⟨Z285,Z4013,Z285,Z285⟩,(R u71 Z1167 71),Z2051,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z541,(R Z4138 u106 106),Z541,Z541⟩,Z1394,Z2325,Z3390⟩,⟨Z778,Z1556,(R (R Z2615 u49 49) u59 59),Z3654⟩,⟨Z961,(R Z1760 u106 106),Z2793,(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1014,Z1853,Z2841⟩,⟨⟨Z360,(R Z4041 u106 106),Z360,Z360⟩,Z1210,(R (R Z2194 u41 41) u59 59),Z3211⟩,⟨Z629,Z1461,Z2394,Z3491⟩,⟨(R (R Z833 u25 25) u49 49),Z1588,Z2663,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,(R u37 Z1906 37),Z2883⟩,⟨⟨Z443,(R Z4085 u106 106),Z443,Z443⟩,Z1231,Z2228,Z3267⟩,⟨(R u7 Z716 7),Z1503,Z2456,Z3563⟩,⟨Z878,Z1630,(R u124 Z2691 124),Z3792⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z497,(R Z4115 u106 106),Z497,Z497⟩,Z1368,Z2276,Z3339⟩,⟨Z761,Z1534,(R u121 Z2523 121),Z3614⟩,⟨Z926,(R u101 (R u65 Z1698 65) 101),Z2765,Z3880⟩⟩,⟨⟨⟨Z293,(R Z4019 u90 90),Z293,Z293⟩,(R u71 Z1174 71),Z2055,(R u121 Z3136 121)⟩,⟨⟨Z557,Z4143,Z557,Z557⟩,Z1399,Z2340,Z3427⟩,⟨Z791,Z1562,Z2626,Z3661⟩,⟨Z974,Z1787,Z2797,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R u37 (R Z1888 u5 5) 37),Z2850⟩,⟨⟨(R u71 Z368 71),Z4050,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2203,(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z647 u69 69),Z1474,Z2411,Z3509⟩,⟨(R u65 Z851 65),Z1592,Z2676,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3971 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1075 u69 69),(R u101 Z1932 101),Z2888⟩,⟨⟨Z453,Z4092,Z453,Z453⟩,(R u121 Z1276 121),Z2236,Z3278⟩,⟨Z728,Z1507,Z2460,Z3570⟩,⟨Z891,Z1634,Z2700,Z3826⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,(R u7 Z1139 7),Z2011,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z509,Z4125,Z509,Z509⟩,Z1375,(R u101 Z2307 101),Z3372⟩,⟨Z769,Z1541,Z2541,Z3618⟩,⟨Z940,Z1723,Z2781,Z3884⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4023 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,Z2059,(R u121 Z3143 121)⟩,⟨⟨Z571,Z4151,Z571,Z571⟩,Z1406,Z2358,Z3434⟩,⟨Z799,Z1566,(R Z2644 u123 123),Z3689⟩,⟨Z993,Z1813,Z2804,(R Z3922 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3953,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R u101 Z1892 101),Z2858⟩,⟨⟨(R u1 Z398 1),Z4063,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,(R Z2219 u123 123),Z3251⟩,⟨Z678,Z1495,Z2424,Z3515⟩,⟨Z864,Z1598,(R u124 Z2681 124),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1097,(R u101 Z1937 101),(R Z2909 u128 128)⟩,⟨⟨Z459,(R Z4105 u106 106),Z459,Z459⟩,(R Z1282 u90 90),(R u124 Z2255 124),Z3319⟩,⟨(R u71 Z742 71),Z1513,Z2472,Z3577⟩,⟨Z906,(R Z1654 u128 128),(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,Z1151,Z2030,(R u124 Z3098 124)⟩,⟨⟨Z529,(R Z4133 u106 106),Z529,Z529⟩,(R Z1390 u123 123),(R u101 Z2316 101),Z3384⟩,⟨Z774,(R Z1551 u90 90),(R Z2591 u122 122),Z3645⟩,⟨Z948,Z1737,Z2788,Z3896⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4027 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1195,(R Z2112 u106 106),Z3158⟩,⟨⟨Z595,Z4157,Z595,Z595⟩,(R u124 Z1427 124),Z2375,Z3443⟩,⟨Z804,Z1572,Z2648,Z3708⟩,⟨Z998,Z1830,Z2810,Z3928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
