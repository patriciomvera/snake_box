import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 102265050841116) (lf 548899) (lf 548899)) (lf 1417261) (lf 51132995624981) (lf 14020088513050138345532)) (node (node (lf 647215) (lf 14227767360) (lf 647215) (lf 647215)) (lf 103366039732372) (lf 53332555767837) (lf 3473689)) (node (node (lf 84628054144109948558278664) (lf 139652339056726) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738356260897) (lf 107598678076771388835266596) (lf 3260747)) (node (lf 123156108132508) (lf 876623) (lf 13503584176538449985582) (lf 3473789))) (node (node (node (lf 1409392645) (lf 524328) (lf 1409392645) (lf 1409392645)) (lf 8707709974640019669132) (lf 117112082825364) (lf 1148555359906676926)) (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 138001528610987) (lf 139103053717709) (lf 3522851)) (node (lf 981886983952629915) (lf 1613893) (lf 130857387475110) (lf 3490135)) (node (lf 1351717) (lf 5436448837) (lf 974931) (lf 11543085063))) (node (node (node (lf 73735) (lf 11543273516) (lf 73735) (lf 73735)) (lf 12819226791) (lf 53332287348821) (lf 3285391)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 68723570745373) (lf 140202833862871) (lf 3408183)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 9224444023324234498218) (lf 3375461)) (node (lf 6912548903) (lf 14832738445) (lf 8389566565) (lf 14362402902))) (node (node (node (lf 24740152582149) (lf 109963645616186) (lf 24740152582149) (lf 24740152582149)) (lf 483379) (lf 14967087323) (lf 3211535)) (node (node (lf 14295474325) (lf 16912449615) (lf 14295474325) (lf 14295474325)) (lf 69823350956091) (lf 6778806307) (lf 3522881)) (node (lf 14966579351) (lf 57729796874309) (lf 132507057823917) (lf 3285391)) (node (lf 10920940892388331929636) (lf 132505178546321) (lf 8523833403) (lf 524312)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 59926672416781) (lf 51132995510293) (lf 16980353213)) (node (node (lf 1695889) (lf 15435874368) (lf 1695889) (lf 1695889)) (lf 7986470935) (lf 51132995575837) (lf 3244315)) (node (node (lf 10330573015638421438472) (lf 138553498501216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1441187619047702560) (lf 129757741858980) (lf 3211601)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 3383707))) (node (node (node (lf 4630814725) (lf 647208) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 52232775720983) (lf 17114734817)) (node (node (lf 11879456909) (lf 1966147) (lf 11879456909) (lf 11879456909)) (lf 9224227824150619963546) (lf 9298167940976811344076) (lf 3457321)) (node (lf 85837127537679366701088780) (lf 55530236715013) (lf 57731273269289) (lf 3490139)) (node (lf 55528357437477) (lf 6241755205) (lf 1007667) (lf 524295))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 26941189365801) (lf 48934106505241) (lf 3457285)) (node (node (lf 1220629) (lf 14227767375) (lf 1220629) (lf 1220629)) (lf 12685107357) (lf 1843297) (lf 3522871)) (node (lf 6375596059) (lf 1630279) (lf 68726792478765) (lf 3539301)) (node (lf 127005338427555) (lf 909391) (lf 8523800663) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 117660227125306) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959840787) (lf 14967070931) (lf 3326223)) (node (node (lf 1677910035) (lf 117661971955796) (lf 1677910035) (lf 1677910035)) (lf 69823350956079) (lf 15772459235) (lf 3342661)) (node (lf 53328528793625) (lf 99135754527527676485861384) (lf 139104127590605) (lf 3359091)) (node (lf 1400875) (lf 5704933395) (lf 16980599003) (lf 647192)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 90673421238059478307602444) (lf 102762974726248130400632852) (lf 14093884496544902529118)) (node (node (lf 927837191354318982) (lf 13422362691) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396180759026647062) (lf 123709890977949) (lf 3391773)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 565315) (lf 1892455) (lf 3424597)) (node (lf 6644129827) (lf 1925325) (lf 16175177937) (lf 3506559))) (node (node (node (lf 13221568645) (lf 15033172008) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 103367511432038939215052822) (lf 1974497)) (node (node (lf 11879587985) (lf 17046683715) (lf 11879587985) (lf 11879587985)) (lf 35738222026781) (lf 69825498701911) (lf 3309867)) (node (lf 88521223397517) (lf 97926090784102505085681668) (lf 7449976939) (lf 3318163)) (node (lf 15369281699) (lf 7315496973) (lf 111830139851395718072385586) (lf 1597575))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 53332287234073) (lf 3547567)) (node (node (lf 46730922074117) (lf 15033172047) (lf 46730922074117) (lf 46730922074117)) (lf 12684992669) (lf 12986944728738600517712) (lf 3195197)) (node (lf 10805829787) (lf 127008023060679) (lf 13429720636300764741676) (lf 3457383)) (node (lf 22542605918217) (lf 1958095) (lf 974935) (lf 16912449543))) (node (node (node (lf 95118293049477) (lf 16107651130) (lf 95118293049477) (lf 95118293049477)) (lf 12550824099) (lf 53332555817045) (lf 3195157)) (node (node (lf 118208171532435) (lf 16107864148) (lf 118208171532435) (lf 118208171532435)) (lf 8523341883) (lf 15772442787) (lf 3375433)) (node (lf 53328528777233) (lf 110514207752328) (lf 9298240007368016167116) (lf 3252619)) (node (lf 58827831877675) (lf 14295916691) (lf 17114816699) (lf 15033171992)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 6936768500368374268044) (lf 117112149942421) (lf 14093884494345342271550)) (node (node (lf 5435957261) (lf 14362001475) (lf 5435957261) (lf 5435957261)) (lf 94902964506261946789871642) (lf 123709890928845) (lf 3391779)) (node (node (lf 102814874558611) (lf 139653412798566) (lf 102814874558611) (lf 102814874558611)) (lf 1614019) (lf 108203214782563297027211302) (lf 3359063)) (node (lf 15235063971) (lf 1925315) (lf 958547) (lf 10469212167))) (node (node (node (lf 13221666949) (lf 16912449576) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 122060220809366) (lf 3195139)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3457325)) (node (lf 6936696433977169445004) (lf 125908377215173) (lf 7449960491) (lf 3440993)) (node (lf 1026915284114751620) (lf 14832738501) (lf 1859795) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 139649520484396) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849709) (lf 6376087579) (lf 3178765)) (node (node (lf 117108525670547) (lf 15435874383) (lf 117108525670547) (lf 117108525670547)) (lf 1135011022429847708) (lf 15101321437) (lf 3408193)) (node (lf 10671579287) (lf 1646665) (lf 130307900350637) (lf 3309933)) (node (lf 26940786647049) (lf 53331750363153) (lf 8389615707) (lf 10469212184))) (node (node (node (lf 253969) (lf 1597504) (lf 253969) (lf 253969)) (lf 1548453) (lf 51133398294557) (lf 3326231)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866543) (lf 59930162274341) (lf 3539273)) (node (lf 53330676293657) (lf 630851) (lf 69826438324327) (lf 3375485)) (node (lf 102816082665643) (lf 8043744303020015894674) (lf 2072701) (lf 16912449560))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469507100) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055131661) (lf 46734814781461) (lf 14020088509751603462204)) (node (node (lf 9961593105864873607174) (lf 14362001472) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228276247) (lf 68725987057741) (lf 3490073)) (node (node (lf 10330573015638421454868) (lf 125359358771296) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 35738356162593) (lf 125909316706469) (lf 3293515)) (node (lf 123156108132496) (lf 745539) (lf 132507192090855) (lf 3506557))) (node (node (node (lf 2483134469) (lf 548904) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488437388) (lf 990909030104334484) (lf 2089213)) (node (node (lf 5436219409) (lf 15302418532) (lf 5436219409) (lf 5436219409)) (lf 7010609527555859234970) (lf 121510330736797) (lf 3375401)) (node (lf 1286173) (lf 55530505183301) (lf 1071983720075411622) (lf 3539287)) (node (lf 24741763391523) (lf 6241787981) (lf 974899) (lf 11543830572))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 16040452263) (lf 48934106603545) (lf 3326211)) (node (node (lf 10403094675) (lf 16107765832) (lf 10403094675) (lf 10403094675)) (lf 11658630518499585654812) (lf 140202699612375) (lf 3424567)) (node (lf 1302559) (lf 7822338331541218279556) (lf 1941613) (lf 3391845)) (node (lf 3154436131) (lf 663631) (lf 8389566549) (lf 15033171975))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 417827) (lf 14832853203) (lf 3244303)) (node (node (lf 14295408773) (lf 16913129596) (lf 14295408773) (lf 14295408773)) (lf 4362592303) (lf 6913024035) (lf 3547567)) (node (lf 14966841503) (lf 44535120437257) (lf 139104396091597) (lf 3309935)) (node (lf 10920940888539839889416) (lf 1728595) (lf 8255266875) (lf 548888)))) (node (node (node (node (lf 1597573) (lf 10469629980) (lf 1597573) (lf 1597573)) (lf 90671650296583557193433100) (lf 64327672045589) (lf 1139548160517701820)) (node (node (lf 1433759) (lf 1966144) (lf 1433759) (lf 1433759)) (lf 1396149972701069334) (lf 68725718556701) (lf 3277083)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 1441187619047604256) (lf 125909249589412) (lf 3342673)) (node (lf 6644080675) (lf 1695949) (lf 9372022478413690945710) (lf 3408255))) (node (node (node (lf 78582687194285503361908741) (lf 1695784) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 103367511432038939215151174) (lf 2072817)) (node (node (lf 10805715081) (lf 1966275) (lf 10805715081) (lf 10805715081)) (lf 9224218816401005428890) (lf 9298167940976811278492) (lf 3506473)) (node (lf 85837127663781805736280084) (lf 55531042086981) (lf 57731139051561) (lf 3277149)) (node (lf 55528088969221) (lf 7315497029) (lf 811091) (lf 1105984))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 53332287332425) (lf 3482023)) (node (node (lf 46730922074131) (lf 14228774996) (lf 46730922074131) (lf 46730922074131)) (lf 16980091067) (lf 53332690051161) (lf 3359035)) (node (lf 4228112407) (lf 56630687899719) (lf 68726792429645) (lf 3359079)) (node (lf 95668720124038) (lf 1712335) (lf 1040503) (lf 15436144742))) (node (node (node (lf 9887797121270329483268) (lf 123157785346106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532083) (lf 14967070875) (lf 3457297)) (node (node (lf 2080579607) (lf 123159530176596) (lf 2080579607) (lf 2080579607)) (lf 69823350956063) (lf 15369789603) (lf 3211591)) (node (lf 53330676293663) (lf 114912455614661) (lf 139104127590573) (lf 3391859)) (node (lf 32438747504683) (lf 6107619411) (lf 16980598971) (lf 1695768)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 95119232770189) (lf 102762974708232082422267924) (lf 14093884496544902529086)) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (lf 1396180759831953430) (lf 139103053766869) (lf 3440925)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 581699) (lf 108203214782563847118798918) (lf 3473749)) (node (lf 87650737709102135901454371) (lf 1794255) (lf 1085498367919390896) (lf 3539327))) (node (node (node (lf 10000375941) (lf 15301640232) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 103367511432038389123694614) (lf 139654890127584)) (node (node (lf 14027071633) (lf 17047249022) (lf 14027071633) (lf 14027071633)) (lf 68723839311931) (lf 69825498701855) (lf 3326251)) (node (lf 121508719730843) (lf 97926681079912863791333380) (lf 7315742819) (lf 3342687)) (node (lf 11611185285) (lf 14027432133) (lf 2056419) (lf 13422362631))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 12691792317210438565960) (lf 3383707)) (node (node (lf 10182728842672787832836) (lf 15034081376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16980091053) (lf 12986944728738600517664) (lf 3277117)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 132507057873125) (lf 3506535)) (node (lf 57727112241189) (lf 1712209) (lf 2056315) (lf 16912539772))) (node (node (node (lf 112711552966797) (lf 138550948364346) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 68725987057755) (lf 3277077)) (node (node (lf 86871553228934) (lf 138552693194836) (lf 86871553228934) (lf 86871553228934)) (lf 69823216705567) (lf 8634112179769926238370) (lf 3408201)) (node (lf 53330676293661) (lf 114362699792520) (lf 9298240007368015970476) (lf 3449251)) (node (lf 10994736874783114616866) (lf 14698602707) (lf 16846250171) (lf 15301640216)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 8707709976289488486564) (lf 121510330671253) (lf 17114718431)) (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 3424547)) (node (node (lf 120409073885339) (lf 16913399932) (lf 120409073885339) (lf 120409073885339)) (lf 1630403) (lf 130857387704518) (lf 3408215)) (node (lf 11476983971) (lf 1925339) (lf 958515) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 17046683688) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 118211594469526) (lf 3227907)) (node (node (lf 1812111379) (lf 117661166649416) (lf 1812111379) (lf 1812111379)) (lf 35738221912093) (lf 105785658228184424664121374) (lf 3522861)) (node (lf 8117414157133615939732) (lf 117111478853765) (lf 16040960235) (lf 3490145)) (node (lf 1368103) (lf 15906480325) (lf 1859763) (lf 14227767303))) (node (node (node (lf 40134926082057) (lf 12482773050) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833297) (lf 6107586587) (lf 3195149)) (node (node (lf 14295408787) (lf 15436734566) (lf 14295408787) (lf 14295408787)) (lf 1564735) (lf 1013431976714698912) (lf 3440961)) (node (lf 12819095707) (lf 44535120453701) (lf 139104127639725) (lf 3211631)) (node (lf 57727112224777) (lf 12396644407632502292552) (lf 8389615675) (lf 327704))) (node (node (node (lf 385041) (lf 13422362688) (lf 385041) (lf 385041)) (lf 1548437) (lf 68725718605853) (lf 3375385)) (node (node (lf 48929945346069) (lf 126458199326806) (lf 48929945346069) (lf 48929945346069)) (lf 140200551866527) (lf 107598678076773038304280644) (lf 3162443)) (node (lf 53330676293649) (lf 745549) (lf 69826438324271) (lf 3391869)) (node (lf 102815948431523) (lf 1744981) (lf 14020088513050675347548) (lf 17046683672))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 33538393350181) (lf 51133264076821) (lf 139105067049149)) (node (node (lf 1302673) (lf 15033172032) (lf 1302673) (lf 1302673)) (lf 3422871575) (lf 68725987057693) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 126458870415456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11806208975238779502624) (lf 130307497435301) (lf 3342667)) (node (lf 123156108116112) (lf 876611) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 4630618117) (lf 1597480) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 120960574849172) (lf 2089201)) (node (node (lf 82209907429036952849055752) (lf 15435874371) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9224227824150620029098) (lf 139103053717661) (lf 3408169)) (node (lf 33537319477269) (lf 55531042054213) (lf 57731273498697) (lf 3211609)) (node (lf 55528088969251) (lf 7315529805) (lf 1007715) (lf 12482723847))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 16040583343) (lf 53332287348809) (lf 3350935)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 3473719)) (node (lf 2080595991) (lf 8412634141899923931268) (lf 68726792478821) (lf 3424613)) (node (lf 6912532515) (lf 647239) (lf 7852564565) (lf 15033491552))) (node (node (node (lf 24740957888517) (lf 13893058618) (lf 24740957888517) (lf 24740957888517)) (lf 417811) (lf 16846135515) (lf 3260687)) (node (node (lf 954848892909928580) (lf 17046683727) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362592287) (lf 7181459491) (lf 3178821)) (node (lf 1318945) (lf 99135164195684672269221896) (lf 139104396091565) (lf 3342703)) (node (lf 10920940892388331929608) (lf 5839167571) (lf 17114833147) (lf 1597464)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 102762974726248130400632900) (lf 2089087)) (node (node (lf 1695903) (lf 16912449600) (lf 1695903) (lf 1695903)) (lf 1396180759832051750) (lf 105180088500219139439820828) (lf 3326235)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 1441187618913386528) (lf 1062975421309026468) (lf 3375445)) (node (lf 2886000675) (lf 1679555) (lf 16175194349) (lf 3441023))) (node (node (node (lf 10000343173) (lf 14227767336) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 103367511432038939215151126) (lf 2072801)) (node (node (lf 11879456905) (lf 16912449603) (lf 11879456905) (lf 11879456905)) (lf 1548349) (lf 1826911) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 46734412128261) (lf 1621353597059760200) (lf 3211615)) (node (lf 11611185315) (lf 5167947789) (lf 811059) (lf 1597447))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 53332287332377) (lf 3514795)) (node (node (lf 15944596496389) (lf 14362001487) (lf 15944596496389) (lf 15944596496389)) (lf 103916399599773) (lf 53332690051153) (lf 3391803)) (node (lf 6375596055) (lf 98530627489893313900199942) (lf 68726792429613) (lf 3408231)) (node (lf 126455515504774) (lf 1695943) (lf 7986798679) (lf 1966087))) (node (node (node (lf 9887797121271134814221) (lf 125356808634426) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1466531) (lf 9224371956933029675162) (lf 3490065)) (node (node (lf 5838675991) (lf 125358553464916) (lf 5838675991) (lf 5838675991)) (lf 4228341807) (lf 15772475619) (lf 3227975)) (node (lf 35736342732825) (lf 114362699792580) (lf 130307497500845) (lf 3424627)) (node (lf 58827026571307) (lf 14430150867) (lf 17114816747) (lf 14227767320)))) (node (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (lf 130303739125925) (lf 102762974726246480931749908) (lf 14093884496544902398014)) (node (node (lf 1140957193) (lf 14227767363) (lf 1140957193) (lf 1140957193)) (lf 1531963) (lf 121510733455517) (lf 3522845)) (node (node (lf 10404369013426501148690) (lf 16108011622) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 680003) (lf 108203214782563847118798886) (lf 3490133)) (node (lf 11208532131) (lf 1925327) (lf 974965) (lf 196615))) (node (node (node (lf 13221601413) (lf 15435874344) (lf 13221601413) (lf 13221601413)) (lf 11879702699) (lf 118211661586583) (lf 3162371)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 33539064438813) (lf 69825364451415) (lf 3375405)) (node (lf 88521223348365) (lf 117111747322053) (lf 7315742763) (lf 3375457)) (node (lf 15369347237) (lf 14832771277) (lf 2056403) (lf 13422878792))) (node (node (node (lf 40133852209157) (lf 16107536428) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 6376104027) (lf 3178761)) (node (node (lf 10182981046450943836164) (lf 15301640271) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16980091037) (lf 12986944728738332016672) (lf 3350935)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 132507057873069) (lf 3539303)) (node (lf 26940786663433) (lf 53331750395977) (lf 8523849851) (lf 17046683655))) (node (node (node (lf 918828891648401540) (lf 139650460008506) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466533) (lf 53332555816989) (lf 3211543)) (node (node (lf 117658348609670) (lf 139652204838996) (lf 117658348609670) (lf 117658348609670)) (lf 8523341871) (lf 1876069) (lf 3424585)) (node (lf 35736342700049) (lf 114362699776136) (lf 9298226494919463764140) (lf 3187075)) (node (lf 10994736881380318609451) (lf 14430134419) (lf 16846119099) (lf 15435874328)))) (node (node (node (node (lf 2483101701) (lf 11543085096) (lf 2483101701) (lf 2483101701)) (lf 8707655931444491223180) (lf 120960574963908) (lf 17114718399)) (node (node (lf 3288473609) (lf 15033172035) (lf 3288473609) (lf 3288473609)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 3457315)) (node (node (lf 120409073868947) (lf 17047617662) (lf 120409073868947) (lf 120409073868947)) (lf 1728707) (lf 130857387704486) (lf 3424599)) (node (lf 15235113123) (lf 1053962173398220994) (lf 1007735) (lf 327687))) (node (node (node (lf 7231862348606289805445) (lf 102266124582956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226795) (lf 122060220711062) (lf 3252619)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 68723839311917) (lf 105785658228184424395685918) (lf 3178801)) (node (lf 8117414157133615939724) (lf 125907571875973) (lf 16846282987) (lf 3514795)) (node (lf 2751782947) (lf 13758931085) (lf 1728691) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 131953275027600) (lf 8255135771) (lf 3326221)) (node (node (lf 10537312389) (lf 1966159) (lf 10537312389) (lf 10537312389)) (lf 4362592315) (lf 6913040483) (lf 3473729)) (node (lf 14966579355) (lf 40136939708425) (lf 139104396091621) (lf 3244399)) (node (lf 57727649128457) (lf 12396576851988690042896) (lf 8523833451) (lf 11543085080))) (node (node (node (lf 647185) (lf 647232) (lf 647185) (lf 647185)) (lf 1351829) (lf 53332555767885) (lf 3408153)) (node (node (lf 48930482233367) (lf 16107880534) (lf 48930482233367) (lf 48930482233367)) (lf 139650795946142) (lf 107598678076773038304280612) (lf 3195211)) (node (lf 123705863954589) (lf 876621) (lf 69826438291503) (lf 3416479)) (node (lf 129205167038635) (lf 48933972369429) (lf 14020088513050675347516) (lf 10469310492))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 26941055082509) (lf 48933972254741) (lf 16980484317)) (node (node (lf 1433745) (lf 15301640256) (lf 1433745) (lf 1433745)) (lf 4228177943) (lf 68725718556749) (lf 3195163)) (node (node (lf 10330573015638421454856) (lf 16107962464) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1441187619047702576) (lf 129757741859012) (lf 3178833)) (node (lf 1335331) (lf 876635) (lf 8855513644349823500462) (lf 3359103))) (node (node (node (lf 4630683653) (lf 13422362664) (lf 4630683653) (lf 4630683653)) (lf 3288719403) (lf 1761367) (lf 2089185)) (node (node (lf 10805715085) (lf 15436636262) (lf 10805715085) (lf 10805715085)) (lf 9224227824150620029082) (lf 139103053652125) (lf 3424553)) (node (lf 51131384569877) (lf 46734143692805) (lf 57731273498665) (lf 3359067)) (node (lf 24741763391493) (lf 5436448781) (lf 1007699) (lf 12483354682))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 1450033) (lf 53332287348761) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107373) (lf 9371954918371161129118) (lf 3506487)) (node (lf 4228112411) (lf 8412670172895966150788) (lf 59930565189677) (lf 3457381)) (node (lf 6912598055) (lf 778319) (lf 8523800679) (lf 15301927012))) (node (node (node (lf 42334217805837) (lf 116560715481146) (lf 42334217805837) (lf 42334217805837)) (lf 3959840803) (lf 14832853147) (lf 3293455)) (node (node (lf 1237015) (lf 17047347326) (lf 1237015) (lf 1237015)) (lf 8523358271) (lf 15504023779) (lf 3227973)) (node (lf 35736342749209) (lf 99135754527523827993837576) (lf 132507057627309) (lf 3482023)) (node (lf 10920940892388331913224) (lf 6107603027) (lf 16980599019) (lf 13422362648)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651596) (lf 102762089264516544363790356) (lf 69826975096895)) (node (node (lf 1695919) (lf 17046683712) (lf 1695919) (lf 1695919)) (lf 1396180759832051734) (lf 123709890978005) (lf 3375389)) (node (node (lf 32437539397651) (lf 16107995236) (lf 32437539397651) (lf 32437539397651)) (lf 1597507) (lf 129757741613220) (lf 3391829)) (node (lf 6644097059) (lf 1794253) (lf 16175194321) (lf 3473791))) (node (node (node (lf 11074084997) (lf 14362001448) (lf 11074084997) (lf 11074084997)) (lf 7449468971) (lf 103367511405016791359471638) (lf 16980517089)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 35738222026797) (lf 69825498701915) (lf 3195179)) (node (lf 88521223397525) (lf 55531042021381) (lf 1925227) (lf 3277151)) (node (lf 125905692565667) (lf 7315628109) (lf 679987) (lf 1105987))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 48933972287513) (lf 3522821)) (node (node (lf 46731190542357) (lf 14362992726) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021021) (lf 53332690018337) (lf 3440955)) (node (lf 6375858207) (lf 98531217821735768159698950) (lf 68726792233005) (lf 3424615)) (node (lf 26940786663461) (lf 1827023) (lf 974951) (lf 1966215))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 1466515) (lf 1810525) (lf 3358995)) (node (node (lf 84023517438318590189256710) (lf 126458065109076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228341791) (lf 15504007331) (lf 3342663)) (node (lf 53328528777241) (lf 936859236700815496) (lf 139104127393965) (lf 3539315)) (node (lf 32438613270563) (lf 14698586323) (lf 17114816731) (lf 14362001432)))) (node (node (node (node (lf 873787397950718084) (lf 16107405340) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739076749) (lf 102762974726248130400518164) (lf 14093884496544365527102)) (node (node (lf 3288473613) (lf 14228676692) (lf 3288473613) (lf 3288473613)) (lf 34638710399003) (lf 139103053766813) (lf 3359011)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 811075) (lf 108203214755541699262988326) (lf 3539285)) (node (lf 11476967587) (lf 1794243) (lf 1007733) (lf 1105944))) (node (node (node (lf 11074183301) (lf 1966120) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 122060220809414) (lf 3187075)) (node (node (lf 1204243) (lf 13893173320) (lf 1204243) (lf 1204243)) (lf 68723570860077) (lf 69825364418591) (lf 3391789)) (node (lf 121506840682637) (lf 125907840344261) (lf 7449960547) (lf 3408225)) (node (lf 15369281669) (lf 15906513101) (lf 2056371) (lf 1105999))) (node (node (node (lf 22541666230281) (lf 138550008840236) (lf 22541666230281) (lf 22541666230281)) (lf 11215841098488869093392) (lf 6376087635) (lf 3326217)) (node (node (lf 10537312403) (lf 15302516836) (lf 10537312403) (lf 10537312403)) (lf 139100905906333) (lf 12986944727638820388896) (lf 3375425)) (node (lf 14966595743) (lf 8486466157489704943750) (lf 139104127639781) (lf 3211625)) (node (lf 57727649128487) (lf 53331750395921) (lf 8389615723) (lf 17046757502))) (node (node (node (lf 139271) (lf 548928) (lf 139271) (lf 139271)) (lf 1466517) (lf 68725718605909) (lf 3277079)) (node (node (lf 18143619768341) (lf 123159664394326) (lf 18143619768341) (lf 18143619768341)) (lf 8523341855) (lf 59930430971973) (lf 3457353)) (node (lf 53328528744465) (lf 647245) (lf 1957999) (lf 3219847)) (node (lf 10994736881380318601250) (lf 14698569875) (lf 9372081034554964132026) (lf 1966104)))) (node (node (node (node (lf 4630585349) (lf 12482723880) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488486540) (lf 120960574963860) (lf 17114587327)) (node (node (lf 5435957257) (lf 15033983072) (lf 5435957257) (lf 5435957257)) (lf 94905178124557991190806554) (lf 123709890863261) (lf 3506467)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 1859779) (lf 127008761233574) (lf 3473751)) (node (lf 8338730055520019054755) (lf 1679437) (lf 974947) (lf 1105960))) (node (node (node (lf 1105927) (lf 11543248940) (lf 1105927) (lf 1105927)) (lf 16040452267) (lf 999917328870719638) (lf 3260675)) (node (node (lf 82814444134824463330082835) (lf 125357748158536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723839311901) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 8117414155484147122316) (lf 125908377247941) (lf 16040943787) (lf 3539297)) (node (lf 3154452519) (lf 15906611405) (lf 137454121795762) (lf 14362001415))) (node (node (node (lf 79174032212100) (lf 13087752250) (lf 79174032212100) (lf 79174032212100)) (lf 1466419) (lf 104576584825608357357961242) (lf 3162383)) (node (node (lf 117108525670533) (lf 1966287) (lf 117108525670533) (lf 117108525670533)) (lf 35738356244511) (lf 7181475939) (lf 3506497)) (node (lf 12819095703) (lf 44535120453641) (lf 132507057823949) (lf 3260783)) (node (lf 10920688686960707141640) (lf 132505178579145) (lf 8523833435) (lf 12482723864))) (node (node (node (lf 647199) (lf 1695808) (lf 647199) (lf 647199)) (lf 12684927125) (lf 68725987057749) (lf 3424537)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738356260913) (lf 107598678058756990325784612) (lf 3244363)) (node (lf 123705863938193) (lf 745551) (lf 13503516619794991923246) (lf 3441021)) (node (lf 1053937981860438178) (lf 51132995625029) (lf 14020088513050675216444) (lf 94568469331996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a490c3390839 0xa32207c40f0b32 0x105e0e085150b5a 0x21b443383250819) (w 0x5f4048492390c2 0x17bc1ce417d82fe 0x1dd435e417f8bda 0x1afc14746bd8cbe)) (q (w 0x249e08d82aa924b 0xe2431d87710dfd 0x32414049298006 0x24b63be870e9257) (w 0x1b82497c0e7051d 0x1d9c3a346e18ca2 0x18ee31e863a9263 0x1ddc330463d8006))) (q (q (w 0x24ce00180830c72 0x1afa49ac7730db5 0x24e636b89378f12 0x704182893b851a) (w 0x1d2a49ec5cf049e 0x1df43bd474b8f12 0x17fc4a0c6d9127f 0x250418449438612)) (q (w 0x251e0bc8942928b 0xc22326c64d0e29 0x1584284494982f2 0x15840da85089297) (w 0x253e24284d2929b 0x191604186450cd1 0x1bc11146698dde 0x254e070828092a3)))) (q (q (q (w 0x17432f87750ca9 0x1da42d849558106 0x256624585fe92af 0x17fc3b487890ef1) (w 0x1df433e47698b62 0x25761f6843692b7 0xc2a4afc7890dad 0xfbc2df496182f2)) (q (w 0x25963b9871c92c7 0x1dcc36149678f1a 0x14724b4c78d0d87 0x15dc460896b89ce) (w 0xa3430981bb0382 0x165c2ca86bf0f0e 0x6dc00b48c18b36 0x12c4269496d8362))) (q (q (w 0x56406280f292df 0x25c631588c282b3 0x3b425684391175 0xb9c147861501ce) (w 0x1afc2cd85970b2a 0x17ac2df49738f0e 0x25de3c4878692eb 0x1d3a364c6510d91)) (q (w 0x257c3c3474f8ee6 0x5c1a0850a8f0f 0x257e2dd826f04da 0xafc14080e11011) (w 0x18c445e4979855a 0x1b5c18481791186 0x1f9c17388c10ca6 0x257c43d8979104e))))) (q (q (q (q (w 0x224c3da85c1117e 0x25c446285c31172 0x257e29d851a9183 0x230a4bcc3ed0875) (w 0x2304463897b8c4a 0x1dec3be87369183 0x1b5c183477b89a6 0x93c4b982e70ca6)) (q (w 0x2114413887b057a 0x23044b683f1036a 0x224c3da85c1117e 0x25c446285c31172) (w 0x194e3f3897b118e 0xc3239dc73d0e75 0x126c20f48c19282 0x25ce24e841e92db))) (q (q (w 0x12aa4bdc3210841 0x1ddc37e497d8736 0x20c1c4866112ff 0x1afc3c4867a9303) (w 0x260e275850a8d7f 0x1cd24c2c9370d45 0xb7449e498792ee 0x217c3d380169313)) (q (w 0x1d163b987449317 0x5a4c6c3f1018d 0x1ddc3574897912e 0x263e06d898c8d5f) (w 0x1a1a35bc77d0d6d 0x264633a86878eee 0x1ce24c9c3e50825 0xecc1a346478c8e)))) (q (q (q (w 0x1d0a1d9c37306e2 0x1d9c35c47438efa 0x1a5632886948d73 0xdca4cac717025a) (w 0x2421b9c3cb079a 0x1e0a4cbc23902aa 0xc6c1b849998e7a 0xce4285499b8632)) (q (w 0x267e3b38780933b 0x17f24d0c5a70bfd 0x10ea4d1c5d50a9a 0x150c2c949a586a2) (w 0x1a463be8690934f 0x26a60da856b0a11 0xb4c4d5c1ad0501 0x26be2738506935b))) (q (q (w 0x86a4d8c23d0121 0x25dc3bc49b383f6 0xa5e14b8110936b 0x26c24dbc5b9083d) (w 0x26c615382ab02aa 0x107a4dcc4b10c29 0x26f625289bb87da 0x223a4dfc1fb0555)) (q (w 0xbec04849c185e2 0xaf442742f985f2 0xabc43949c39212 0x271e16382a6938b) (w 0x14224e4c6fd0711 0xd4421f49cb89d6 0x273e29a8500939b 0x17fa4e8c3390a0d)))))) (q (q (q (q (q (w 0xf8c21c49d38b52 0x172c178828e93ab 0x1c463b9871093af 0x18bc47549d98efe) (w 0x16a430a462f91e2 0x178414d49db8b46 0x18642ce861693bb 0x18661f2842c8c2f)) (q (w 0x277e0ae846b098d 0x26e04e809b0615 0x6060c080850309 0xd444d285b90a3d) (w 0x27862ea85fc830b 0x11ae153846b0c41 0x18de31b86fb0711 0xccc37d87750dc9))) (q (q (w 0x278e49b87788df7 0x26724f2c2e7060d 0x2c404849e789ce 0x1c663c4871893d3) (w 0x206a4f5c49b0849 0x27b6312880305ce 0x27be0bc88c10bf9 0x27c60e0852903c5)) (q (w 0x27ce29381c103c1 0x17f24d1c5c11345 0x11414849f58b4a 0x70414649f78086) (w 0xd4428f49f98b9e 0x24d433f49fb89ce 0x27fe39e868293fb 0xbb60df82ed0519)))) (q (q (q (w 0x1c02500c0730445 0x1cac320c3890c82 0x1cae15783068e03 0x422501c1a703cd) (w 0x281e2278a0580b6 0x2812504c321081d 0xc942074a0582de 0x5e40814a0b8896)) (q (w 0x137427d4a0d889a 0x1c3e4ad870e941f 0x1d9c340495b8212 0x5b41844a118d52) (w 0x1bfe37f83889427 0x2472509c2b11425 0x17962f28a158c56 0xc2c49ac9350d4d))) (q (q (w 0x79250cc1e7142f 0xb740e089f9130a 0x33c5024a1b84c2 0x287e0da8280943b) (w 0x79a353c7730d4d 0x16cc2844a21926a 0x192e32586a89447 0x1aa636d86c313f1)) (q (w 0x1a12330c6610105 0x1dcc33f46518ca2 0x1a0e4cc86828cff 0x1d1a342c4511409) (w 0x20a3a3c5fb133e 0x174414746bd8d7a 0x2764208499f81da 0x28162d7841093b3))))) (q (q (q (q (w 0x24ca507c325141d 0x1042512c0eb01d2 0x24e44cf4a278b4e 0xb7413083051453) (w 0x170c23f84109457 0x28be39c84d6945b 0x1084518c5bd0501 0x41c4fe830c9467)) (q (w 0x9ac1638280946b 0x267c49c8308946f 0x274e2cd89d29473 0x17fa382c7050711) (w 0x28f62ed8a3b890a 0x246251fc5d11201 0xf042544a418b9e 0x290e09d813908c6))) (q (q (w 0x191e26986470e39 0x146a38ec4ef0b7d 0x1dc43734a458b0a 0x1dd431a80028dcf) (w 0x291e2ea86148c6b 0x7fa524c77f0bf5 0x13a42c54a4b8a7e 0x12b421c458b89ce)) (q (w 0x217c0bf4a4d81ce 0x139c522417f8be2 0x2916073843890bf 0x12a2527c4e70a35) (w 0x15344874a518736 0x29561f2842e94a7 0x103252bc5a10821 0x296e2ff8a598b4e)))) (q (q (q (w 0x1c5638a89990c05 0x10da4ccc32106d9 0x184a231c46308c2 0xd244cc4a5d8aee) (w 0x297e1f284109333 0x29862d5840309fd 0x4e21a3c319068d 0x12c44344a6380de)) (q (w 0xa9a532c86b10ea 0x12a2533c46508ce 0x16dc1514a69877e 0x1d8433242a38552) (w 0x199637d83888553 0xa3237dc3510879 0x17542ff4a6b8376 0x24963c4892494db))) (q (q (w 0xd6e268835b0855 0xc94537ca610819 0x12dc25a898094e3 0x12de2b0850e896b) (w 0x29ce2f981fd0549 0x87a4ecc9d90bfd 0x147253ac3bf0782 0x1d6a53bc4390b72)) (q (w 0xe242bf86fd0eee 0xc31d86888dfb 0x17cc152463b8226 0x29ee0fd82a494f3) (w 0x96612d82590121 0x265a12dc78912ad 0x1e2436549578162 0x265e0e081e28d97))))))) (q (q (q (q (q (q (w 0xa53ec32506cd 0x25fc39646398c72 0x20a4bfc4b90712 0x3b421642a98552) (w 0x146a540c3e514ff 0x289c2ff4a8386a2 0x2a1e26e8514950b 0x277a0acc04b02b1)) (q (w 0x8fc52549df879e 0xd5618d83549497 0xd5a1a9c31b06a5 0xf3c26243578636) (w 0x13ce18f84f2898b 0xd122c4c3d10b11 0xc741fc43458632 0x131e1e784c687f3))) (q (q (w 0x161a0e5c04d0395 0x1340e6458787a2 0x3d602580f4839b 0x17a079c04b01e5) (w 0xc641a1405f8092 0x162e1e8858a8687 0x12f2077c04301dd 0xf0c1ed44bd878e)) (q (w 0xd36023834c87b7 0x1721a7c047069d 0xc44198405d8082 0x12ee1e384ba8663) (w 0x12fa25cc3c70971 0xf242bf44bf878e 0xcce18883328aff 0x16021eec3c307b9)))) (q (q (q (w 0x9844eb45818792 0x26b613689ac93af 0x2a02530c59914c1 0x1044aa4a818886) (w 0xece4cd83b292ab 0x11aa4c4c2af1311 0x112c50e446b8bea 0x1bf61e486fc9337)) (q (w 0xd6a50ec0431449 0x188c50a435b888a 0x190e3218002888b 0xaa001c63f0005) (w 0x193c015463f8c92 0x192633180828057 0x20a327c65f0105 0x19b405240838cce))) (q (q (w 0x29633580a48cbf 0x64a05fc66f017d 0x1a740c946638d32 0x19ae34d81928ccf) (w 0x64a336c6970325 0x1a840c9466f8d3e 0xe2638183888327 0x117a34bc72908bd)) (q (w 0x1dac2d8445f8e4e 0x1a6e3b685b08d33 0x2fa2d8c76f0b61 0x1e2433640bf8f12) (w 0x117e3c4845e8cdb 0x1d4234ec7670ded 0x1d9c31f469f8ece 0x2963b380a48c7f))))) (q (q (q (q (w 0x1c82333c7670ccd 0x1cf432f46a18e7a 0x1a5e39e86968cbf 0x198a366c77d0d99) (w 0x1df434c46638efa 0x1bd63b986f48d33 0x1a6a335c7730cd5 0x1b8c35d469b8ee6)) (q (w 0x1ab637186ac8d77 0x64a015c6e30055 0x1dd432741938dc6 0x196e3bb865a8c9f) (w 0x1b42338c7770ce1 0x1ddc31c46d18eee 0x1b8e3bb89c88c73 0x1d7a376c7710dd9))) (q (q (w 0x1d8400146f78ec2 0x20e39880828007 0x195a1c4c7310711 0x1b5432e46578daa) (w 0x19e636a86788cbb 0x1aca346c6d50d19 0x1b5432146b38daa 0xc7e18f80168c87)) (q (w 0x5a18cc319002d 0xc7400b438d871a 0xe661cc8016863b 0x5a187c30f002d) (w 0xe5c00b431b8636 0x1b563d68016872f 0x5a381c893002d 0x209400b47219086)))) (q (q (q (w 0x1ca645980168e4f 0x5a398c8a3002d 0x229c00b473d900e 0x1d7e44d80168ea3) (w 0x5a3b0c879002d 0x22bc00b47678fca 0x1db644f80168ed7 0xe7200bc8ab002d)) (q (w 0x2c1ce40138026 0x5600a839c8017 0xd321cec7b10739 0xc4c1a7434d8626) (w 0xd361e2834c869f 0xd521a7c3c5069d 0xf341a94355879a 0xd5e1e6835686a7))) (q (q (w 0xc6a187c7af061d 0xfc36a431b809e 0xe763dc839c807f 0x1c8236ac7b50e05) (w 0x1e7c39347038f46 0x1c9e3eb87288e43 0x1cf2394c7c70e61 0x1f2c3a847318f36)) (q (w 0x1d463e0875e8e7b 0x1d823afc7bd112d 0x1e5c3b347618f56 0x1dae3e9876a8ecf) (w 0x5a3b6c7c50ed9 0x174454040178f9e 0x1dc613089888edf 0x7ec0fe80130ec1)))))) (q (q (q (q (q (w 0x21fc0fe800b10fe 0x155400a87288ee7 0xc6421147758ac2 0x1df6009875e8eef) (w 0xaaa3c4c11d072d 0x17d41cb878904e6 0x1eb62da84208f3f 0x1e7c3d7c2710555)) (q (w 0x26323cfc4670bea 0x1e2415347b184e6 0x9c41cb47898bea 0x13a42df47b984e6) (w 0x1f062fa846c8f7b 0x46400985f3054d 0x1f1e1398a670946 0x1f2e1398a730025))) (q (q (w 0x1f4e0fd8a790029 0x254226dc61f09b5 0x1f0c49947e5859a 0x107a403c89d11a2) (w 0x208c49948258b6a 0xf6431748439052 0xa6a43cc0630cbe 0x7ac449c28d0b3a)) (q (w 0x287244bc261037e 0x4240838879019a 0x21e6464889500b6 0x23d444dc5cb0519) (w 0xd4428f86230376 0x13bc44b88791172 0x1b2c33f88ef11d2 0x1b7c49e8a2b126e)))) (q (q (q (w 0x5b412786d70db6 0x61c44082dd1426 0xad43f682610ebe 0x68c0ef489f901a) (w 0x228e02d8879037a 0x39c31189d711e9 0xfd445188b9134a 0x1a9c47788e9112e)) (q (w 0x28ac49b86cb0cfe 0x1b5c36d86df127a 0xb74509816d049e 0x227c44082b504c2) (w 0x212c406882d0fda 0x228e0d481e6913f 0x612317c4510c5d 0xa34453c0e70376))) (q (q (w 0x23d4455c5cb13ae 0x23a431788b90c46 0x24f4515893711de 0x284c0b6824f0dae) (w 0xad615a826105ba 0x20b43f6889f1102 0x197a317c84b101a 0x23ca32fc06307b2)) (q (w 0x1fda317c8670c5e 0x167c331489f8c56 0x6f40d181ef051a 0x225c1308a1d0cc7) (w 0x224445a884510c2 0x424029805b00ae 0x24dc365867f0206 0xc2436b86d90db6))))) (q (q (q (q (w 0xc344fe8108915f 0x20f4430824f00b6 0x5b4457c8af05ba 0x227c3fc48b3819e) (w 0x1c124a8c8b3127b 0x169c2f184110912 0xa6414d845d0b2e 0x9843218a1d03d6)) (q (w 0x20ea0f5c0e9019e 0x7ac0f789dd0c46 0x40c084805500b2 0x1b6c365892d0cfe) (w 0x33c0b686d70db2 0x20e413082dd1426 0x1e7441188270fb6 0x254440e881f1052))) (q (q (w 0xac415d883c80ab 0xd0a02ac05500b3 0xa6628585090776 0x20641a1c62b102d) (w 0x287202ac05508bb 0x135c20783c30622 0x201a2f1c0cf0902 0x3a42f189518c5a)) (q (w 0x167c33545e381d6 0x6f40d181ef051a 0x24dc13088970bc6 0x1b6449686d70d96) (w 0x14c08186df0e76 0x1b6c33f810900ae 0x5b4067824f061a 0xa342e584448bc7)))) (q (q (q (w 0x7b42a3820c9313 0x11e419986ff0352 0x16bc20884130912 0x6fc37289890b36) (w 0xd6450e863d0c6a 0x2174074824f019e 0x6f44c441ed90c6 0x24dc2f181ed04c6)) (q (w 0x1b6449686b70dae 0x42402b80530082 0xc3436d867f0206 0x7b6067816d049e) (w 0x21cc0f582610cc5 0x24dc0f688ad11c2 0x1b6449686d70d96 0x15c02980410206))) (q (q (w 0xc3436d867f0212 0x7b60b680cf049e 0xb9c439862310e9 0x16220f6c1ed05ba) (w 0x188c28d85090a76 0xc741d981950392 0xd440c285b907ea 0x144073862b134a)) (q (w 0x424081884d10a6 0x24dc33f899f13f2 0xb7450986d70db6 0x7b442b883d04c2) (w 0x72649e80cf02da 0x120423cc62d1061 0x18e0318489825a 0x224a244c0650911)))))))) (q (q (q (q (q (q (q (w 0x7ac4aa81ef0386 0x42407580630912 0x1a44496867f0206 0x1b6436d89370d96) (w 0x284c067816d0dae 0x1f6c41c826105ba 0x207c414879d1046 0x18e1ac81c9103a)) (q (w 0x205431188ab1035 0x24dc4cf89f9101e 0x98416e83070dae 0x1f643fe8819049e) (w 0x15403187ff1002 0x1ffc157880080ab 0x25c4462405980b2 0x6142e58a6a80c7))) (q (q (w 0x188c47b89051216 0x25420e1c0e70c5a 0x15c14e810f021a 0x3fc2ce81bd00a6) (w 0x33c0e1828f0516 0x110c44b8261089a 0x189c455891e821b 0x23fc4848917021f)) (q (w 0x9842268443021a 0x113c16e877100c6 0x19fc36b86cb126e 0x93c0b6830d0db6) (w 0x21cc316886a80c7 0x70e2268063021b 0x1fbc31188ab0ff5 0x1fc422584410fce)))) (q (q (q (w 0x24dc4fc87f50c5a 0x98416e83070dae 0x93c0e187f90fbe 0x1134316884e8387) (w 0x70e0e188570fba 0x1f6c41c844d08f1 0x18b440841c98386 0x7243ec8819089a)) (q (w 0x156317805900aa 0x7261e28669069d 0x7ae0de81a303c5 0x222a1a7c67f145d) (w 0x1a8421743c58c56 0xf1444644798d8e 0x151e0de8a1c8913 0x44a02ac0550911))) (q (q (w 0x116431d45898d12 0x277414e861503de 0x18d613085cb0bc2 0x151a331c59514ad) (w 0x543be4547837e 0x23cc31588f08efb 0x39c25689d49053 0x120450684d30822)) (q (w 0x22ec32988bd089a 0x226a449c16d019e 0x2274468890b0a8e 0x151c331828c92a3) (w 0x135c20783c30622 0x14c02b89510902 0x198e06781090206 0x23dc48288ab1215))))) (q (q (q (q (w 0x188c4498663089a 0x1cec36c892d0c5a 0x24dc4cf89f90dbe 0x19fc50382610dae) (w 0x5b416e8a130db6 0x16542094893819e 0x2694190828d07c6 0x15c07383710a8e)) (q (w 0x424081805100a6 0x43c48448ab86a2 0x245c46288ab089a 0x22b4470810f91fe) (w 0x267c4fc8a071126 0x1b6c49b892d0cfe 0x5b450986d70db2 0x117416e8261019e))) (q (q (w 0x54009898a88bb 0xdbe1a8836e92a3 0x21cc4b8c62b10e1 0x20a449e845d1313) (w 0x19fc39d866288bb 0x1b6c36f8937125a 0x5b450986d70db2 0xa32331c2dd04c2)) (q (w 0x172c13089d70a8e 0x18c2f1482985e2 0x1e9c3cd879705ba 0x18bc02a80590f46) (w 0x178e127872a80ab 0x1b62317c1a11255 0xabc183829d0d9a 0x178c42a472b849e)))) (q (q (q (w 0x1a2c37b857e8f2f 0x277422c81f10226 0x178409182af0e56 0xa3c45388688def) (w 0x10da3cdc99f051a 0xd4428d87a38b72 0x44c4c880ee914f 0x53425884af017a)) (q (w 0x17844eb86150e56 0x1fc431187fb0b96 0x1b5c49b89770c5a 0x4c00a87029257) (w 0x3a407586f69323 0x17844eb86130c2a 0x225c13089f90b96 0x247442a82dd055e))) (q (q (w 0x1b5c49b86cb12ee 0xb74311862b0f2e 0x1f7449585e28def 0x48c13082dd0dee) (w 0x15602a86f792e2 0x23ac40880631165 0xad443c492b80b2 0xad6127880d1172)) (q (w 0x22ca43cc8050c69 0x1b7c49582b5089a 0x24dc44b86db0cfe 0x178c36b86cb00b2) (w 0x23ba15ac16d05ba 0x224c15a88e9030a 0x3a407581bb10f2 0x27dc14681ef01ce)))))) (q (q (q (q (q (w 0x1642e589dd13ae 0x27e44cf89770d96 0x18b43cb86d7126e 0xad616e82610c56) (w 0xad440d889311e9 0x70c33142b58c46 0x16415a87ff1096 0x18ac3fb86230c5a)) (q (w 0x22ba02ac0550032 0x33c0e181ed83da 0x20f443387df02da 0x15602c80551002) (w 0x1520e1c62b10a9 0x29dc48240558dee 0x29f215ac62d11ee 0x230c1a4805b0a56))) (q (q (w 0x24544878185087a 0x198e226856b11fa 0x182c2da843911f9 0x15dc25682b50cc6) (w 0x25dc37a86130c2a 0xad631586d70db6 0x1a04331c69d06cd 0x230c37bc109064e)) (q (w 0x24542a3818501a2 0x72446e88a911fa 0xc2c12a81d703aa 0xad44838179089a) (w 0x3ac0dd81bf11e2 0x275c14689f701ce 0x18ac31685cb0bc2 0xb7413089f9133e)))) (q (q (q (w 0xad63158623123a 0x44c05d80e90205 0x4ec0ac84388177 0x5c3cbc0d707ea) (w 0xa7c29c81f3030e 0xaa4358868b0176 0x93447e87cd0106 0x12cc257830b04aa)) (q (w 0x241c0bc844d0962 0x184c30a83c9095a 0x98409185cb0bc2 0x1e34478891d05ba) (w 0x1b0c36689ff0dae 0x21e636086c7126e 0xad2449c0e713ad 0x18b416b820110f2))) (q (q (w 0x50215ac62b0c46 0x225e038887981ba 0xad644f82d7056a 0x25c216bc5b90a35) (w 0x15602a845d056a 0x7cc0c387970ed5 0x1a2c05d829f0a72 0x93404182a90d62)) (q (w 0x12bc18588ff04aa 0x5e422684b10966 0x9843fc88e10fa2 0x27fc36086cd0246) (w 0x184c49b86d70d8e 0xb742f08615095a 0x2ee361878d0b96 0x242415ac6311235))))) (q (q (q (q (w 0x246a05dc0bb08bb 0x22ce48f87978c4a 0x1a7434040bb8176 0x72406886f69257) (w 0x267c12a81d71052 0x6fc4eb80eb13f2 0x98416e85cb051a 0x29da37bc44f00b6)) (q (w 0x184c30a8577095a 0x1bdc18586d712ee 0x275c07385e102f2 0xb742e5828d0376) (w 0x231422e86f784c2 0xa3407381bb030a 0x22b43e885cb13ae 0x245c4cf88ff11c2))) (q (q (w 0x22cc16e826113f2 0xb4410087f90176 0x43a05dc2d1112e 0x19fc4cf89f9140e) (w 0x1b6436d8937125a 0x5b40678a130dae 0x238445680bb1032 0x2ee16e82610ff2)) (q (w 0x14e404187630afd 0x1784309829f045e 0x8be2958366821f 0x20a205dc0bb11e5) (w 0xb5a03cc63500f2 0x117621e843b0c36 0x6ec02889fb0765 0x1174073828b020e)))) (q (q (q (w 0x32c0688079123e 0x1f4447983511156 0x245c47f88e1115a 0x146130899f13f2) (w 0x14446286f71165 0x1f444798179089a 0x1b2c15788e1115a 0x19fc36c892d12ee)) (q (w 0x245c4cf88ff0db6 0x178c36b893713f2 0x1cca028c2dd04c2 0x116408984b90d1a) (w 0x1cac30a80e901d6 0x247c2e585e113ae 0x25dc02889090c4e 0x178c36b8937133e))) (q (q (w 0x1e2028c2dd04c2 0x6445989d701d2 0x238445687d100a2 0x24dc4bb86cb055e) (w 0x1fe416e85e30dae 0x18c0f640198246 0x6440c816d019e 0x21cc05d8857055e)) (q (w 0x6602a88f30ff2 0x54009800b0ec1 0x1561f4841080a3 0x2642031c0130e51) (w 0x3a405f40798016 0x641e240bb87d2 0x15c0bb8108817f 0x12bc259898083db))))))) (q (q (q (q (q (q (w 0xf16089829e8767 0xaa4358868b03e6 0x2c4a8445d8106 0x18d626e85168c37) (w 0x149c31a46f78382 0x223231ac5cf0382 0x26e200cc019017e 0xf541d940bf8b92)) (q (w 0x11f4382472b87b2 0x139c284476388e2 0x22ae2f080be912f 0x113406784810821) (w 0x2646496840e92a3 0x283421687190cf5 0x20424dcc3e5089a 0x13f24e4c17902da))) (q (q (w 0xb8405f49f78352 0x24b450549fb8bc2 0x33c240899b0cfa 0xba417586489337) (w 0x10c0208104942b 0x14643f8050944b 0x1a40f886370cb1 0x284a517c211041a)) (q (w 0x2c3be4a5785c2 0x179c2ab860a8efb 0x22c042825c94d7 0x22e19b8506810b) (w 0x1042179c2f30c29 0x26e219bc3e708e2 0x26e62e580ed0962 0x29ce4eb86bf1419)))) (q (q (q (w 0x20da53bc5770a39 0x29f641c8a798c56 0x298412d40198032 0xbca540c1a509c2) (w 0x96a179c5e10966 0x1842544c315062e 0x117a545c3c9078e 0x117e1f38471095e)) (q (w 0x2a361f384550821 0x2a3e0b3814d0205 0x2a4612a81750615 0xb7e0b382df0611) (w 0x2a4e18a83110825 0x104a54ac9f9021d 0x13521d4c4110752 0x16fa1e1c3c3078e))) (q (q (w 0x243a54bc31d063e 0xb543ff456b8ad6 0xe842074a9985a6 0x1040834a9b8746) (w 0x11c42694a9d8086 0x2a261308a88953f 0x1d9a550c2e10bc5 0x792551c0d701ba)) (q (w 0x5200ec1e1003a 0xc22500c1ad1402 0x422552c2b102e6 0x262a553c05702ea) (w 0x13f2554c0d701ba 0xbd43304aab834a 0x15744284aad85ee 0x15942b54aaf90aa))))) (q (q (q (q (w 0x5400580628ad7 0x18e48788d70ac6 0x540058013002d 0x15742b4856391be) (w 0x15942b785628ad3 0x18e2b480628ac7 0x18522b2c8cb0ef9 0x4c3b54569895a)) (q (w 0x1df647180150016 0x24a2558c2690c79 0xbbc1474ab38196 0x79c0c481e485df) (w 0x14c0d581e68313 0x2ade275831e956b 0x2ae61468547051d 0x2aee0d181bd03c1))) (q (q (w 0x18f4501c0531405 0xfcc2df4abb9576 0x1e844208980957b 0x2a4c4c047a1908e) (w 0x13845554847944a 0xc54188840c944b 0x96c0c8829e9557 0x35c06e876c8323)) (q (w 0x51414e4abf9022 0x1236380848c828b 0x41a380c53f0c41 0x244a560c16901d6) (w 0x2b0e48789030c52 0x2b1640882d1109d 0x2b1e40b82d110a9 0x2b2612a81750619)))) (q (q (q (w 0x2b2e3e1889d1301 0x2b363e688a91301 0x2b3e3ea88b11301 0x1d62568c57b0c25) (w 0x27e22a8c5510712 0x2ac414d475984c2 0x93417483069563 0x1e64402898095a7)) (q (w 0x1bfc270863c95ab 0x98407582ee95af 0xbb613082ec85df 0x1bf21e2c5390789) (w 0xae44ac4ad9845a 0xfa434c4adb8bb6 0x62c0f1426984d2 0x37406b875e95bb))) (q (q (w 0x2b86273894c95bf 0x2b8e40a80d70e79 0x2b2a4f7c24f13dd 0x1c442064acb91a2) (w 0x1c442074ae58efe 0x9bc2df4ae78efe 0x170c23f894695d3 0x2bae2268a2c928f)) (q (w 0x267a576c6f50efd 0xbc413088ab12d2 0x2bc629b825a95df 0x17ea52fc44314bd) (w 0x170c226847f15ce 0xb4406b828095cf 0x264e221899295e7 0x2b8e40a80dd15c5)))))) (q (q (q (q (q (w 0xf8c52180c91459 0x17e421e843702b2 0x1a843634a438992 0x11e623c829095eb) (w 0xf9c23b8ae50bfd 0x5b45034ae58b86 0x1a343824af7819e 0xa6c14e85350226)) (q (w 0x253257cc29d017a 0x16ac2064afb89d6 0x2bf6192852b09f6 0x72a25bc1b5096d) (w 0x147c28d82438486 0x2c062a689f695ff 0x1c1454081ab0c85 0x16bc2d083e914c2))) (q (q (w 0x2b94206854b0a8a 0xc942958a0b15fa 0x1dfc3a287110ef2 0x112c23f85c30bfe) (w 0x2c0e0d081de9503 0x18462e484b10c21 0x153449887810bf9 0x19fc39c49319602)) (q (w 0x2c1e4608602960b 0x191e22686470edd 0x142c584c5b90841 0x18e2586c3391617) (w 0x184a587c26304ca 0x3340844b118b52 0xee44124b1380a6 0x1a7c36247ad8f5a)))) (q (q (q (w 0x19a6334834c904b 0x1cec0818a4d09a5 0x1bb437f4b1593fe 0x196c3304b17869a) (w 0x4ac096814700d6 0x267c57a876e80d7 0x9cc08c82a68cb7 0x29ee1388a7a95eb)) (q (w 0x251c18485a91275 0xc2258cc1790b9e 0x182a58dc2e502d6 0x29fa58ec4230a0a) (w 0x16642ca886914ca 0x17a419f861a94ff 0x29ae5358b1d0846 0x252258ec5bd083d))) (q (q (w 0x21945354b1f8dc2 0x186c2f387bc94d7 0x219453584930942 0x6c44c583f104de) (w 0xc323dec279036e 0x18c44384a219442 0x134c5268a7e94d7 0x114402d817f020e)) (q (w 0x140c23788610b7e 0x108420f8339067e 0x19fc39d886b10ca 0x1b5c36d86df0e32) (w 0x29ac4358179061a 0x216c3ef82bd049e 0x9bc1f887bd10e6 0x6c440f883d1316))))) (q (q (q (q (w 0x262a281c1b7036a 0x9bc13684210682 0x140c58547bd8b7a 0x12b4380819e9617) (w 0x29fc21682db0376 0x24dc38c899f0522 0x5407681070cf6 0x16d41f683ef10d2)) (q (w 0x166c2cc859510ca 0x21bc0bf871c8e03 0xa4417381c110ea 0x41c33d8937051e) (w 0x29fe2cd859510ca 0x225c00a85530c65 0xd54230860502fe 0x21a421d84390b7e))) (q (q (w 0x107c53f80e701da 0x5e443284eb0e02 0xcfc3de828110b6 0xce4430805b08a2) (w 0x21ac3ef881f1616 0x482302c7a70a06 0x4cc233843902ba 0x39c076898d10d2)) (q (w 0x139c2df412187e2 0x70443a886f02fe 0x24dc147829105ce 0x107c09081070cf6) (w 0x16c302898b07e2 0xd0419f886108a2 0x1ef41408b0b0672 0x216c40f87df02f2)))) (q (q (q (w 0x166c2ca886510d6 0x13a428441218a06 0xb6430d81338ab2 0x107c4b68973091e) (w 0x11e20bfc33f10ca 0x16642ca81c10696 0x257c44b44798b36 0x3b4224847910de)) (q (w 0xfbc43483530c36 0x21840bf85b907da 0xa044328339067e 0x4843ef881f0f7a) (w 0x186a0bfc7a70a06 0x126428682d90ab2 0x1094584849d091e 0x1ef4140817f13d6))) (q (q (w 0x48643285030242 0x48443685c11311 0x5fe00380f28243 0xb660f38a11020d) (w 0xc1223cc52b00b6 0x1a843a9448f8db6 0x140e49c830a8933 0x170c4c4459993f2)) (q (w 0x21aa090c12110ce 0x1c06228860594d6 0x4362e1844d0219 0x1d4e27581b11339) (w 0x9f443684eb1339 0x48431588730b82 0x43443388710f7b 0x22ba086c70110c2))))))))) (q (q (q (q (q (q (q (q (w 0x1ef40708afb00b2 0x17040bc886710da 0x21cc435885b0b86 0x484064862b0c62) (w 0x1f7c438810d103e 0x36c071898a821b 0x143a086c10d0242 0x21ca01bc341006e)) (q (w 0x43443385c30c56 0x704437410d90e2 0x104438781028243 0x168455c470182da) (w 0x169c05f470f8b5e 0x1c644bb87bd885a 0x22be22389490dae 0x10b249cc5ab0a01))) (q (q (w 0x257e223899f0b5e 0x13b42df496d81da 0x198436882c49313 0x27ae2ef89809317) (w 0x1bc2508c3ed0839 0xf942154a7f8e96 0x27ae2ee89ea9617 0x1b0c350878d0f79)) (q (w 0x30407947bd8d8e 0x30621d843702c2 0xa0224cc4990861 0xaf41834b218342) (w 0x278417389449647 0x291c4b38430964b 0x1c142a2886c8863 0x11bc23983af1242)))) (q (q (q (w 0x2b242fe85ff0c8a 0x1e4c3c586e1127e 0x4343d2885d10c6 0x1cec1ad840c964f) (w 0x11bc0648b149653 0x17fc58a87829657 0x2cbe0b7894e965b 0x2cc618489fd020d)) (q (w 0x17fa599c977148d 0xbac4c0477b8ef6 0xd3c08442eb85d2 0x9540bd830c869f) (w 0xebc23986fe966b 0x17fa59bc5ff0bfa 0x2c3c1484b398bb2 0x69412a8a1d0cc2))) (q (q (w 0x1ab40f181e50356 0x2cee17282e30d92 0x28c60708a3112e5 0x34431c4b3d85a2) (w 0x10ec4344b3f8196 0x264c073834907c6 0xc9c08283670826 0x264e3ef810d01a2)) (q (w 0x26160f289850525 0x2d06064825f1641 0x41a4b9c0e112e5 0x25dc33f8a47149a) (w 0x5e44b086d70db6 0x21d443585cb08a2 0x21cc1f686250c62 0x2d0e3ef805b12e2))))) (q (q (q (q (w 0x79426b83d90a8d 0x1bd439d8993020e 0x1b7c496867f0d4e 0x11fc4b086d90db6) (w 0x113c318886b02f2 0x21744318b4310ce 0x1f7c02d897110e6 0xab4317499390e2)) (q (w 0x1ab4183810503ce 0x184c3c986e10ca2 0x16142dd88750baa 0x21bc290851f0aee) (w 0x11244c281bb0382 0x21a41a985d101da 0x25c443987a71326 0x21c43ef805b06b2))) (q (q (w 0xb9c3128874820b 0x41643881050b0b 0x18be30989690525 0x6ec2bb85d505ce) (w 0x217c28f851b10ea 0x21a41a985d101da 0x1f7c4b888730f4e 0x16145a147a789ce)) (q (w 0x21bc295886d0f4e 0xd6408288710a52 0x16bc2d0828c8f4f 0xd841ec840d0a8e) (w 0x41c08484d701a2 0x24dc496867f0e76 0x1b5c36c86db0dbe 0x219c23f858512c2)))) (q (q (q (w 0x21ac22881790f4e 0x218c08288710c62 0x25c4439810d10ba 0x24a2082c7df00b6) (w 0x29842a58545034a 0x2bf406880cb07ce 0x24b43a18a0b1246 0x4343d2885d10c6)) (q (w 0x14ac3ef844f06b2 0x21cc433847f10da 0x3ac0e447a792e2 0x19f4379810706ce) (w 0x18c443581790f4e 0x2b84436852b064a 0x109c02d87a50a22 0x217e3ef8867089e))) (q (q (w 0x27e40848b4113e1 0x16c360867d0d4a 0x16ec55482809247 0x1e9c4a68afb036a) (w 0xab415f88011246 0x18c443581791632 0x113c42f886f0382 0x1f7c4b8887310ce)) (q (w 0x20f44388255049a 0x131a3d3c105049e 0x58420f846188c2 0xfb44ae89790182) (w 0x18544c384d290bf 0xa4c0eb83669247 0x19ec34089370d3a 0x12b421c80e7020e)))))) (q (q (q (q (q (w 0x107c190846f1246 0x11441f6805b0842 0xafc59641d78b96 0x3240708801090a) (w 0x175442f834903ae 0x1894228817910ea 0x1e9c1f6863110d6 0x1f7c4b88873021a)) (q (w 0x21c42c2810510e2 0x75e2c28870820b 0x2fc08386510f25 0x18c4435458582f2) (w 0x189443a85d50b0a 0x21a4076844903ae 0x21cc02d8871020a 0x257a082c7df12e2))) (q (q (w 0x1e4c3c886c90d42 0x109c4358a65017e 0x18343ef80ed0ba2 0x1e9e4b888730baa) (w 0x2c3c330495f94d6 0x261e3128870930b 0x257e4af899390ea 0x2986226847f09a5)) (q (w 0x25441568a431001 0x18c4435844d128e 0x10f4079815310e2 0x21d42ea87df021a) (w 0x219c4b88873130e 0x257c43483f507c6 0x2aa60bc8a609487 0x18543c8873b0c0a)))) (q (q (q (w 0x1f7c5218605895a 0x172c4b888730baa 0x24b4433898710ea 0x290c30284369487) (w 0x17544af88690fbe 0x21d42e5897110e6 0xa4a302c867130e 0x16e4073851b0242)) (q (w 0x15dc2568437087a 0x1b043c58613148e 0x172c4b888730baa 0x30426c841e8243) (w 0xfb44ae885f09b3 0x261c43a81210c0a 0x20f2090c95f10d2 0x2c9c19c82bd096e))) (q (q (w 0x149c2be886b10da 0x21c428b85190c62 0x27e414985ad01d6 0x1e4c3c786c90d3e) (w 0x25c443985d50c2a 0x48408288610692 0x264c0e085cf0fbe 0xd444af88688c0b)) (q (w 0x414430860510de 0x18524afc4ad0242 0x21d44b285d50f1a 0x174407689870866) (w 0x257c1f183ed10d2 0xd244b88873095a 0x10ca4afc1210fbe 0x10ce076899f0b5e))))) (q (q (q (q (w 0xd441f6860510dd 0x1b24350843310d2 0x1f7c30a87930f22 0x4841a4810510c2) (w 0x172c4b888730baa 0x10841b585928867 0x20042fd80e10a86 0x260412382bf0906)) (q (w 0x25242bb85790afa 0x184c25984af12c2 0x1b5c3c6886b1522 0x24dc3618631127e) (w 0x39c14988710d82 0xfb443784390382 0x1e9442e886306a2 0x4840828861021a))) (q (q (w 0x21cc2ea895f0fbe 0xdae21985cb12e2 0x10cc1b58a6b14c9 0x1e6c437436b8c1a) (w 0xdac4c9443393f2 0x10ce21987de86d7 0xe9428b85270aa1 0x17ec26b85ad0af2)) (q (w 0x24fc39d84330c26 0x1b7c49b874b12ee 0x217443186d70db2 0x172c49184af021a) (w 0x7044b888730baa 0x14c4ad8aea8c0b 0x16bc1318b0f167e 0xe941ee479b889a)))) (q (q (q (w 0x24fc39d85fb09ae 0x1e6c21986c10d8e 0x93433086450e16 0x21bc3028a910616) (w 0x248c15e83510966 0x113423f894710d2 0x18c443587a702f2 0x261c43a85d50b96)) (q (w 0xd241b5886710e2 0x1e9442e88630242 0x1f7c4b88873021a 0x4160eb810510c2) (w 0x145a086cb030501 0x1b2434f82910b5a 0x4862e787230e3e 0x16ac14888250a2d))) (q (q (w 0xd2c090842f0b5e 0x4862e780ed0892 0x24ca0ebc16101e5 0x267a1b5c1bf037a) (w 0x41442d44338d7e 0x16b63c38948820b 0x24b423f89a115d5 0x1cbc25f4605927e)) (q (w 0xd761ae89548e3f 0x17f23cdc1790619 0x207a3d2c5d70a92 0x28141474105820a) (w 0x267a3d3c937125a 0x13b428e481f8b52 0x11ec59c485d8b06 0x218626f8ad688f7))))))) (q (q (q (q (q (q (w 0x11d623a84af09a5 0x7860f0822703e9 0x89e20985ab09f5 0x104e2eb85450bf9) (w 0x17ea27dc2d112a5 0x17bc55e4863944e 0x8f4120819e90d3 0x16c22881088483)) (q (w 0x21be0a889e890d7 0x28ea438c26b138d 0x12143bd49338baa 0x256e2458a5e92ab) (w 0x17fa018c031068d 0x98415989f913c6 0x25c60bc886a92bf 0xf2c1e6803106d9))) (q (q (w 0x11043f740318716 0x23da4c3c7ed0fe2 0x23a24c9c44d0886 0x261c4c988eb088e) (w 0x264e2e18ada930f 0x1d1428084030ed1 0x18524d0c5fb0efe 0x172c55686610966)) (q (w 0x7fe11e81fe938f 0x107c20e80db0631 0x15142a5870493c7 0x2816318888a93d3) (w 0x290e44786251115 0x2472532c3bb068d 0x2762535c91b0c46 0x18ac48349d98b86)))) (q (q (q (w 0xa9a55ec9091523 0x2b5e2f5826b0596 0x2b6e39480d71025 0x33c24587150821) (w 0x176c08247158b86 0xba42be86129607 0x165c30042e98b8e 0xee41a246018c06)) (q (w 0x17f2301c421083e 0x12540054b039606 0x24fc52d4b198946 0x17145074a5b925a) (w 0x3b424c8512941f 0x2c0a24cc5cf0696 0x2b6a289c2ad0592 0x10aa56dc81301ba))) (q (q (w 0x10ae25880bf0b4e 0x2c0e19183291251 0x2c9e1668119027d 0x2cb61ec817b09ad) (w 0xbc44d189b5017d 0x2b9a4dac5d5107e 0xd4a59cc3210a86 0x12bc58b4353809e)) (q (w 0x7fc1554b178962 0x44003839b0f12 0x196a0ffc11d04e6 0x11a4263465b8962) (w 0x149427e416382c6 0x1b6c185446989ba 0x5400987268f13 0x14a40904b4191ce))))) (q (q (q (q (w 0x2d162a186009687 0x40a5a1c1c11685 0xb744af4b4793fa 0xce4210495f8bb6) (w 0x2d2e0af80f49693 0x25ea5a6c1fd0555 0x24ac0834b4f8192 0x2d463a084fe9257)) (q (w 0x40a380c48b0e01 0x10ce13082dd0866 0x26125a9c6c90b61 0x2d025aac05700a6) (w 0x1c9a5a0c8e70016 0x50409d80710232 0x13c1aa4b57859a 0xd5e027835686ab))) (q (q (w 0x1e230dc8650c35 0x15ac55740799092 0x158e2ad85628ad7 0x2212432c0e115bd) (w 0x11c0e44aaf940a 0x22e2af808a8393 0x2bca22fc5df08bd 0xc41b945df84de)) (q (w 0x14962928a0e8063 0x7fa209c5c10825 0x99405d41ff8bea 0x283e2ec8ae48177) (w 0x28f256fc5c11601 0x9c43e94a3d8572 0x210e3ce88428fa7 0x197a3bac5670ee9)))) (q (q (q (w 0x202c56a417182e2 0x2b3646e8acc8cbf 0x1812567c8e5159d 0x170c52d46058b86) (w 0x2b561e38b1694b7 0x28021d9c3c70765 0x17044984a0185a2 0x2b962e28afc9263)) (q (w 0x105a25ac3c70969 0x17444b644178b9e 0xc5618a870e92db 0x218a1b5c04506d5) (w 0x1714113470f8b86 0x10ae2e4842a844f 0x1262395c3c70e55 0xc4458144998892))) (q (q (w 0x2bce0208b5490c7 0x1c02457c4b1115d 0x170c4d047018b86 0x193c38383dc9343) (w 0x134c26880a10742 0x18640a583c90086 0x1cec1ad80bf0466 0x1dfc388840d0f06)) (q (w 0x1c641f285c90962 0x1de44bb86110882 0x11fc2e185d50bfe 0xf341e885208143) (w 0x13402785208467 0x17b42f7861a809b 0x340ff435b8be2 0x2ee06580ba83ff)))))) (q (q (q (q (q (w 0x22ba220c31315a9 0x33c38046118b92 0x186e58485068c33 0x1502380c11b0f81) (w 0x160e0fe85550b06 0x1f062b385550ef9 0x2872457c1bb14ed 0x98c0d58255049a)) (q (w 0x27e414989f103ca 0x173c02d86c90d5a 0x5fc3014a778382 0xfb44ae80c102c2) (w 0x16c59d8a7682ff 0x79253bc1c10b9e 0x1afc1494a17942e 0x14ac4514ad5820e))) (q (q (w 0x107c58c86029147 0x2c064ed89f895fb 0x1d543a786c90f1a 0x172c0e085270a2e) (w 0x1a9c247474f89ba 0x157c2a9877c891f 0x152c23989809607 0x175420989e10bfe)) (q (w 0x252459986d688e7 0x2c661738912962f 0x2cce2fa811b054d 0x1eba59dc5530a11) (w 0x24fc38747af8be6 0x15c083470f925a 0x32c02a4b5582ee 0x17d43dc89be80ab)))) (q (q (q (w 0x25f208dc2cd0236 0xe4452847b98722 0x226e178889a8723 0x243a03ac0a700e9) (w 0x1f0a4bec9130c4a 0x17f24dfc7d50c4e 0x1082528c5950b3a 0x10725acc33b01be)) (q (w 0x230a5adc3350946 0xbf25aec90f0a56 0x24525afc2710482 0x2d8641b890f0a4e) (w 0x5211cc23905f9 0x6b427d456d8ada 0xd2c076843096c7 0x20e441a87db0962))) (q (q (w 0x10c64188827105e 0x156e2b7855b0029 0x90412282170a81 0x1ebc2f9815b05fa) (w 0x1bc00a82f909e2 0x46c166827100e6 0x85e0fd800f0012 0x2fa122c5590ad9)) (q (w 0x91411045418baa 0x85c3e941af835e 0x2408d82cd00e6 0x3b425c4217801e) (w 0x12e61388b62848b 0x1f022acc1ad0441 0x85c2ac456d8ab6 0x246a413c2cd03f6))))) (q (q (q (q (w 0x3c08d88270ab6 0x6b410c455b8012 0x156c2b68558906b 0x3c004811b059a) (w 0x1d1a2adc21703f6 0x29d4254456d88de 0x8843ba890e94eb 0x85c0d78011035a)) (q (w 0x3c004811b03f6 0x1d0c1134775859a 0xc940f286a5125a 0x972113c05b089e) (w 0x97610c819f046e 0xa2e14985a30515 0x2584226870f0db1 0x5e402d8a168527))) (q (q (w 0x189c1b789071186 0x2d7250bc5bf07f2 0x1fdc1fc8a1706de 0x2b405a81bb0e3a) (w 0x9045af81cd048e 0x6b410c819f04ba 0x12e41a382710022 0x1f4c16d85f309e2)) (q (w 0x1ebc08b8837035e 0x3c004811b002a 0x1554166821703f6 0x3c004811b002a) (w 0x542aa888a816b 0x2d400780090236 0xb340fd82170ab2 0x73611b81cc816b)))) (q (q (q (w 0x230a120c47f0525 0x241a149c8fd1686 0x32411c824109b6 0x23c444580850fee) (w 0xefc2b383b70282 0x91c16d82cd0a86 0x7ec10b855912ae 0x2d42ad84b9059a)) (q (w 0x85c41a4239801e 0x67a120c2cd03f6 0x8e453d85b3035a 0xb341388241039a) (w 0x159c2ac41cd83f6 0x159c10f4239906e 0x1704476421f84b2 0x89c46142418b86))) (q (q (w 0x23c43fb837516ba 0x6bc25c8a650a86 0xedc004800f0236 0x2b40cf81bb048e) (w 0x1dd4413856704ba 0x8640e684ef016a 0x9c416681fb042e 0x8e40d68a370192)) (q (w 0xb340fd8217016a 0x2c8c4a089a28013 0x11fc58340ad857a 0x278205ac2bd0b86) (w 0x28aa08dc9e51282 0xf44527419f82da 0x94c4c041af879a 0x86631288e6842f)))))))) (q (q (q (q (q (q (q (w 0x170423f87470a49 0x89c31888d2844f 0x12c4173874e844f 0x233c1a5863111a6) (w 0xf3c11388cb12ba 0x86443f85d5079a 0xdcc19d805e8433 0xf3404483cb06da)) (q (w 0x13d410c88b70062 0x13bc0e540318a86 0xc446d851b0466 0x23c1e885630f82) (w 0x20ac46f83cd0726 0xe2c31585748063 0x237c01884f5072a 0x27942cd893a8063))) (q (q (w 0x93c15e82e70236 0x173c0e0887f0113 0x189447381af11b6 0x18c2b08b031092) (w 0xe4c1ca803111ae 0xc6415854311be 0x88a031c2611135 0x70414540338066)) (q (w 0x6be1098138811f 0x148a10cc24f0f35 0x6d451b42278f46 0x8e616e8aa48467) (w 0x24c212ec2e7162d 0xfd40794347857a 0x2fa1a5c437087a 0x21fc17389610f0e)))) (q (q (q (w 0x238c2ea863111a6 0x91c31288e70c56 0x237c1e583d10b26 0xd2c46740318062) (w 0xf3404683cf0062 0x66c0e540318fd6 0x66e270866c811b 0x1b5c49b871912d9)) (q (w 0xfc418e434b92c2 0x134a1b7c1b1036e 0x88a092c127024a 0x19cc06a4127848e) (w 0x1c409f40d58006 0x12c43de437381ba 0x18e40fa81928717 0x167c2d1837906fa))) (q (q (w 0x128c24a877c8727 0x13521cac8f31032 0x41a1d1c4d30746 0x158448d43b783aa) (w 0x17a1e5c56b10ae 0xfcc38043cd8156 0xf462a18896879f 0x160a1fcc34912f1)) (q (w 0x22f225cc4ed0be6 0x107a26dc44d089e 0x123227ac41d0072 0x1744441448d8a96) (w 0x5f6018817c8a47 0x26c2048c0310121 0xc412c45258062 0xbe601882f884b3))))) (q (q (q (q (w 0x1f2a00ac0310029 0xc43e345598062 0x4e01880128aeb 0x2802005c0310015) (w 0xc443745838062 0x156e018855a8b47 0x87a380c03115f9 0xc40e6421f8062)) (q (w 0x260188008839b 0x28ea018c3ed1241 0x10da38ec59d0b2a 0x5fc21d41d783ae) (w 0x1734480417f87da 0x13c21d45cd9232 0x7241b347478096 0x1df627585be8eeb))) (q (q (w 0x1e1e00980150631 0xd0419f879b873a 0x2c00a876c8f47 0xfcc23647af8026) (w 0x1f061fa85be8f7b 0xa9a3e3c3ed16b5 0x29c0c142cf859e 0x29e09d813f02a6)) (q (w 0x1f2e2f787a30a15 0x1cf2286c5570a19 0x23ea2abc00d000a 0x17362e685c70b92) (w 0x1fea3e9c7a3135d 0x172c51f47eb8b96 0x20ae2e5888e904f 0x1c7241ac5cb1481)))) (q (q (q (w 0x241a38ec1731182 0x1d9a424c6250c4e 0x94035486f8026 0x172447f487f875a) (w 0x172447b488f923e 0x172c48f489b9216 0x23062f88af4916f 0x21ba465c46f09a5)) (q (w 0x31a437c00b002a 0x38c54b48cf8232 0x172447448d381b6 0x3844de45c991ea) (w 0x251c307877a91af 0x16742ca844d08fe 0x51457c459582f2 0x183e0b28138828b))) (q (q (w 0x1e4449686a11651 0x134a3bdc3e50f16 0x29bc505416b82d6 0x236e1928743125a) (w 0x192450a824d0615 0x11c52a87be91bf 0x10ac44c40478086 0x10ae4bb87190626)) (q (w 0x2c2a471c0050ea1 0x11c437148e78962 0x23fa49dc4d30746 0x184c30b85d50962) (w 0xaf40d9884c92af 0x25524bcc8ff0ea2 0x1d824aac173057e 0x2424d8c1b1036e)))))) (q (q (q (q (q (w 0x26f6006811914c6 0x2806523830109a5 0x280250ac2590445 0xeca500c0a108fe) (w 0x285e30982e90af2 0xf8c2d38569087d 0x15a618e8776887f 0xd9a3bbc4b11401)) (q (w 0x12bc54f4a0194fe 0x133e26783089457 0xa9a51dc33906d9 0x13744984a3f82c6) (w 0x20bc47d88f9109a 0x24c647f85d511fe 0x2906301803b0841 0x72467c3f5119d))) (q (q (w 0xa0200ec2a904aa 0xb4c50f49b19362 0x24dc4bb8b00949f 0x2bd42da80c694c7) (w 0x6fc37e4a658232 0x233c159886c94df 0x13fa436c7291222 0x6ec2904a7f865e)) (q (w 0x1dec2a045218aee 0x18e23bdc4b108fe 0x3bc33a8677003a 0x98c132814d0afa) (w 0x27e4531808f082e 0x1d2c49b82e70382 0x5361358974803b 0x147c28d81950485)))) (q (q (q (w 0x18e61278b228487 0xfa4001867301a5 0x282c20681a50356 0x19ce192892d11b6) (w 0x233a0aac15505f9 0xd41a24a9f84e6 0x10c022828a806b 0x296652c861295f3)) (q (w 0x251615f894514d9 0x27c26b4afd8b86 0x277c2de8a3e9603 0x89a51fc6fb134a) (w 0x276c30984ad0aee 0xa2c14781bb0b52 0x2c2e0d98280844f 0x1bec594c0e7044d))) (q (q (w 0x291414746fb86a2 0x1bea5adc25f0b7a 0x29fa37dc977126e 0x9544c24a7f8356) (w 0x105c2be89f314fe 0xb9c29384dd13f2 0x26ce0d689b2930b 0x2a1a53fc1c100c5)) (q (w 0x8f40aa4a878382 0x4645a6801296bf 0x18ac4874b6584e6 0x2da6315891496cf) (w 0x178403189690c29 0x112c295867296d7 0xa2c13280ee96db 0x1c140df8679051a))))) (q (q (q (q (w 0xf1c2a2854b0766 0x19e625884b3095e 0x1dfc388874515c9 0x1cdc59686790bf6) (w 0xb9c2258b6d0d82 0x2b962e1847f0baa 0x3ba08fc15b023d 0x239a5b6c3e507d2)) (q (w 0x24b4350840d1332 0x1cec0928a0a91cf 0x1e2c3c8892d0ce6 0x112c2e1847f148e) (w 0x215c159883c824b 0x18e455088728ce7 0x26941a88b28907b 0x5cc242894490e7))) (q (q (w 0x224e4498438928b 0x25dc1478a4d148d 0xf5c3224999926e 0x2ca62bf86fd0eca) (w 0x2dbe0b982bf0611 0x9c6277827112e9 0x24dc5318a4d011d 0xa9408f82aa92eb)) (q (w 0x11ce2e08472823f 0x18525b8c7790bfd 0x5842304b73949a 0xce41aa895d0876) (w 0x27e25bac9bb0842 0x10d41134b7793a6 0x89e4bb893701ce 0x10f40d981ad0635)))) (q (q (q (w 0x24dc5ad82270502 0x84c3cf84a8844f 0x10d609c813b00e6 0x5ce0b982bb0611) (w 0x185e1e483c70c2d 0x34c118802714b1 0x19d433b86710552 0x34e30b80b901de)) (q (w 0x184c33b82310551 0x34c20885a716da 0x28c26b40d38c2e 0x5aa077c17b0616) (w 0x34c147416b8966 0x58c16740d3851a 0x10ec21e85bd13be 0x24e420641638bd6))) (q (q (w 0x10320bdc7450e22 0x16bc5878a2d004e 0x3bc11680d30cc2 0x1b8449b8af913ca) (w 0x25dc30986170f0a 0x2aac17385d50ef2 0x1cec0b5877f0e22 0x11fc2e18a6d0f06)) (q (w 0x1b842678a46804f 0x29b43bc878512ee 0xb3e0bd877e81a7 0x1432208c157098d) (w 0x1484309443d89d2 0x14362a68b24899f 0x28cc338c36f0841 0x19c44f346758672))))))) (q (q (q (q (q (q (w 0xcf455b46718672 0x182a19ec50f0a12 0x95a253c4a70ade 0x12041a142578d7a) (w 0x142602981088687 0x2bf2287c57b0dfd 0x20444e4856f8916 0x85e3d282168af7)) (q (w 0xaa33bc0e90c85 0x12c43f7402b80a6 0xf3e24b83ce8d7b 0x1b8c32785dd15a1) (w 0x125e1ee87090e0e 0x24e61d083a502f5 0xf742ee893b0e11 0x13561e184d50c2a))) (q (q (w 0x42246dc52b11b5 0x2540f881ef1566 0x256108820d00c2 0x125a2cbc597144d) (w 0x16c1ee436386c6 0x125e322870b04ae 0x228249dcb0f1571 0x21045558a4f0b8a)) (q (w 0x77c07c828a9083 0x6bc3fe40f9837e 0x56c15580f9103a 0x17ac11282fd02aa) (w 0x24ec53c41558192 0x5540d7c66102b7 0x33c06882811082 0x113430b826b0192)))) (q (q (q (w 0x2a6c188836282ab 0x2a7430b8109081e 0x185c0d74225889a 0x6cc4678720835f) (w 0x9ac40e882f0ffa 0x24ec07c866086c7 0xa940ac819706c6 0x554140884115ae)) (q (w 0x89406480cf01a2 0x2a7430b826b0bd6 0x134c25884d71456 0x100c2804155889a) (w 0x137c30985b10a62 0x1bfc29685dd0b8a 0xa1459f863d0eae 0x79c0ef81c1037a))) (q (q (w 0x100e06580d10c2e 0x41c064884114f2 0x2cb41eb809f0212 0x28ac0b584d702aa) (w 0x19fc353873b153a 0x24dc4bb892d0e86 0x1b6436d86df0dc2 0x5e4226830b0dae)) (q (w 0x21040ad409f84d6 0x1b5c36c8937125a 0x198436982c50612 0x33c2fc824d0552) (w 0x1c820aac0c901a2 0x6cc25383cf16ca 0x207441787fd135a 0x134c25684b102aa))))) (q (q (q (q (w 0xa540bc844d0786 0x32414080cf0bd6 0x55453c43cf84d6 0xf3c39a89770c2e) (w 0x9ac14a8179089a 0x1cd42d4892482ab 0x12cc0b580eb1246 0x11456a43cf82f2)) (q (w 0x29e2020c0430082 0xf3c020815504aa 0x892022c179089a 0x1b6c4bb892d0cfe) (w 0x135c51586d70db2 0x6d442a4155889a 0x24dc0ad44a78c56 0xe9c38687170056))) (q (q (w 0xf741bc8a9b0742 0xb142538b671336 0xaa4330870b0da6 0x11342fc824d0c8a) (w 0x184c11681ae8b63 0x27c45b441af803e 0x2d9c2b5864b112e 0xf74084899b0d02)) (q (w 0x1914385844d092e 0xac49b893a8bbb 0xe841d3870d0e2e 0x17741bc802b9536) (w 0xaa433086d3058a 0x11342fc824d0b62 0x5544a48a7902f2 0x5e422683c309ae)))) (q (q (q (w 0x165c18881ae858b 0x19444968109081e 0x1cfc39b893712ee 0x5e422682c50e6a) (w 0x6be04f8045052a 0x248c39b892d0b2d 0x1f320b5c4b302d6 0x2c1408442c58c56)) (q (w 0x28c04e834e8b63 0x1140b582c5035e 0x1160bc844d013e 0x56c000838508b9) (w 0x98403182310cc2 0x34406580018bc2 0x184c54e8155019e 0x1b2c4bb867f0e76))) (q (q (w 0x1b5c36d86df126e 0x248c25984af078e 0x215204fc44d0bc2 0x15ac31584a70436) (w 0xd3428b852716ce 0x285c27181e907aa 0x1a7c3c6810f053e 0x1b0436286c30d9a)) (q (w 0x17840ad836b0c7a 0x98425884b3078e 0x18ac45440a38dda 0x1a2c08980a2821f) (w 0x93446f82a90cc2 0x295c25984af078e 0x43c0bc830b048e 0x178449180a394f2)))))) (q (q (q (q (q (w 0x32c0688105013e 0x56e226817909ae 0x1b2c4bb80010c25 0x32c0ad8735126e) (w 0x12cc25783c701a2 0x295c22685e11246 0x60828179013e 0x24dc36589771529)) (q (w 0x28c02981090cf6 0x98453980e90226 0x1a2c52b84af089a 0x5e4185824d0552) (w 0x178449184b3078e 0x56e0bc809f089a 0x8a4309896900c5 0xf1c0ad8257045a))) (q (q (w 0xc2c2f089230966 0x1140008105013e 0x56e226817909ae 0x7c188882904ad) (w 0x184c084840f045a 0x24dc4bb8651125a 0x56c39a873f0e6e 0x248c25983c70002)) (q (w 0x27c185844d0bc2 0x104022810502f2 0x100a000c179089a 0x135c59683d7021e) (w 0x19fc353873b020e 0x1b7c37089770e86 0xc2c36b86d90db6 0x1dc53c805704aa)))) (q (q (q (w 0x42204fc44d02f2 0x1b7c33f873b1602 0x16c4077415b8db6 0x404f815b0136) (w 0x4142f08923095e 0x60bc844d008a 0x215410a89270ac5 0xa04022c5eb0686)) (q (w 0x17ac135862b0c16 0x2d4a04dc46f020a 0x43c2b5882910c2 0x27e13085e10c16) (w 0x10e418d80c5014d 0x23f421b89ad0366 0xa04208862b10aa 0x6042db85b50bd2))) (q (q (w 0x27c31588dc818b 0x29e45778041018a 0x17e404d82950032 0x11f42378179089a) (w 0x100406580d108e2 0x404dc0c90816 0x374390409f913e 0x1ff440e800901ae)) (q (w 0x85606e8016835f 0x2414082c58bbe 0x182c1a18855008a 0x4142f5826b0c56) (w 0x19fc4b8404588de 0x2da44e686cf1186 0x14e42bc84ad053e 0xd3e2f086130c2a))))) (q (w 0x1d0c34c83ff0a01 0x1a2c089834f0f16 0x120456682a909be 0x17142f0847108fa) (w 0x34f91ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23204159792809141762854232458621099876711397621785),(1,14794586003383372529668),(4,102815948365981),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(12,990908478737612924),(14,4605506798922612128593828590808513428083376134),(19,172884213976835398947968150703987581222936),(21,2409171296363305166425379739358852669691194547448653676550),(24,1031445275377049801),(25,71333560125763489279156357),(26,1026932878649893005),(27,1062975420436226181),(31,89070240825351),(32,4353827952249670934535),(34,76471494503297306941931564),(35,12618536781614682906631),(38,15973802119),(40,128657491853376),(42,102762974726248130400165907),(44,837764099160416317),(46,9740205152083120300036),(47,9664798852),(49,170432825614374),(53,212522434585259103273066868442397856799337966311882756),(58,918828892789252228),(60,1053962173263740972),(65,14942214005766452543494),(66,16107577503),(68,314474553264267572878445453350),(69,1085493419445952713),(70,11678343335),(71,1396172513494769686),(72,95668115996806),(74,1011113190761129140348950682411148085302444206707392731044591662407686),(77,12756621779429158366983142814114833074411994530769894126034960),(79,1557204807059223433469621925551124665689285413217616699408),(80,4686035998007800537148),(81,131653070592140596207534055137507792433665258510010602379242684420),(82,128451320029296518781566984),(83,67707963312574717930692756),(86,38388006913682204338290733),(90,309517654397525855717827125280),(93,1860033377093230611),(95,14093884496543493054526),(96,118211594469525),(98,42208120937314410521886607734387425324),(105,21104030026474907640352230008622137404),(106,207993875130472236912331505668),(119,871606505301559613711205253137),(121,10604437650),(122,14362591383),(124,6288279856375396079695941396013077),(130,1523770),(134,732917329338174459687974780936),(135,2072643),(141,38388006981259838450270256),(143,619035913036677177452637946002),(144,3837386685926860963865),(146,778601281644395069388732972042192365453634440754414944262),(147,8707709974639616819249),(153,129207985610916),(162,28683330126454147512456834814838543505086860197911),(166,139103389237435),(170,32156615463767278841891387964462366525086800969744),(172,1269911),(173,794786825066937035166354407441),(177,628950012780173532750020845718),(181,172883050476396106069464443605377454694420),(184,1062181872851422762905601449992),(185,11806353092076256993309),(189,8539181677871191242982996369244196),(190,1013405584475791494),(191,1026938926836285638),(192,15033704604),(194,1040449724912812182),(196,10920940892388331905032),(200,562198644826971060146155781478788217724954),(201,130869835760325128897200163),(205,124825317342716425280978979),(207,26296534923596183248281625),(215,842255046887669788),(225,16979951660),(228,3763523139640452431888),(229,11678310562),(230,1035930730243580061),(235,968389381894365330),(240,49519746698705519699943394595144253476),(245,10920940890739064463368),(246,84628386437713650757304337),(255,986391685037916307),(266,1080952981548081298),(267,284361177834207855573139652857493826770893059716792326),(268,96717644530287597777657881),(271,596749063320563530166000779398),(274,19184907306809750736010107784492720694246608985944364306038800),(275,4605418341294046749431089038853374286488322110),(279,812119194395110487953636663304),(281,125906632155284),(284,1441205211435065373),(288,125358553669749),(289,127008761233573),(290,105784551419033649657618455),(299,193133457167108237248782532614),(300,1085464828586475654),(301,124826092412252981700476978),(302,314474553264218049226805313561),(308,1032478869355459468289701797907),(312,1139537713412137123),(325,170428463366166),(329,8855401035658917388313),(331,85231594847320716043575314),(332,8449626715836416032900),(337,855787295844155546),(340,14794640053176776130566),(346,16913277052),(354,8855216368286946271381),(359,7727885293725124426025106317803556),(363,130857387581638),(364,2109588490735310581555671108599816),(367,11806208974139200626713),(372,14093884496543895527471),(373,21103644591356310488466182758950109190),(374,1396180759630700585),(375,1396180759630569497),(377,14093884494344469569567),(380,1148522920890466438),(391,89070240825411),(394,767547912445664095210085416964),(396,887298196832829572),(397,109412279795844),(398,950348591616016516),(399,1022406185653944452),(408,11953868503918762827780),(409,11953940561512800755716),(411,102762974748767778006278164),(414,8707894637617501847686),(417,1139496474142023765),(418,1026932878649892996),(419,309521885896220999688992956457),(421,29319919505389520752607257),(422,179226167279687),(423,2111200408895183481804386405073942832467917616568401486208803492027759339354703539505809879859206),(425,14362935495),(426,15436677319),(427,15436792007),(429,140204578537530),(430,1582203757426076486034534661431300),(433,3793219165062856928963473946509340),(437,193138594917351635189179219972),(439,1031441426817523846),(441,8117414164280441520261),(452,14942340130748496445506),(453,770037092184147794407211909142),(454,923326993851793540),(456,1135036313747824852),(457,39556270562335426689419636055983097770290832261124),(458,9298212976966775767068),(459,986377388634980484),(460,1058434982672908420),(462,128657491853447),(465,12986944728738331992096),(468,102762974708232082422341652),(473,2576128492272046993798200480104454),(475,693273020175810064036235780118),(481,1585320401054588960),(482,3501600854952173199940238378237804597796372498),(485,1067479014090506284),(486,10805649540),(487,2576158202832879216503002648272921),(488,127008962281581),(493,1513262256791060552),(494,1513254010118275088),(508,118211795402823),(513,97710122362242836273809227419756499418934623350426674904539556894458855358470),(519,12544200349672429617172),(520,1144037465621479585),(521,1711436585059000380),(523,108210298332288151586324521),(533,124829486653684494872633406),(536,41875347376095512391136827595869896744),(537,217903743449146006120916238356),(538,23021148760014644191595623666231735954231065100420),(542,1139539913710534820),(543,945851177082421079301067268158),(544,38387305919409498479984711),(546,2072702),(558,15768827496442123310264593983873584913044992463107832351424518),(559,15237582615369187237914),(560,1144037465621504158),(561,121510733471942),(564,107598678076772488548261924),(565,77077802637004480250863794),(569,4237314471934450431324449309025285611068719110),(570,106390158035981287140098077),(572,2048741269480400219812491260272662),(573,14020088509750462349341),(580,1015872),(582,170159296342097312103119500359980041125916),(583,10957658747848140128288),(587,110264448396927426997541478582117585723398),(588,272378244514564324466885206041),(602,2576128491667288936085706539925510),(603,132506520682669),(604,1085496718316232877),(605,12913288357932669026334),(606,12913288357932668993566),(607,12913288357382577635358),(610,1008928926708973726),(611,1144037465621479582),(615,945856012785595952277557329959),(618,285878490688006545720827441128561687572342656022609936),(620,8302039254097997742278),(621,1008916273667153945),(633,1053968771944571042),(634,120960574963845),(637,959364588775964829),(641,1400655222401269792),(644,84628054184646193696636933),(646,314474553190449071387222319136),(647,980486898604376493412441407535),(649,14020376762668884590700),(656,127006881472551),(657,14362271808),(658,619026846056096037842839535750),(672,14093884498192760496190),(675,193138594917351632440735694852),(680,269902968788186869195566759980),(683,126454709936230),(684,65893984296366659362726035),(685,842268249014116476),(689,139104127500461),(690,1053962173800874068),(692,66498779121444518171295876),(693,139104126533676),(694,13171970632873933701228),(695,38388006841624610300231709),(698,66801010702470958015553683),(701,4543646026898238104785154333982745),(703,1648378493627318318),(704,1648386740300103726),(705,71335257415371104779002013),(706,21103969127244152185561190706660425736),(707,1080995317913796782),(708,14610226646838981910546),(709,1144045712361414830),(714,314474553301111532426422091801),(715,12544339963460102823956),(716,31132238211056951399620640),(721,797232802361991302),(726,14130642845363660619801),(740,1144031967324332116),(742,139653413519479),(751,95118762942611),(753,11806208975238712369193),(754,16980598910),(768,1711436585126035516),(769,8412674679794329354372),(770,126035128817739415976878100),(775,6936682921528617173025),(776,314466089639638481471992438806),(779,210015244378174),(780,309511609325692414002767011862),(781,1062975420436611220),(791,38387896309803694757822486),(794,1612345298226036777),(795,14352044320389790793794),(796,11806479192865823367209),(797,1825580282690812405835944039596036),(798,14647012050793696116740),(799,128450877253388956818538501),(800,14794766178158820032578),(801,15089733908562725355524),(802,15089787958356128956422),(803,29319919527919615060738073),(804,14610172612439680614406),(806,3514709),(807,14351918195407746891782),(808,3547417),(809,13422731336),(811,3350793),(813,38386973832974676936507417),(814,3350797),(815,386269332112014665571836854288),(816,14462598659850004201478),(817,128452205653178585480462344),(818,2150183033198643116711202311913476),(819,128451984121095870547787811),(820,212949263467218820030055710726),(821,127243058301481241373081635),(822,124825206662251983023669283),(823,129358678485806842428817443),(824,8523427203479959142534),(825,9297996777242667491372),(826,8449568162993140826246),(827,123615100178949695544016900),(828,231981141940364431517332933826354863087762611091144710),(831,3449113),(833,3121433),(834,84628386370159656615223316),(835,3219739),(838,3350811),(840,3416349),(842,3547421),(843,129661795582611912733114394),(844,126035018231867610875183154),(845,127243944051482240049889330),(846,3481929),(847,3481959),(848,3514711),(851,3449129),(852,1445712109395918889),(854,3547433),(855,3219755),(857,3350827),(859,3416365),(860,3481901),(861,3547437),(862,963840145755987992),(863,2547993),(865,3449143),(868,3547447),(869,3383611),(870,3416379),(872,3219773),(874,900808995714924616),(880,3547457),(881,14499618272979467206722),(883,3252549),(890,3449161),(891,108203214755541699464314921),(893,1022608296107129605057883848766),(894,33551602663466231138893870),(895,14610298737421724516418),(896,70730573122135601049739412),(897,774708206148550700),(898,15053020595190753755202),(903,126035128867282862048190484),(904,3449173),(906,309517654065484471737709207577),(908,3383639),(910,37783322624931606592618525),(911,14757962764753532796958),(912,89070240825384),(915,1144003375592931454),(916,1026909785281298532),(917,2576128492272047016320048250077190),(920,729668911339962396),(925,3514721),(926,1035916984536039526),(929,3416421),(930,3449189),(931,14430126215),(933,3383655),(935,38387195256958904573607977),(936,963859390498111574),(937,125908377215139),(940,1396172513494917161),(943,954852191243370580),(944,89070240825408),(945,123314344747336099095494722),(947,89070240825368),(948,2535603293493636200440489587474482),(949,1134996176338190460),(950,1008895386771816544),(951,1540282755446382617),(952,3800322045598559969312),(953,8043699253277296517184),(954,446467747433240150984278497232619707695112),(955,63477776521384771583364062490586161217),(957,21104030026474907640334214511943295038),(958,1126025815018324131),(963,8634058123378244501636),(964,1891547581784653856),(971,17114824828),(973,1053962173263945860),(975,66801232054392092378579076),(976,425883413369146834369548369936),(977,1053968221517553861),(978,14020088509751536091181),(979,69294386207643959529711875417325092884),(982,138003005153428),(983,1053965472738410592),(984,7859155233203050152083),(988,1135036313747824796),(990,9224371956933029716122),(992,1126024166086426771),(995,968391031631978653),(997,77078282319925834136854692),(1001,8707917172112675782869),(1010,71333523232275341860118673),(1013,17046626328),(1027,554626153516774707917492453380),(1039,1396183510288941081),(1042,2941239),(1043,17047404663),(1044,6287861437478485036451390524882948),(1045,17046626368),(1050,17047535735),(1054,792357794332039885884364267561),(1057,13904122818233013486354436),(1059,254443782598804386995916655380211666936254822057410576),(1060,2089056),(1070,132506923622566),(1071,1144037465084567750),(1072,2048768509300306193827614299308036),(1073,2150185509078721673959301611405318),(1074,89070979162196),(1076,1148542164492017842),(1077,84628386370159656816549908),(1078,2810204268260103468481271783193859372744187965),(1079,128657491853336),(1080,1126004372998037658),(1081,7748648061242694166281248584941630),(1084,8117414157133615825029),(1087,212522434585249575366793082165420882310329876802019334),(1095,1144052858179518583),(1097,11437981243028792139835),(1099,129757876101284),(1101,1144037465016688736),(1103,2072600),(1105,89464237222574612355031048),(1107,1071983719807115465),(1109,14093884482798926413883),(1111,127008760520743),(1113,16912466044),(1115,139654889177207),(1120,9408695264887715373203),(1125,12987503176741796118560),(1127,64986662688296940915032211),(1129,9224331401442813452422),(1131,139102651064477),(1133,69288362289895971250249864249281421348),(1135,65803276476886850673504582458736246790),(1137,963859390498136150),(1139,39191162639457056837034415962760912323792278822994),(1168,1031445275242807497),(1169,2576168112700238546999185020272672),(1172,2150158270771006118228631549427716),(1173,12138353934861957513224),(1174,3416405),(1175,1396198905532104754),(1176,5111736741454959920947533443678268),(1177,114852638899398225428971549),(1178,2629929),(1179,3383607),(1180,8539181675755238999248020496293924),(1181,534975390778069401881089139322836465270788),(1182,1015832),(1183,3416445),(1184,3121473),(1185,309521886338902306919232798752),(1186,38388006981253791136333853),(1187,309521885637894506920878243865),(1188,11806353092076257116185),(1189,1085493419445690532),(1190,132506520928429),(1191,106390084249006641569333277),(1192,102762974748764479068282905),(1193,959370086669648029),(1194,309521886338924840862033125405),(1195,945862360236444737239870349374),(1196,114852565098911130903347229),(1197,841837009925958029092501790740),(1198,122060220833990),(1199,37783211971503605842141225),(1200,11806353092076257017881),(1201,1126024166355148978),(1202,3449175),(1203,3137879),(1204,3137847),(1205,130857387729062),(1206,103374594995277341099802649),(1207,106390158035981836896362528),(1208,84628386370172851560062996),(1209,123709354033309),(1210,124829523920987905044496425),(1211,3383679),(1212,623986463419336248943912165437),(1213,117112082432069),(1214,15301853284),(1215,2150173131189928875084353894891550),(1216,2150158270771006118235229424582662),(1217,125907236061347),(1218,17979801875794225807066764316314107982837276933568351439142918),(1219,123159665344601),(1220,1126029114962755762),(1221,20604616113661496774801512640108691462),(1222,7859114700806403817619),(1223,959364587500781715),(1224,15384998937023700566036),(1225,1711436583582261277),(1226,103064320593290271475793932),(1227,10920940922624901677064),(1228,1022603459960732930222900887602),(1229,30528955996465789566951449),(1230,1031448573777617060),(1231,1396163717401821209),(1232,1393962652311525052474366037397012203276894229),(1233,14020097521898190503981),(1234,1040449725517078678),(1235,1085498366040080493),(1236,139103590695085),(1237,846774598091694228),(1239,129757876101316),(1240,8449455560355388473408),(1241,8707709982337003790499),(1242,3488888926380724341665799543947323),(1243,124809335447700),(1244,38386973832974677137629204),(1245,120960709206164),(1246,3813556047655863219273580453986451),(1247,8456503303),(1248,139642272211003),(1249,9298167914030587977789),(1250,9297996750854388424749),(1251,7951650389209365051927854758100998),(1252,1008892082800304153),(1253,129757741351075),(1255,881448370768017729191084908580),(1256,1062975421309165769),(1257,1711436584052031539),(1258,122060220317779),(1259,170432825614358),(1260,309521885453440587979123294228),(1261,1720444882952634419),(1262,94905362591999278646181930),(1263,139653010940059),(1264,14020097521899197530172),(1265,8117526774612426276996),(1266,1441221704109490224),(1267,1040457422299799716),(1268,123315045777658493968957506),(1269,2576170576490284032236265043787782),(1270,132501620645916),(1271,20771662175345689708212642909652328473),(1272,10920936402532599889928),(1273,10920936417926232481828),(1274,14020088509751603519548),(1275,881448370804924729788666847273),(1276,1396172513494843433),(1277,14093884482798926438459),(1278,2629913),(1279,3514649),(1280,108504929629537204097810440),(1281,89464347790447414392070149),(1282,1843264),(1283,84627943648301887787311124),(1284,12544673229832528240660),(1285,102762421346446116274118676),(1286,84628386424216046014742548),(1287,4612095894377695051836),(1288,120960709206212),(1289,11806208975238712238105),(1290,596758432495665540243569868934),(1291,34894767854672817126366638836999545505940800405510),(1292,257511175503540295367609548808),(1293,31435871632025957303656456),(1294,193138595101796555179694358532),(1295,1031427680707649684),(1296,257511175429753319072771342344),(1297,138004548853924),(1298,107598678076773038303813667),(1300,1445703313302896665),(1301,106390158035981287140532256),(1302,102763306790159455309414420),(1303,224496517633718386492145986908729745885438107503951876),(1304,1013427026764529821),(1305,959374485387247764),(1306,217897094172621145327458762760),(1307,102815948374164),(1308,26296534932603932393078809),(1309,1031441426616492230),(1310,14020088509750864994333),(1311,5152351079170898170294341528412310),(1312,8412674679794329493652),(1313,1032256),(1314,122060220809239),(1315,14093884498194169839678),(1316,15495828038947439476828),(1317,131403183644834),(1318,118211593625623),(1320,1711436585864364092),(1321,1080989263283986477),(1322,103367511405016791560798230),(1323,11806488200064876650521),(1325,126035128795223068785541180),(1326,14094388902452215595070),(1327,102762974726247580644352020),(1328,106390084249006641368006681),(1329,15237582618667923259433),(1330,470474041341850402655652970643),(1331,8154447273364238590130),(1332,9298226489421435977940),(1333,16107159676),(1334,14020097521899197399100),(1335,274854729019115365489818542119),(1336,484618585038254266976980523600410585628693),(1337,314466089565851503525537955860),(1338,5111721884059016066188748306882730),(1339,589386341560348899265717274439045479604230),(1340,2072616),(1341,9224227824150619988131),(1342,1015848),(1343,1396185710385913897),(1344,170161456236168507727740851050985552158726),(1345,1071983720075550921),(1346,7708157486397560741648699153154068),(1347,108203214782563847118823465),(1348,15237560108917600051259),(1349,1720444884832141391),(1350,102762974739760578751537172),(1351,84628312650750550461325332),(1352,16980377696),(1353,12544308436063486500884),(1355,9224173766658688598148),(1356,139100904849436),(1358,1261056276323049479),(1359,7932942211147155800211),(1360,11806488200064876781609),(1361,89070979162136),(1362,11806353092076257107997),(1363,84628054292737532555853841),(1364,106390084249006641368277017),(1365,12544308438262711230531),(1366,14462819353826145992710),(1367,786496),(1368,540420573343902236399103891997682659540996),(1370,89464348029139843910148101),(1372,51509978354137316664296981290180280324),(1373,65968943141580608305769767914208116742),(1374,15033401440),(1375,1008895386972848156),(1376,10330613578821796044808),(1377,125352782102624),(1378,1008910226822627356),(1379,131954079268892),(1380,11806208974137992618001),(1381,554629177676250378731163729936),(1382,72539460291987127899766800),(1383,628911625031406149845175746576),(1385,11806488200064943906857),(1386,292180447926948686237725278216),(1388,33551602663466231138893873),(1389,1026909785482362908),(1390,89464348020128796163465224),(1391,107599010100150317097525289),(1392,132506655170733),(1393,1035916984737120284),(1394,95044101763227735940684181616469642093377740226101254),(1395,309521886043776930733535469588),(1396,137454121795731),(1397,102763306790157805840179220),(1398,3121481),(1399,572010484828954649),(1400,1022575349041176433238810968114),(1401,193138595286318047908881178633),(1402,9224227824150619857043),(1403,84627943648315082530856985),(1404,20804255751),(1405,132506520494243),(1407,127008761233570),(1409,9298244510967307911292),(1411,309520072655024979795983597600),(1412,124808865546388),(1413,846774598091571333),(1414,1031441426146427028),(1415,1769950940862922756),(1416,14093884494345342009395),(1417,84628054184646193965113349),(1418,8701686097655643937889455127601172),(1419,2576175540340474259265989263196185),(1420,1144039656389091391),(1421,1441205211435073567),(1422,120960574709908),(1423,15975317252734615781401),(1424,103366039601189),(1425,11806479192865823391789),(1426,38388006981259838450270240),(1427,66497819940297229112336524),(1428,151102985252886795056965713345359145844742),(1429,8701700954451441857841829064736793),(1430,106389051208817216156344337),(1431,106390084249006641569308697),(1432,217897094246462164817825415176),(1433,8080529691580627828893),(1434,11806353092076122742801),(1435,65804493416524609682464924346641563708),(1436,586843122830121781702984671252),(1437,1085496718182334628),(1438,1013427025757896861),(1439,118780098020886115820675078),(1440,1144042962843959422),(1441,463918595274252313),(1442,1711498158918041660),(1443,11843206029682604687380),(1444,1031441426750709908),(1445,14362861719),(1446,75566534542408513138040986),(1447,117112081784853),(1448,124523639533361798771671076),(1449,93998484012079937745469490),(1450,84628386437713650757320721),(1451,5152276789468475225108085965226110),(1452,959382182841000069),(1453,11437981243026711691326),(1454,1080989268317118505),(1455,139650795921569),(1456,131956832239721),(1457,959364588775956637),(1458,619035913626977496358974627987),(1461,4686004471159463567398),(1463,11806479210458210877469),(1464,15200680133768086519868),(1465,945851177525039351529887744023),(1466,628943061641218731113602236564),(1467,940928126220059082455077322793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c126850305d9 0x215447e856307e6 0x182c2a1856b0c56 0x3ac07480c501ce) (w 0x2bbc1308a730082 0x11342fc8a790032 0x27c022829502f2 0xd3e44f800108de)) (q (w 0x18ac2b187bd11f9 0x18ac00b43858c16 0x17a42f385630b06 0x185425681c3070a) (w 0x4240ea8062894f 0x129c3c986510d92 0x5e4185824715de 0x138e0c08a790bc2))) (q (q (w 0x2c40c1862b0109 0x1b5c4bb88ab094e 0x4bc06b80dd09c6 0xa542fc80190302) (w 0x27c022834f0bc2 0x227c000846f089a 0x99c0898190810b 0x1d8c37f863d0d1a)) (q (w 0x32c200840b1512 0x11c423e848101a2 0xe140e1409f8d96 0x60c062815702a2) (w 0xa542fc801915de 0x95433f87888163 0x852062c17903da 0xd0c315815181ae)))) (q (q (q (w 0x3240628a788323 0x21404980450162 0x227c226800108de 0x43c49d400185ce) (w 0x1a9c30b80f90cc2 0x1b5c36d893712ee 0x104068824f0616 0x11622683cf02f2)) (q (w 0x226444881851149 0x7041eb8403010b 0x2cb407380ed0376 0x15c5aa81df09ae) (w 0x25dc3708041008a 0x19fc36c87430dae 0x1cec51586db0d4e 0x1134127830b0dbe))) (q (q (w 0x16a44e3404582f2 0x2c630b8ab91276 0xf641b2834902c5 0x39c076840311fa) (w 0x22a4058805716aa 0x11f420483430c56 0x1cec515804501f2 0x1d0c33f86a70dea)) (q (w 0x1b7c370893712ee 0xc2c36b86d90db6 0x3440208a79049e 0x24520b1c179089a) (w 0x135451f85a9142e 0x22a447e88c31572 0x3ac0aa847d0c56 0x40c435805301ce))))) (q (q (q (q (w 0x19fc39d86170212 0x1b6c36f893712ee 0x3140e1c30b0dae 0x26e40208a79049e) (w 0x17ac0bc844d02c6 0x11340b5815482c7 0x55636f873b02f2 0x26e42f5824f0385)) (q (w 0x70e22681790082 0x1a2402288230c79 0x3440658113013e 0x19fc54e82f30c2e) (w 0x1b7c39d8a2b0db6 0x17844bb829d089a 0x7c449b8063031a 0x1b5c365826113ba))) (q (q (w 0x1160bc82af0612 0x56c06288230ec5 0x44c345868d0552 0x8c40f8804501d2) (w 0x275c03189dd053a 0x185c365893704c2 0x1b5c4bb861305e6 0x1b6c33f8a9d0bc2)) (q (w 0xc2436f873b1456 0x4140bc844d055e 0x56c0aa404582c6 0x12040b9c17302c7) (w 0x5e42268045019e 0x644f800105ce 0x33c0bc844d02e5 0x3440ad40458902)))) (q (q (q (w 0x1a3431e82a90ec6 0x7c408986890d16 0x277414e8231031a 0x9844eb806301d2) (w 0x1cec17986131456 0x1b7c49b86cb12ee 0x5e422683090dae 0x41417085e1055a)) (q (w 0x20144058a990596 0x284a0adc2d50f32 0xb840bc844d02c6 0x56c0b1c481019e) (w 0x227c00082cb020a 0x5ce5a3830a8003 0x2a420c2c1851209 0xaf44a340018002))) (q (q (w 0x24e4524418d8baa 0x17ea10ac5c30a96 0x1514167c325059e 0x135c10a898107ba) (w 0x170c23f85d51456 0x260210ac6450e16 0x3743b5434f80ae 0x15dc4d3438581ae)) (q (w 0x25dc49f86130bf6 0xf662ea86d70db2 0xdd2238c79f14e9 0x2cc43784a78772) (w 0x26f40488a670156 0x96423881f905fa 0x233c05380f10722 0x6cc3b3800d0232)))))) (q (q (q (q (q (w 0x241358aa3146e 0xaf415987dd020a 0x34c1c8c7f9055a 0x1f6423f844b0fce) (w 0x34e3fc85c3128a 0x1fcc572852b0249 0x1f9c0048aa30466 0xacc1c887dd020a)) (q (w 0x109c0698027057a 0x25143ec87950fc6 0x239a013c7f90b86 0x1e2c3c887e707a6) (w 0xf943bb877b09a2 0x9c4c387ef0962 0x18cc3fc85c308fe 0x152c03d86fc804f))) (q (q (w 0x8cc3f989850cf2 0xacc08280091546 0x12bc25985310fba 0x184c31c85ff0bf6) (w 0x1ab43a1893f148e 0x24dc3a589770dc2 0x9c39a873f0e6e 0x1f8c3f489450fb2)) (q (w 0x170c23f85d50f2a 0x1f6c17380010ff2 0xee44d7891680f7 0x29c58184a912ea) (w 0x4640ff88cf07ea 0xa040db81b10ed6 0x31411240d384d6 0x1b5c4bb8179089a)))) (q (q (q (w 0x1b6c33f86d9125a 0x2d541eb8402824b 0x3e40588057165a 0x19fc353812501a2) (w 0x1b8449b89770e86 0xc2c36b86d90db6 0xf3c0bc84d71456 0x9344c54125889a)) (q (w 0xf3c092824f04aa 0x18f42874225889a 0x16a413282630c26 0x25dc49b8ab90162) (w 0xf5e06885088723 0x32429580d31221 0x15c5aa81e70806 0x1a9c1eb8391018a))) (q (q (w 0x1b844bb87430cfe 0xc2c36b86d90db6 0x5e42268857049e 0x34e47087d1115a) (w 0x253406e80d7063d 0x233a0f3c0090466 0x6cc3b58119014e 0xc7e004826b146e)) (q (w 0x34c1c2c009070a 0x2064112846f08fa 0x28ac47087d1115a 0xab414a844d02f2) (w 0x4543498128844b 0xf7405b8939074e 0x6b42e2899b0ed6 0x8cc51b89110366))))) (q (q (q (q (w 0x12040678295089a 0x86c0fc858a8253 0x100e2b0894d0b26 0x24444cd802b07b9) (w 0x1c1c094827d0806 0xaa432786610d16 0x215c1e98247049a 0x5ac06284d7024a)) (q (w 0x8940678481008a 0x23843e888ad055a 0x5e451580010c66 0x934058402b889a) (w 0x32418f40b184aa 0xe4416480c501a6 0x11bc240847d1032 0x19fc1eb80b1024a))) (q (q (w 0x1b5c36d893712ee 0x1f44456802b1292 0x28ac000863311c2 0x2532015c44d02f2) (w 0x20a2069ca1f0b76 0x4a6360867d07ae 0x14020b5c5c511b5 0xe941d0845d09c2)) (q (w 0x1540b583dd06fa 0x193c383844d0b8a 0x8963a1892d0d9a 0x34c2ef80390ed5) (w 0x24440da8afb096e 0x215c1688129044a 0x4941278255049a 0x1f4445684d7079e)))) (q (q (q (w 0x11340bc8a2b11c2 0x58c40c82610bc2 0xf5c04a8a2e844b 0x1adc33f89d7028a) (w 0x1b6436d89370d96 0x93c41e82af0dae 0xf5a04ac2610bc2 0x1b5c36d83910cfe)) (q (w 0x273c14f431f889a 0x9a434c811307fe 0xaa44c0868b09be 0x44e2e287430d9a) (w 0x9a6177896905e5 0x6d406981350445 0x93408989110796 0x4a418f8961048e))) (q (q (w 0x1f444568179089a 0x11f413085e111c2 0x58c40c885705a2 0xfd4113411384d2) (w 0x54c36b89170872 0x324185859902ae 0x24c06282550306 0x25442b82d10226)) (q (w 0x894237847d0032 0x4140b182611032 0x5e42268a2b0056 0x23843e888ad00f6) (w 0xae00086331072 0x19444b083d70161 0x1cfc49b89770dc2 0x2560bc844d0e6a))))))) (q (q (q (q (q (q (w 0x1dbc089c96713b5 0xe1209ac4b10cb6 0xac47f415785a2 0x1f4441c8095026a) (w 0xae000807b115a 0x157c1dc89af06a9 0xfd403c80a7086e 0x1c0c08c81ff119e)) (q (w 0x9ac14081b70362 0xa64275870280f3 0x1e406e80d704fa 0x26041ee852f06b2) (w 0x2c203cc64f0e0e 0x1de4068893712ee 0xe941d085fb15ce 0x8962e1847f0baa))) (q (q (w 0x1e63ff807910a1 0x18fa113c1b50805 0xdac340832701a2 0x39c05b8ad5020e) (w 0xa040d9886d0e52 0x89c409800915b6 0x9ac15683fb00f2 0xf7432c806d07a6)) (q (w 0x1b6020864f0e0e 0x1b4426822711f1 0x85424b83d3055a 0x91c12a824d044a) (w 0x6342e18945024a 0x12cc25883c7095a 0xacc0828923095e 0x402085d5128e)))) (q (q (q (w 0x5e426b860d07f6 0x269a036c44d08fe 0x25842fd8577048e 0x25dc370877f0c26) (w 0x2aac38687170e22 0xf4c2ea85c300da 0x113423f817909ae 0x6d41628a1e80db)) (q (w 0x205c42a890f0012 0x9ac12a824d042a 0x6342e18945024a 0x248c25983c7055a) (w 0x17544a382b3020a 0x113423f81790082 0x2aaa036c06d1152 0x1b439b8095125a))) (q (q (w 0x5e4020847f0b86 0x8b4317406d889a 0xf6418540798452 0x244049821500f2) (w 0x20dc12c847103f2 0x12cc1e384d707a6 0x287c41988230082 0x564053804b01ce)) (q (w 0x6cc390836301e2 0x9ac15681af0502 0x170c4a287fd0012 0xacc082818d103a) (w 0x12c4036882f128e 0x11fc2ea81791246 0x18341fd8001089a 0x27406888428097))))) (q (q (q (q (w 0x41c50682630462 0xa3c14586130616 0x24dc4bb86e10ca2 0x2dc02587350e7e) (w 0x6cc1b1872101ce 0x1ff440e82810012 0x170c4a2806d035e 0x12cc25882ad031a)) (q (w 0x113423f81791246 0x251c159810504d6 0x18341fd807b0baa 0xb9c015404b85ce) (w 0xae30683fb0096 0x3140ec815512c1 0x2a8c51b404b889a 0x1f7415981050012))) (q (q (w 0x1b8449f863914da 0x9c3ec873f0e6e 0xfec3ed82e7128a 0x17e401581a10c1a) (w 0x1542013c47f0b86 0x135c29884f90742 0x1ce43098aab081e 0x19fc4bb892d0e1e)) (q (w 0x12c084867b0cfa 0x9ac14080c9035e 0xacc1e384af020a 0x251c0c68923055a) (w 0x170c0d082e7128a 0x11340bc847f0baa 0x1622013c02b004e 0xa7407481d31576)))) (q (q (q (w 0x9844eb806310ae 0x22b440c80b105a2 0x1a9c36589370bc2 0x1b5c4bb82f30db6) (w 0x1b60ad82ad1292 0x103a03cc0271279 0x25dc49680b10052 0x258433d867d126e)) (q (w 0x5e402581550212 0x215a014c44d018a 0x55c4a48961040a 0x120423e8819063e) (w 0x324062802908de 0xac0d0826b0502 0x1f4404a8a2b11c2 0x23fc0bc844d115a))) (q (q (w 0x9c03c82e7026a 0x42435f806280f7 0xc7c4b081d9039e 0x28ac062802908fa) (w 0x2c60bc844d012a 0x246c0d2894b1221 0x3bc46f88570c7a 0x1f440bc81a1107a)) (q (w 0x2d6a077c8e1115a 0x12b407786d7126e 0x414134817909a6 0x62c34c40ef8b76) (w 0x9543308129167e 0x49613085e1049a 0x27c12d85370c25 0x4944b086d712ee)))))) (q (q (q (q (q (w 0xa0407784010816 0x2c406480cb01a2 0x4142f0826104d2 0x25409a88ff00f6) (w 0x6843e888ad11c2 0x5e417380270056 0x19f203dc079089a 0xa408483111322)) (q (w 0x11340bc80410096 0x70c2ad88548053 0xa431583430322 0x9ac14080c9018a) (w 0x9c01581a10c1a 0x1ec03c844d05ce 0x3be2f184e28097 0x19fc03181d10211))) (q (q (w 0x3bc36b86db126e 0x60409780d701ba 0x324014846f0032 0xb9c013802b07f6) (w 0x41403d844d02f2 0x135a014c0790096 0x2c41eb809b0146 0x1b1c1e380e913fe)) (q (w 0x18c5b58ad5012a 0x7640e78255021e 0x18341fd89610bc6 0x12c082802b0082) (w 0x11340bc82e700f6 0x1a2c1e2407b80f2 0x194a001c0031652 0x2a2445283671506)))) (q (q (q (w 0x25618983111132 0x10042058af1013d 0x42404a800309ae 0x6f40e981d10aee) (w 0x184c1eb8a2b01d2 0xbb403189f91516 0x19fc37a873b13ae 0x1b7c49b86cb12ee)) (q (w 0x9a403d86d70db6 0x16ec12f8041026a 0x17840b180290502 0xac0d0804b020a) (w 0x1e4226817905ce 0x215c02288188007 0xa616582c70592 0xa4082816300d9))) (q (q (w 0x1cec54e83d71456 0x252436d86df0cfe 0x9c0158003055a 0x1e4226817905ce) (w 0xc0138a7c8007 0x9e2a284fc8007 0x1384014c6670d89 0xdac403893b161e)) (q (w 0x22743e188d10cc2 0x19f41db828a8057 0x14ac53840418d82 0x24b43a18375117a) (w 0x15142bf40458082 0x184c2fd80f90eb6 0x24fc353893b011e 0x1b6436d893712ee))))) (q (q (q (q (w 0x2ac022830b0dae 0xed40a980910126 0x7e425481390772 0x39c05385f50426) (w 0x23445328af50546 0x170c44e87c30f8a 0x46411989030baa 0x2afc14081b30eda)) (q (w 0x15ec004826b0246 0xb9c1fd80011212 0x183400187f101a2 0x24ec0758660808b) (w 0x7d2025c6c10082 0x2344330802b0d5e 0x11c409d402b8f86 0xbf4043823d0306))) (q (q (w 0x17ec2a2802b0286 0x93412a804b127e 0x1f0c3e288d1048e 0xa5448487f1113a) (w 0x243b68119016e 0x138434d402b909e 0x1d6c22b863d161e 0x152c2bf86fd0eba)) (q (w 0x17ec07c89f30a8a 0x24fc3538a470c26 0x1b6436d893712ee 0x114015830b0dae) (w 0x17542e1889d0f86 0x1db405b82331206 0x48c55f82810366 0x15ec427800904d6)))) (q (q (q (w 0xb9c1fd80011212 0x183400187f101a2 0xdd41dc85588057 0x2ac05982fd14ce) (w 0x22f40538183010e 0x261c22788cf01e2 0x10d40b2802b008b 0xa040d9876d0232)) (q (w 0x48c0048abf04d6 0xb9c484857b109e 0x1f1430680010fe2 0x19ea015c3fb0006) (w 0x12e08180410f4e 0x39c07688cf11ed 0x12e025817280db 0x6cc3b681190089))) (q (q (w 0x48c0048abf0502 0xb9c2bd83fb04d6 0x116001860d0fe2 0x1cc2da83f716c9) (w 0x4640538b27018e 0x11bc015804a80f3 0x594036804500f2 0x6cc3b68119086a)) (q (w 0x213c0048abf0502 0x15ec09185c30f8a 0x1fc417380011212 0x18341fd800304d6) (w 0x1160d889ca8057 0x23c14581bf0afd 0xa040db876d00da 0x150c3ad8045157e)))))))) (q (q (q (q (q (q (q (w 0x17f424384770dc6 0x24fc3098a6d0f4a 0x1b64481893712ee 0x18e415e80ad0dae) (w 0x2344135802b049e 0x48c2ea85c3113a 0xfec00089090af6 0x183400187f105ce)) (q (w 0x14e422c845c8057 0x291c3098ac9017a 0xbb417789dd053a 0x1b2c4bb86e113ae) (w 0x17543bc8785126e 0x240a025c2610566 0x86c2a2819d1296 0x2b2412389071302))) (q (q (w 0x234418382df15a6 0x150c159889d0f86 0x1ee0a289d680db 0x21e36b89370d96) (w 0x17f4243847700da 0x984025806d94da 0x1f0c4688187035a 0x48c2ea85c3113a)) (q (w 0xacc3f882e70af6 0x4484802b020a 0xc427860d07f6 0x24dc0de80628123) (w 0x240a025c7790096 0x241c4c0854501a6 0x234416f8ad31592 0x21c159889d0f86)))) (q (q (q (w 0x29b42fe848708ee 0x24455f82610096 0x22743e188d1109e 0x15ec09185d50b86) (w 0x41415987f105ce 0xfec00089090056 0x1ea048c0030c1a 0x17f4243847704c2)) (q (w 0x24dc365893f14da 0x24441e86d70db2 0x48c01581050566 0x24242e185d50af6) (w 0x1fc444e88d10002 0x18341fd800305ce 0x984025806c8003 0x234400481050566))) (q (q (w 0x40d0889d0f86 0x48c2ea85c3109e 0xc3f882e70af6 0x88c11a85a28057) (w 0x150c1b981410442 0x12c53685fd08de 0x28dc03881050566 0x177c0158abf0eda)) (q (w 0x170c2ea857b0246 0x1fc43e187c511a2 0x213c00081a105ce 0xae0018abd0006) (w 0x115404786770e09 0x225c5238a6d120a 0x153c49b8977127e 0x1b5c36c85430a92))))) (q (q (q (q (w 0x170c15e8b230236 0x1fc444e87c311a2 0x1b612782e70006 0x25dc03188af0c25) (w 0x1b455e407b926e 0x240c0d181a70342 0xc000802b0352 0xb442bd89088003)) (q (w 0x29fc482402b85a6 0x5d4330406d912e 0x150c13c806c8123 0x41449b893f0a26) (w 0xb2436b86d91206 0x170c2bd8b23015a 0x4015884f049e 0x1b600187f105ce))) (q (q (w 0x39c0dd818511ed 0x275c031819f0ee2 0x24dc33f8af7117a 0x272418286d70db6) (w 0xb2c16a81051022 0x93c156806d1212 0xb9c000802b109e 0xf2000c0030fe2)) (q (w 0x4418402b8776 0x6b439040018006 0x1f72001c81d0366 0x45201ec7df058e) (w 0x27da036c45b07d2 0x1ff204ac4dd0a4e 0x11dc2ff409b8592 0x28e24386e2813f)))) (q (q (q (w 0x2c62e182bf12b1 0xd1a077c54b0969 0x5b42b740f989ba 0x4963418102821f) (w 0x4a65b285f30025 0x4a209ac491093e 0x1cc03785250bea 0x4d4593813b00df)) (q (w 0x6cc39e81438232 0x7342ab8ae3146e 0x121c23b897e828b 0x17fc07680eb0af2) (w 0x298c49f808f0c26 0x1b5c36c893712ee 0x27620aac5d50b86 0x24dc04780fd01ee))) (q (q (w 0x11dc1f385ff0ef2 0x91404740f78b86 0xd3207ec93714c6 0x146407681578a52) (w 0x1b2434f808f082e 0x14cc30987930f1e 0x17fc24389810a62 0x3dc07e877913c2)) (q (w 0x59c32286ef0e66 0x55456983091592 0x17542e180010992 0x50a07bc1c105ce) (w 0x28dc0d98017001a 0x9ac0e680fd82a2 0xaf41598855020a 0x43c40b80f7055a)))))) (q (q (q (q (q (w 0x1f3400087f705ce 0x20dc48a88a911ba 0x50e02d81e481ef 0x4ea07bc0f71235) (w 0x28da0aac119026a 0x1bf20adc81d035e 0xa743098a4708b2 0x24dc365897705da)) (q (w 0x14020b1c2610baa 0xcbc0d5857f0a6e 0x198449d86130eca 0x24dc4bb87450c8a) (w 0x1dfc0b38175049a 0x17f4592811b0ef2 0x5ce17385d50b86 0x9ac164800901f9))) (q (q (w 0x2b2416f8acc81fb 0x17fc36b847715a6 0x3f4082804b02c6 0x294c2a5854510aa) (w 0x170c000890f02e6 0x22a446e87cd0baa 0x5ce173810f102e 0x12c0c2c0fd0209)) (q (w 0x17f408d824f10aa 0xb9c46e87cd0baa 0xef403a404b902e 0x464237813f0276) (w 0x58c49f81050bfe 0x153c2a486d70db2 0x9e442a80170c72 0x1140da827d036e)))) (q (q (q (w 0x12c2a18897135e 0xb9c087881702e6 0x17542e185110002 0x3f440b404b9152) (w 0xafc42a810500eb 0x12c087c2bd0566 0x3dc41b87f70002 0x12e00086311236)) (q (w 0x5b406781250161 0x20540a2885281ef 0x280437b411b84d6 0x1b24073808e824b) (w 0x4fe0d98a368277 0x177c471414581ba 0x21340da81e715f6 0x190c4f44173901e))) (q (q (w 0x152c2a28ad88317 0x1e34267828a831b 0x64639189650d92 0x12a0e1c1b3002d) (w 0x242000c0010c5a 0x152c2fd404b82ce 0x56a048c5c3090e 0x61442a41cd836a)) (q (w 0x211a0c2c2bd0566 0x2320e8ca8f151a 0xef401a408d8476 0x74e1368b62806b) (w 0x4a20f3c55d1605 0xb1c4d94129859a 0x4d61668134840b 0x29920cfc2b1033d))))) (q (q (q (q (w 0x149c543421384e6 0x5561668154842b 0x22210dc00916ad 0xafc38e40898b96) (w 0x89e18b8860844b 0x5ea114c2f116d5 0x168421f417b8b8a 0x8c62238584845b)) (q (w 0x64211ac5cb0df5 0x14ac53b41918b96 0x8f62e584308477 0x85a122c6af0725) (w 0x173c10a4217857a 0x8a62e58228842b 0x1a5a10bc24b042d 0xcb4207424b87ce))) (q (q (w 0x9a62d4828e84bf 0x2a5a14cc5cb0001 0x267a14fc00b002a 0x172c49b89771622) (w 0x9843548aa0858b 0x3e629380f885bf 0x1d9a0ccc19911a5 0x2b2179c0e301b6)) (q (w 0x11544c040ad849e 0x18c43fb43058a96 0x1f7c11987dc8617 0x11ca18bc2b3057a) (w 0x24fc59a8b1b15a6 0xc7e3c9878b0dc2 0x275c3fa84b90fbd 0x21bc3bc893712ea)))) (q (q (q (w 0x128c24a80e70bfe 0xfb44dd843908de 0x150452387ef095a 0x1fa43f18795063e) (w 0x1f6405687dd0baa 0xcb617385c1128a 0x128c1a1c4950251 0x1d9c1b1c079068f)) (q (w 0x1f7c1358a370366 0x74c3fb832d0566 0x1f743ec80e105a2 0x1fac2e080ad128a) (w 0xcb63f882e70c1a 0x27e430083d10fe9 0x1b5c36c8937127e 0x12144a28b6f0b36))) (q (q (w 0x38413e87d9057e 0x1f9a1b9c2e70fb6 0x150400e83390a52 0x150c4bb86a70c36) (w 0x18e404486d70db6 0xb9c3f487e30f2a 0x2dd435e401d8382 0x252c01e85b90452)) (q (w 0x743ee80d3036a 0x1fc430687f50382 0x11bc4e98998803b 0x15043f783ed1376) (w 0x1b5c36c8977127e 0x7457087dd0c72 0x1fcc1b983170fee 0x1fac18587f1065a))))))) (q (q (q (q (q (q (w 0x24f417387db0c1a 0x2d4c4fc401d8fda 0xa6400e403d89ba 0x17d43d1841c803b) (w 0xc62069c5b50be6 0xeec10e403b8076 0x2cea10ec035068a 0xa642e4430b89d2)) (q (w 0x447843178c1a 0x21921b9c5cb065b 0xa2a1beca370012 0x3b449b82c50a42) (w 0xe463188372870b 0x170415e854d13dd 0xda413188628727 0x12bc116872b007a))) (q (q (w 0xba407380e90af2 0x23a456a8215148e 0xd5437c87550f26 0x144411d8b430382) (w 0x16c44a88c90f76 0x114429585c10baa 0xb9c0bc80011172 0xb9c0768230807b)) (q (w 0x184c257818c845b 0xc7c58b8b251442 0xb9c0bc85c10baa 0x8c61948366831b) (w 0x1a040e4836b0d3a 0x2b540838093049a 0x3c41e7818305b2 0x2a7c237843501ce)))) (q (q (q (w 0x3405b80790232 0x219451b81b30ebe 0xacc433826b0012 0x225446487bb031a) (w 0xb440bc84510a56 0x17041738945101a 0x8b447483931096 0x23ac02d88f30baa)) (q (w 0x3a4257818a8393 0x17045988b17164a 0x219a0c5c2e702f2 0x6940c582b306fa) (w 0xf40e481a10356 0x212c1738945101a 0x17542e084510726 0x23b441688eb00b6))) (q (q (w 0x232444a88b911e6 0x741c880010f76 0xaf4286403d8b96 0x152c17541c98b82) (w 0x23da16cc41308f6 0x2c5a175c4510892 0xb642fe43298962 0x41c12a867d127e)) (q (w 0x17042ea8b31146a 0x24d418442d982da 0x16c1b4c2e713e2 0x99431e437d82da) (w 0x11ec49b86ff051a 0x1e142a585450dae 0x8ec0e08b250612 0x171c2e087bf05ce))))) (q (q (q (q (w 0xdf40d281ab02da 0x1264466437d9686 0x4921d0c3c9078e 0xc4c18888990892) (w 0xc12092c05b0a4e 0x11a420985ff05d2 0x1e4c0b3817514c6 0xda435187490f0a)) (q (w 0x1efc17389f10476 0xe8402d85c10baa 0x171c09284dd0a4e 0xfc40d9831c860b) (w 0x1c40938a1a8623 0x17f43a881050a86 0x6843c285df146e 0x8ec07082d103a6))) (q (q (w 0x24c43df880f060a 0xe84092837d1686 0x13742e385110b82 0x7402d85d50a4e) (w 0x2b4c0778a46824b 0x17f420980ef9592 0x1b0c49f86d70f1a 0x3b404786c1126e)) (q (w 0x22443d988bb05ce 0x171c1aa817f024a 0x17042ea803d0a22 0x12c44aa4125803a) (w 0x3b42248b30824f 0x23da11dc8fd05ce 0x209c46687bf031a 0x175409343058c1a)))) (q (q (q (w 0x3b446882d8824f 0xc1416cc1270f86 0x49c44e43698b82 0x62c47b41279132) (w 0x183441388cd0f7e 0x6ac0d282d906fb 0x18c4175812706d2 0x16c2e0816d0476)) (q (w 0xd40a041278a56 0x5940568425158e 0x8ec17380e1093a 0x49c318805b102e) (w 0x22940c689048477 0x10b20c6c7c911b2 0x152c56584b507d6 0x5d456985fd0826))) (q (q (w 0x1f0c36b877902ce 0x8b41c28b310322 0x175418282e701da 0x209c0c682eb0b82) (w 0x63602d852b0c1a 0x64644c822d1139 0x1f2446c818b1209 0x74c2dd8afe8317)) (q (w 0x2b1442780e10502 0xdf40c5822d1022 0x6840d481ab034a 0x8ec1758191031a) (w 0x18341a98827024e 0x190a093c05b0baa 0x11ec56c8705156a 0x1a9c309826304ca)))))) (q (q (q (q (q (w 0x1b6c4bb8999127e 0x15140c5c6d70db2 0x172c59283090a96 0x22a446e87cd05ce) (w 0x6362e085d502da 0x6340c8c973102d 0x62a0c6c3ed0c62 0x15143e1889d11a2)) (q (w 0x2c944a283090a96 0x17540b682e70b96 0x8820c5c52b0b82 0x155442e8035011a) (w 0x38438084211482 0x241c4088ac5109e 0x2c5c5268b308357 0x6ac228823b82f2))) (q (q (w 0x62c17385cb015a 0xfb40bf8355031a 0xf402d852b024e 0x412093c125003a) (w 0x58c1f68a41146e 0x152c2a288bb01c2 0x2c942a088090dae 0x5e418f89451292)) (q (w 0x230c4228631117a 0x1ecc17385cb015a 0x49409388b51122 0x4962e0803d003a) (w 0x2512093c631106d 0x3b4308416385ce 0x12c412e418b85ce 0x18344138831105e)))) (q (q (q (w 0x49400e8127031b 0x97652089528357 0x24dc07082d116b6 0x1b5c40e87fd095a) (w 0xc240e48945162e 0x20c40bc82e70b96 0x6ac09383ed0b82 0x49601e801d024a)) (q (w 0x107427a80d90631 0x25cc1f889788357 0x2134407800909f6 0xc444b942d984d6) (w 0x2114404800909f6 0x205a182c26b0f6a 0x61615f8631030a 0x13ec070836312f1))) (q (q (w 0xab4426880f0012 0x16c116431184d6 0x1db21b4c8091022 0x270c00481b306c6) (w 0xab4135895301c2 0xd2c0ea828a86fb 0x3b41c2c22d0716 0xdf4258844705ce)) (q (w 0x17540c2831106d2 0x183441382bf057a 0xfb43188190830b 0x41c14281e486d3) (w 0x1b6c4cc867f0d4e 0x172c17389610dae 0xa1627a89e283cb 0x24dc34e82311275))))) (q (q (q (q (w 0x39c083867b0d02 0x248c33084ad0872 0x172c17385d5079e 0x11440f28255049a) (w 0x872118c05b0a56 0x13d4142827d03f6 0x8c423789bb1422 0x14ac22881e5048e)) (q (w 0x20143ff880b00b6 0x20244e488110f32 0x5fc1a483ed0e8e 0x794070825c83cb) (w 0x6141f6826b06d2 0xaf4156803d003a 0x4941598105057e 0xc1f88a40830b))) (q (q (w 0xafc15e81af02b6 0xe2c4b3896c83cb 0x4140c281e4843b 0x49601e81250566) (w 0x240a0c2c631121d 0x23e42ea8185045a 0x20cc45f801d00b6 0x12e4070870083cb)) (q (w 0xafc08288511026 0x243c11d82b3057a 0xd540c2890308a2 0x16c58c817f0b96) (w 0xfb445f801d0c1a 0x494419803d03ca 0x8b41c5881e824b 0x3b415a8909030b)))) (q (q (q (w 0x1834447805b05ce 0x231400e88ff0892 0x7960928839024a 0x24dc2f08b7313ad) (w 0x2d3c1b3423192ee 0x16c33f86f512e2 0x166c147423b88a2 0x73c3a1893709fa)) (q (w 0x2b5402085310cf6 0x137c0738613020e 0xf54395843913d6 0xf3c26984d7095a) (w 0x5e4295805b05ce 0x73e12a824d08a2 0xd41a285670445 0x26ec50884f504fa))) (q (q (w 0xab442b81cf08de 0x25841848247049e 0x8ec36d87390f1a 0xad448481791236) (w 0x22b447089110a56 0x22dc1f688c50fa2 0x5fc1a482e70c1a 0x7401e81e5024a)) (q (w 0x50201ac1251072 0x6ac20f403d81be 0x49636b830881bf 0x2ae20a0c8650465) (w 0x251458981710b36 0x172c228817900b6 0x6dc3af417f849e 0xb2454f82810362))))))))) (q (q (q (q (q (q (q (q (w 0x8cc425817f101a 0x24dc33f89710192 0x1b5c36d86df01ce 0x225446489491662) (w 0x23a4228817904d6 0x5fe2ea805b045a 0x212c4068afb0281 0xdcc0bf82bd057e)) (q (w 0xa6445c88eb105a 0x25ac477414185ce 0x184c4fc81bb0aee 0x25dc2e5826100c6) (w 0x5e418486d7126e 0xacc14c88eb105a 0x740a0810505c2 0x18e1c885d5006a))) (q (q (w 0x4920a0c4ad12b9 0x6ae4ba817f82da 0x48447e83ed0322 0x245429481c105ce) (w 0x73440e41219186 0x4860908836839b 0x106420d80d30b7d 0x9ac0da82330a16)) (q (w 0xfb4522828a81a7 0x146c28e83530376 0x291c30984ad0aee 0xc1c36b893712ee) (w 0x215417385cb049e 0x20dc27380d30baa 0x14a455d41218242 0x115445d88990dfe)))) (q (q (q (w 0x9944e980ed075e 0x27e404785790112 0x1a9c36c893f0382 0x185c49b8af90db6) (w 0x93c4f286d712ee 0x18c4090408985ce 0x2d0c1b482d88243 0xfb41a98242839f)) (q (w 0x34c3ff89731462 0x73c0e640d389ce 0xab418280d30236 0x7409082bd057e) (w 0x23f2069c063006a 0x7045a182290282 0x18c448a83551186 0x1ee2e5807a8237))) (q (q (w 0x215440b81b51679 0x1ec36b863914ae 0x175408d84e70c62 0x34c082812705c2) (w 0x34e0318035003a 0x46e1f684d912b9 0x22ec29882e90e55 0x150430084d711f6)) (q (w 0x291c15f84850856 0x18342e689770c26 0x2d0c48241218baa 0x5ca0a0c8bd11ee) (w 0x1cec20b81210112 0x1b7c49b874b127e 0x252458b86d70db2 0x23ec29487bf02f2))))) (q (q (q (q (w 0xafc18840899176 0x22647e8089057a 0x1e4436486a112d9 0x48625880bf0f26) (w 0x12c449b875911f5 0x5044a48b170dae 0x183441382b305c2 0xbac22388ba82e7)) (q (w 0x2220e6c2eb117a 0x8f40a0860d104e 0x175409081cd05ce 0x734173823d0282) (w 0x18cc2c688968113 0x486273851b0486 0x22630683530112 0x1e8c210827d0a15))) (q (q (w 0x9ac2df85f30bea 0xfb442f835509ce 0x5ca044c60d0112 0x18341a9818d0242) (w 0x1b5c55041218566 0xb84418884f00f6 0x252403d86d68283 0x18cc570814102e7)) (q (w 0x48442f835509ce 0x22408282e10566 0x175401a801d0c1a 0x2fa031c0d300c6) (w 0xad2044c4b1043a 0x2d0c46240bf80c6 0x3b456a40d391fe 0x139c28f81bb05ce)))) (q (q (q (w 0x11440bc80d3122e 0x23fc1a988c500b6 0xd4306888f1212 0x34e00e8063017e) (w 0x17cc2fa81e70fa5 0x139c48d826b0b7e 0x23cc1f6885f06aa 0x48630688b70002)) (q (w 0x20f448d8ae110ad 0x217c11883550dae 0x22dc00088f307da 0x34c090810505c2) (w 0x2fc01a860d1072 0x2bb42fe403580c6 0x1704191854b06ce 0x2fe164895280c7))) (q (q (w 0x2c94184854b010d 0xacc17085c10baa 0x1164246408784c2 0x27845368a57148e) (w 0x1b5c3c6829d0826 0x24dc36186cd127e 0xb842e085d50d82 0xf9c4ec40d38566)) (q (w 0x1524382412188ee 0x9ac05f41bb8a9e 0x16c0768184817f 0x734483883711fa) (w 0x230c316860d104e 0xc5c19641858c56 0x93c24788a2839b 0x226c00088ea839f)))))) (q (q (q (q (q (w 0x1b5c49b89d683cb 0x20bc3fe8a5701da 0x203c5a1881483cf 0x88e2d689fa843b) (w 0xb9c01a81850039 0x213c127819e830b 0xd20cfc8f71022 0x9c41aa423d8c5a)) (q (w 0x17ac140885f11a6 0xfb43a3826b0596 0x9740cc8a4084bb 0xdcc1f6814d0e8e) (w 0x6662f5860d04d6 0x1b6c07383f90475 0x11441588aa51662 0xfb402d8907102e))) (q (q (w 0x8c211dc8d71392 0x202455286d70b96 0xfb446b823b117a 0x6640828b5d06e6) (w 0x6141738035047a 0xabc0e74199803a 0x6643158034839f 0x66453c80348333)) (q (w 0x8ee31583728333 0x139c1aa423d806a 0x18b41f6814d10be 0x50402c8172829b) (w 0x217c1aa84e71352 0x18b40a681050bc2 0x74173860d11ae 0x6140cc8035047a)))) (q (q (q (w 0x16603c8568806b 0xe2c4cf811312d9 0x50617380ed0227 0x73a0a6c2e10445) (w 0xb1c3ff417380b6 0x72448741858592 0x5b442a86311236 0x205c163801d0c62)) (q (w 0x20da0ccc6310592 0x18c448d890f015a 0x73e0cc810505c2 0x88e3fe82d11039) (w 0x13fc0d281f31561 0x10a422941f38662 0x14c58980cd01fe 0xba426e861503e6))) (q (q (w 0xd6448a8b610b8e 0x22a42f082e1006a 0x1b2c0b6890f0f9a 0x1b643a186d712ee) (w 0x7452b86db0cfe 0x26dc03d4053906e 0x1b9402985e104f6 0x18dc37f87250d66)) (q (w 0x152c23786e30e0a 0x104c2fe8a6d08f6 0x170436b86d9127e 0x2374563890f14ae) (w 0x17840e7891b1152 0xab40cc810505c2 0x7431883fb0992 0x16e413f899c80a7))))) (q (q (q (q (w 0x33619c8921084a 0x14c13c827b1619 0x14e3168391006a 0x183400085951135) (w 0x23cc44780008333 0xb4440641cf8c1a 0xe4c173884b128a 0xa6447688eb105a)) (q (w 0x20f9c5d50482 0x7cc11ec8f3116e 0x7ce00e80530c1a 0x41413080d313ad) (w 0x2b442782c704bb 0x234448180ed05ce 0x99600e88f7113a 0x17041c981630ffd))) (q (q (w 0xca447c41638baa 0x58a138c60d1632 0x21a0b1c2c9058e 0x25144668899095e) (w 0x414173814d162e 0x5e413885c102c6 0xab400e818d04ca 0xb9c4ba8b7082c7)) (q (w 0x20c448189050b82 0x2c7c3c242658baa 0xab42e085ff05ce 0x25d436b427f8baa) (w 0x2c644868949055f 0x9fe156860d04fe 0xb9c0e489450445 0x5e413f88330b82)))) (q (q (q (w 0xd4420f846f04ca 0xab442f83ed04f6 0x7401a805303e6 0x209c0b141c98c1a) (w 0x14c0f983fb0392 0x21cc48b41638c1a 0x62c47f83ed12ea 0x252436b893712ee)) (q (w 0x242441c88b705ce 0x14c0f982ad02c6 0x58e306801d006a 0x23aa0e4c18b11fd) (w 0x740cc88e90316 0x15920ccc053055a 0x25d42dc83f30116 0x1b5c256823511de))) (q (q (w 0xb9c2e58949162e 0xab400e82790616 0x14c47580350332 0x18343198299105a) (w 0x267a045c16300a6 0x1b6449b893f13a6 0x93c17383070dae 0x12dc066884f08de)) (q (w 0x7441888f7120e 0xd419c8053055a 0x17c01b861a819b 0x28ec1b883e10b22) (w 0x62c47e40378672 0xd5c13d86708333 0x3340cc8037009e 0x22c0b182ad003a))))))) (q (q (q (q (q (q (w 0x9ec21040cd806a 0xce4066819987da 0x22e01a81630116 0x72066c60d0479) (w 0x33419c81990392 0xd40b1808b1212 0x232a045c053055a 0x18340f240cd895a)) (q (w 0x53400088e882c7 0x18341658105104e 0x58c00e808b055a 0x67c418419980a6) (w 0x182413d89b6833f 0x1b5c16f88fb00f6 0x5344a481e7109a 0x41417385e1033e))) (q (q (w 0x7416582d305aa 0x6640458053055a 0x9ec4dd801880f7 0xb2c03d85f90c12) (w 0x14c04582d50302 0x14e25688928033 0xe1203dc6310399 0x1ec4c381630962)) (q (w 0x23a441682e701da 0x73c2ea88270002 0x205a03dc01d0c1a 0xa2c07e893702fe) (w 0x70417380ed10aa 0x23f448a890f01f2 0x34c4cf408b8baa 0x22a446e890f04c2)))) (q (q (q (w 0x22c08282e711fa 0x183441384c9003a 0x246a045c91b106e 0x38c02f40d3821e) (w 0xdb402480af0cea 0x22c024c33906e2 0x1ec1fd835701a6 0x22e01a80190c62)) (q (w 0x24fc145847b14dd 0x152c2a28937058a 0xc2459286d70db2 0x170417380ed02da) (w 0x28c40e981c281f3 0x3e40c8881707e2 0x243c17380ad10aa 0x18c400c88fd1152))) (q (q (w 0x18c448d8511003a 0x3f6045807b024e 0x34e07e863101a5 0x90c027c04f0ce1) (w 0x34c4f384e704fa 0x22e01a807b0116 0x152c3a584410c69 0x255c59286d70af2)) (q (w 0xc7c0bc8b171292 0x22643df88f711f6 0xd41ac801d119a 0x2782069c2e70b82) (w 0x1b5c3c6841301de 0x1b0449b86c3127e 0x1f0c44e8905011e 0xb9c06980ed0316))))) (q (q (q (q (w 0x1834413801d0b82 0x34c138890281a7 0x1834413801d031a 0x3be0e4890881a7) (w 0x2042069c01d01a6 0x7541a540fd86fa 0x3f42238088824f 0x41418882e701da)) (q (w 0x175415982bd057e 0x2263068827003a 0xb9c076838b0515 0x23fc48b84470382) (w 0x183441389091072 0x22402480d281fb 0x7400c835701fa 0x12601a807b0116))) (q (q (w 0x4643d88b4b0ae9 0x2fc0d9876d00f2 0x9740e980e104d6 0x3e40568811109e) (w 0x2274468890301da 0x209c1fd801d11ee 0x162056c2e70c1a 0x2fc237804d0366)) (q (w 0x15dc07081d304d6 0x255c407810514da 0xc7c4a28087127e 0x21342e084af0db2) (w 0x252446688990f7e 0x62c1388393162e 0x7417380ad02f2 0x1754288860d104e)))) (q (q (q (w 0xdc13e804e809b 0x1340c6403793ce 0x13600e80ef003a 0xa3c09385a90459) (w 0xb9c027c38b0516 0x23fc07684470962 0x13404489091072 0x209c0248633006e)) (q (w 0x74306807b0116 0x2c3201bc019006a 0x2bc02f802f005a 0xbe19c837106da) (w 0x6aa024c9750249 0xfb448a819105ce 0x18c401b8391106e 0xd4408d404d803a))) (q (q (w 0xd401b8391009a 0x292026c631021e 0x18f41d9802104aa 0x120c26584cd0212) (w 0x98c4e98af3166e 0x23c4fc80e90b36 0x184c477857d0af2 0x25dc49f867f046a)) (q (w 0x1b7425684b3126e 0x2c5c36b86d90db6 0x5e417385cb0612 0x23243dd889511d6) (w 0x1342ea8299105a 0x8600e8035006e 0x13fc1f0832106e9 0x3c43a081830156)))))) (q (q (q (q (q (w 0x46454f8975086a 0x13743af800d07ea 0x9040d081b30a4e 0x23c450f8a3711da) (w 0x23bc173800910ca 0x4416884b101a 0xdc0268019106a 0xafc15e860d006a)) (q (w 0x84159810504d6 0x17e14c880c80b3 0x5640b08461014d 0xd444d284370182) (w 0x2340af82a480f7 0xfd428f8a3f01e6 0x17c03d85b90b6a 0x414135805906a2))) (q (q (w 0x6401082b3057e 0x183401a8037009a 0x1b5c4ba89048033 0x17041738309128a) (w 0x2dba010c01d1392 0x240c58c890d055e 0x122010c60d0042 0x2724010881505ce)) (q (w 0x274c4974021803a 0x12b449b893f0872 0xc2458b86d70db2 0x11bc132817905ce) (w 0x20d41f680e11376 0x7400c885f06a2 0x183401a8037009a 0xb9c2e089448093)))) (q (q (q (w 0x8441888330ffa 0x217c1a883ed0092 0xdc306804d0032 0x260c18d4021806a) (w 0x2dd407180db04fa 0x1261a883ed0672 0x12b43aa813b0871 0xb9c02cc74f0c6a)) (q (w 0x2d4202fc813102a 0x21e29384dd12ea 0x214c00481290e79 0x21e2e080868113) (w 0x214400481290e51 0xc841738089010e 0x26ec21081a1092a 0x3843e38b59017e))) (q (q (w 0xd441a483ed00be 0x17e01a860d10be 0x1f1c00183431375 0x1ff40ad81af103a) (w 0xaf415f810500be 0x217c02480210566 0xd401b860d0032 0x8615a8019809a)) (q (w 0x12448b80591221 0xfb442f834906a2 0x22dc173800111e6 0xd401b860d0042) (w 0x1e6a000c0191072 0x6627a841d066a 0x2010c62d0001 0x12c40a040378476))))) (q (q (q (q (w 0x209c418882f088e 0x2a44000404d8c1a 0x3b4027405f8042 0x17c47e84470962) (w 0x209c026862b05ce 0x84000801d0c1a 0x243c02c8914803b 0xd441a483ed05ce)) (q (w 0x74315860d10be 0x840008037006a 0x181c06d833c809b 0x1340188b7504fa) (w 0xd441f687470002 0x8401b860d10be 0x18ac41b8035003a 0x12c408940018002))) (q (q (w 0x25ba00ec0ed088e 0x71450e4021888e 0xd6146828f038e 0xde33982bd1389) (w 0x1403881b31429 0x13e06b8212809b 0x35c593806f02a9 0x2d3202cc26b001a)) (q (w 0x29742c9405f8be6 0x21e0ec810680df 0x22613381ef13b9 0x27a045c22709fd) (w 0x2152047c5c30bb2 0x27e42c884f0c52 0x9ac04f8a1f1585 0x2304001815a815b)))) (q (q (q (w 0x2be0c287fd1076 0x1902069c2870219 0x296c55585d70756 0x24b42e185ff0c02) (w 0x28d2074c93f011e 0x15c0c2826b01a6 0x2b2436d86a704aa 0x416d80c9015e)) (q (w 0x3e62a580ac81df 0x6f40e080851251 0x3e41488159011a 0x174c2eb82a7054a) (w 0x17fc4e986010b3a 0x113c22180fb080a 0x24fc04780ef089a 0x2b2436b86d9126e))) (q (q (w 0xb6c0008077015e 0x3240c2826b0b86 0x2b2a03bc0d10196 0x2165668acf0c52) (w 0x4046c0ad0826 0x3be23f808f0192 0x13401f830f1301 0x45c08c81fb159a)) (q (w 0xa9c152865f0f42 0x18042e985d70a86 0x9ac2e180ef0bfe 0x23c03b82db030a) (w 0x1cdc26b80f8807f 0x18041d583a514b6 0x3240c2803f090e 0x175c042403f8002)))))))) (q (q (w 0x22c431488a8809b 0x98c587880701df 0x7640ee808a81f7 0x3ec12d8289020e) (w 0x10040568227009a 0x170c23f84770812 0x198406880cb0192 0x15144d0404d953a)) (w 0x6940c981f50bae 0x32414a80ad09c2 0x117 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,90719507546152),(4,102815948365981),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(12,8634067138275155001545),(14,4686004472810408755225),(16,106390158035981836828803097),(19,881451091183180280332014075940),(20,93997598262078939068661795),(21,71636418715908711663075461),(23,125908377215174),(24,1031445275377049801),(25,71333560125763489279156357),(26,51509978416037945553652839655667793924),(27,1135009372222005309),(29,887299847174111366),(30,66498779238544706290942085),(31,19083535675784221202997808458499786336691666856648358402138133),(32,1029992711341084874621776502806),(34,15839568035),(35,12618536781614682906631),(36,76775239163239239895294151),(37,118477608307068424572575750),(38,6268802212641364253588382861173115847306257514293597590470105393053013083370173931536),(39,7010609527554449784979),(40,128657491853376),(41,11437949715077051179067),(42,102762974726248130400165907),(44,557139515535317968272617586835),(46,9740205152083120300036),(47,8670816494189718904986),(49,20771662145633012813191847728277585928),(53,212522434585259103273066868442397856799337966311882756),(54,10404346509174138716187),(55,7748477227028171650741497444089918),(58,1080987618177818652),(59,17082694298588802065042515789891064260177361543185),(60,4543804501661673148192130451275923),(61,628943363688165658887569506461),(65,14942214005766452543494),(66,311992929976315844850935382032),(67,693273020175810062936724152342),(68,94905362591999278646140963),(69,1459329712890956219718441215371624537158963224065962322486833233289237),(70,284366933288660254036704746178597051837597616462610448),(71,1711436583985127484),(72,14020088513049668526157),(74,107598678076772488548032553),(77,103916398510108),(79,94566456492076),(80,4686035998007800537148),(81,973058653721300481107919749186),(82,128451320029296518781566984),(83,67707963312574717930692756),(86,56826413270773159378550828),(87,7010604990412133564444),(88,14020088513048594620445),(90,309517654397525855717827125280),(93,1860033377093230611),(95,117110539059357),(96,118211594469525),(98,240186966387751270473078571025),(102,12987512252110973108256),(105,6004058761938325241321732308131848),(106,207993875130472236912331505668),(111,8117526774612426465414),(116,1032563192189523913817956401212),(119,15100526659),(121,10604437650),(122,14362591383),(123,309521885305853113591891435542),(124,3813556039796111240182633033474092),(125,65300881114243955411101611159321624580),(130,1523770),(135,1080987614016184381),(143,619035913036677177452637946002),(144,37783433278387097147244564),(148,8043699253277296402579),(153,129207985610916),(154,8302030231502895423635),(159,102815948243077),(161,89464347903039054343880729),(162,102815948316805),(168,131952268255381),(171,12027750070650122330153),(172,1269911),(181,8458014897930527936529354805551140),(184,1062181872851422762905601449992),(185,2048704128861886609078791503609881),(189,1042378157802076468892043608100),(190,1013405584475791494),(194,103916398542876),(196,10920940892388331905032),(201,130869835760325128897200163),(205,124825317342716425280978979),(221,123315045777652445849600045),(229,11678310562),(232,254443782598804387826684152745784087586711423745687568),(233,117109599527069),(235,968389381894365330),(240,49519746698705519699943394595144253476),(245,10920940890739064463368),(246,84628386437713650757304337),(255,986391685037916307),(258,1062952328209211555),(266,1612349146651205673),(267,4237311748179910415010745120905241682000461830),(268,96717644530287597777657881),(269,628940037776913478527738871934),(270,69521130536906402029600793),(271,596749063320563530166000779398),(274,4612222000113721409565),(275,250093812170447533423001124868),(276,69825297080358),(279,812119194395110487953636663304),(280,124829523920987906051129403),(281,125906632155284),(284,1441205211435065373),(289,127008761233573),(290,4828646279136507951862101046492342154197778436),(293,129661795582611912733138970),(299,193133457167108237248782532614),(300,1085464828586475654),(303,102762089264516544027852805),(308,1396183512369315862),(322,990909030104055942),(325,170428463366166),(329,8855401035658917388313),(331,85231594847320716043575314),(335,75566497784037700388667526),(337,855787295844155546),(340,14794640053176776130566),(359,20771662175345689855908208085115150372),(363,130857387581638),(374,1396180759630700585),(375,1396180759630569497),(377,117108861214744),(380,1148522920890466438),(389,132506923606180),(394,767547912445664095210085416964),(396,887298196832829572),(397,109412279795844),(398,950348591616016516),(408,11953868503918762827780),(409,11953940561512800755716),(411,102762974748767778006278164),(414,8707894637617501847686),(419,8154420250116200046739),(422,179226167279687),(423,144294678971646624731815981010409878528006),(425,14362935495),(426,15436677319),(427,15436792007),(429,140204578537530),(430,1582203757426076486034534661431300),(433,4543787170501123152868281863536787),(437,193138594917351635189179219972),(439,1031441426817523846),(452,14942340130748496445506),(454,923326993851793540),(457,309521885785522502704942096409),(458,9298212976966775767068),(459,986377388634980484),(460,1058434982672908420),(462,128657491853447),(465,12986944728738331992096),(468,102762974708232082422341652),(473,2576128492272046993798200480104454),(481,1585320401054588960),(486,10805649540),(491,84628054382809525573066757),(493,1513262256791060552),(494,1513254010118275088),(519,12544200349672429617172),(520,1144037465621479585),(521,1711436585059000380),(537,217903743449146006120916238356),(538,23021148760014644191595623666231735954231065100420),(542,1139539913710534820),(546,2072702),(559,15237582615369187237914),(561,121510733471942),(565,77077802637004480250863794),(569,4237314471934450431324449309025285611068719110),(570,106390158035981287140098077),(572,2048741269480400219812491260272662),(580,1015872),(595,995409880617132168),(603,132506520682669),(605,12913288357932669026334),(606,12913288357932668993566),(607,12913288357382577635358),(610,1008928926708973726),(611,1144037465621479582),(621,1008916273667153945),(633,1053968771944571042),(634,120960574963845),(657,14362271808),(675,193138594917351632440735694852),(680,269902968788186869195566759980),(694,13171970632873933701228),(704,1648386740300103726),(707,1080995317913796782),(715,12544339963460102823956),(721,797232802361991302),(751,95118762942611),(754,16980598910),(768,1711436585126035516),(769,8412674679794329354372),(770,126035128817739415976878100),(775,6936682921528617173025),(780,309511609325692414002767011862),(781,1062975420436611220),(794,1612345298226036777),(797,1825580282690812405835944039596036),(798,14647012050793696116740),(801,15089733908562725355524),(802,15089787958356128956422),(803,29319919527919615060738073),(804,14610172612439680614406),(806,3514709),(807,14351918195407746891782),(808,3547417),(811,3350793),(814,3350797),(816,14462598659850004201478),(817,128452205653178585480462344),(818,2150183033198643116711202311913476),(820,212949263467218820030055710726),(821,127243058301481241373081635),(822,124825206662251983023669283),(823,129358678485806842428817443),(824,8523427203479959142534),(826,8449568162993140826246),(831,3449113),(834,84628386370159656615223316),(835,3219739),(838,3350811),(840,3416349),(842,3547421),(843,129661795582611912733114394),(844,126035018231867610875183154),(851,3449129),(854,3547433),(859,3416365),(860,3481901),(861,3547437),(865,3449143),(868,3547447),(869,3383611),(872,3219773),(874,900808995714924616),(880,3547457),(881,14499618272979467206722),(883,3252549),(890,3449161),(894,33551602663466231138893870),(895,14610298737421724516418),(898,15053020595190753755202),(904,3449173),(906,309517654065484471737709207577),(908,3383639),(911,14757962764753532796958),(915,1144003375592931454),(920,729668911339962396),(925,3514721),(929,3416421),(930,3449189),(933,3383655),(936,963859390498111574),(937,125908377215139),(940,1396172513494917161),(943,954852191243370580),(944,89070240825408),(947,89070240825368),(948,2535603293493636200440489587474482),(950,1008895386771816544),(951,1540282755446382617),(953,8043699253277296517184),(954,446467747433240150984278497232619707695112),(958,1126025815018324131),(963,8634058123378244501636),(971,17114824828),(975,66801232054392092378579076),(976,425883413369146834369548369936),(977,1053968221517553861),(978,14020088509751536091181),(982,138003005153428),(983,1053965472738410592),(988,1135036313747824796),(992,1126024166086426771),(997,77078282319925834136854692),(1010,71333523232275341860118673),(1042,2941239),(1045,17046626368),(1060,2089056),(1070,132506923622566),(1071,1144037465084567750),(1074,89070979162196),(1076,1148542164492017842),(1080,1126004372998037658),(1084,8117414157133615825029),(1087,212522434585249575366793082165420882310329876802019334),(1099,129757876101284),(1107,1071983719807115465),(1113,16912466044),(1129,9224331401442813452422),(1169,2576168112700238546999185020272672),(1172,2150158270771006118228631549427716),(1173,12138353934861957513224),(1174,3416405),(1177,114852638899398225428971549),(1179,3383607),(1183,3416445),(1184,3121473),(1185,309521886338902306919232798752),(1187,309521885637894506920878243865),(1188,11806353092076257116185),(1189,1085493419445690532),(1191,106390084249006641569333277),(1192,102762974748764479068282905),(1197,841837009925958029092501790740),(1198,122060220833990),(1199,37783211971503605842141225),(1201,1126024166355148978),(1208,84628386370172851560062996),(1210,124829523920987905044496425),(1211,3383679),(1213,117112082432069),(1214,15301853284),(1216,2150158270771006118235229424582662),(1217,125907236061347),(1220,1126029114962755762),(1222,7859114700806403817619),(1223,959364587500781715),(1225,1711436583582261277),(1226,103064320593290271475793932),(1227,10920940922624901677064),(1228,1022603459960732930222900887602),(1229,30528955996465789566951449),(1230,1031448573777617060),(1233,14020097521898190503981),(1234,1040449725517078678),(1237,846774598091694228),(1240,8449455560355388473408),(1242,3488888926380724341665799543947323),(1243,124809335447700),(1245,120960709206164),(1247,8456503303),(1248,139642272211003),(1256,1062975421309165769),(1257,1711436584052031539),(1258,122060220317779),(1259,170432825614358),(1263,139653010940059),(1265,8117526774612426276996),(1267,1040457422299799716),(1270,132501620645916),(1272,10920936402532599889928),(1274,14020088509751603519548),(1276,1396172513494843433),(1278,2629913),(1279,3514649),(1281,89464347790447414392070149),(1282,1843264),(1283,84627943648301887787311124),(1284,12544673229832528240660),(1285,102762421346446116274118676),(1287,4612095894377695051836),(1288,120960709206212),(1292,257511175503540295367609548808),(1294,193138595101796555179694358532),(1295,1031427680707649684),(1297,138004548853924),(1298,107598678076773038303813667),(1300,1445703313302896665),(1302,102763306790159455309414420),(1305,959374485387247764),(1306,217897094172621145327458762760),(1307,102815948374164),(1308,26296534932603932393078809),(1310,14020088509750864994333),(1312,8412674679794329493652),(1313,1032256),(1315,14093884498194169839678),(1317,131403183644834),(1318,118211593625623),(1320,1711436585864364092),(1322,103367511405016791560798230),(1325,126035128795223068785541180),(1327,102762974726247580644352020),(1328,106390084249006641368006681),(1331,8154447273364238590130),(1332,9298226489421435977940),(1333,16107159676),(1334,14020097521899197399100),(1338,5111721884059016066188748306882730),(1341,9224227824150619988131),(1344,170161456236168507727740851050985552158726),(1346,7708157486397560741648699153154068),(1353,12544308436063486500884),(1355,9224173766658688598148),(1358,1261056276323049479),(1359,7932942211147155800211),(1363,84628054292737532555853841),(1364,106390084249006641368277017),(1365,12544308438262711230531),(1366,14462819353826145992710),(1367,786496),(1372,51509978354137316664296981290180280324),(1373,65968943141580608305769767914208116742),(1375,1008895386972848156),(1376,10330613578821796044808),(1379,131954079268892),(1380,11806208974137992618001),(1381,554629177676250378731163729936),(1382,72539460291987127899766800),(1383,628911625031406149845175746576),(1389,1026909785482362908),(1390,89464348020128796163465224),(1391,107599010100150317097525289),(1392,132506655170733),(1393,1035916984737120284),(1396,137454121795731),(1397,102763306790157805840179220),(1399,572010484828954649),(1402,9224227824150619857043),(1407,127008761233570),(1411,309520072655024979795983597600),(1412,124808865546388),(1413,846774598091571333),(1414,1031441426146427028),(1415,1769950940862922756),(1417,84628054184646193965113349),(1418,8701686097655643937889455127601172),(1422,120960574709908),(1424,103366039601189),(1429,8701700954451441857841829064736793),(1430,106389051208817216156344337),(1431,106390084249006641569308697),(1433,8080529691580627828893),(1436,586843122830121781702984671252),(1439,118780098020886115820675078),(1440,1144042962843959422),(1441,463918595274252313),(1442,1711498158918041660),(1444,1031441426750709908),(1450,84628386437713650757320721),(1452,959382182841000069),(1454,1080989268317118505),(1455,139650795921569),(1463,11806479210458210877469),(1466,628943061641218731113602236564),(1467,940928126220059082455077322793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c0ee80271301 0x2b425e8107034a 0x167c2d085d10512 0x3242e1808b0b3a) (w 0x20c35882a90e5e 0x34458780cb06d6 0x194454e8661167e 0x1da41b08adc804f)) (q (w 0x12fc2ec83e7141e 0x16c083828901da 0x9c26b8a6107ba 0x2aac1b58b0f167e) (w 0x34406585c3009a 0x1cbc330873b0d5a 0x2a7432787070552 0x21c12240278ca2))) (q (q (w 0x1363288a9d0512 0x22c07684bf0745 0x2c3c59f804d0522 0xde41bd848706d6) (w 0x1a2c3588111004e 0xaa404186610e5e 0x1d1439d830d153a 0x24dc37086510e22)) (q (w 0x1de43c2877f0f06 0x32c0c28295007e 0x416d80af01a2 0x3e4042402780ee) (w 0x23c2ff86010bae 0x140201fc1850b86 0x2cfc4c081a50a8a 0x22a2026c6610b86)))) (q (q (q (w 0x132042c8b10c4a 0x12f4088859d0d2e 0x1ac407d808b09c2 0x198459f872f0d16) (w 0x2b414a82a90106 0x344065836b030a 0x912026c0c9015e 0x1ac407d808b034a)) (q (w 0x20c3308b3f009a 0x2b4042836b137e 0x1e143bf87830e8a 0x10141fe8407007e) (w 0x1dc013844d0886 0x3440658185052a 0x416d80c9015e 0x274c3368928804f))) (q (q (w 0xb94013403f811e 0x2a9c4fe8ac8804f 0x121c07c8600809b 0x7d203bc08f011a) (w 0x7740cd8a250a8a 0x2b4186808783b2 0x2a4c1438283143a 0x1d14081810907ae)) (q (w 0x1dfc37086510e22 0x403b87790f0a 0x20c35882950b86 0xdec1ee4077809a) (w 0x2aa426b80ed097e 0x19f439b8103140e 0x134000847f0c0a 0x2b8c3aa85188117))))) (q (q (q (q (w 0x14c429a88970326 0x2b6c2fe81b50a86 0x61c20985d709ca 0x165c326866e811b) (w 0x260424385ff0b4a 0xd3450e808d03ea 0xf5c50381d9010a 0x20c35885c30212)) (q (w 0x3b404786450dde 0x14640ab85148197 0x2b6c0da889715c6 0x150c2998531040a) (w 0x3ee20985d70bfa 0x3f64c084871509 0x1d2c4968a9301f6 0x27c065867b0cfa))) (q (q (w 0xa2414380ed0506 0xb6c05782950b86 0x91c04786450dde 0x7042e780fa8197) (w 0x2b6c0da889715c6 0x175c2fe8543040a 0x2a4c04f80fd0826 0x1c643a5892d0ede)) (q (w 0x32c081867b0cfa 0xb6c05785c3048e 0x23c25d86450dde 0x2b8a065c2a90e5e) (w 0x76c2a188970a2e 0x139456d85fd0342 0x61c20985d7011a 0xa0c50e834d01fa)))) (q (q (q (w 0x281c04f8289050e 0x2a4c081810907ae 0x1d2c496867f0ede 0x1b5c36c86db0e32) (w 0x23c25d80cb061a 0x1dc32286ef0b86 0x1cbc32787070116 0xb6c057804d0552)) (q (w 0x2360c280270002 0xa9457085f11239 0x19ac28b81e915c6 0x2602065c18704d6) (w 0x16ac27281210752 0x21c56d80cb0b4a 0x28741a6809f030e 0x3b414181d903ba))) (q (q (w 0x281c5498289050e 0xc34081810907ae 0x1b8432887110e8a 0x1de43c2877f0e96) (w 0x1bbc0458077011a 0x191439786b10e0e 0x170c15480830c9e 0x2bc0268185052a)) (q (w 0x9e013800105b6 0x9c3ea86250f99 0x11dc12540278002 0x18c448e40778bb2) (w 0x22e2f880879216 0x1134043c849010d 0x152c300408d8002 0x23c2098981090e)))))) (q (q (q (q (q (w 0x1d603a89068197 0x2982013c08d004d 0x9a046c6050e6e 0x1862013c2e305ca) (w 0x1aa07bc0f70b4e 0x4b404e801b0762 0x1c5c32886950212 0x33c05886010b2e)) (q (w 0x3ee07b80430916 0x27400d83ad00d5 0x1c44084812d081e 0x1e143bf86510d2a) (w 0x10c24580cf01f6 0x165c058401b81ee 0xc3436c892d127e 0x6e24580cf0036))) (q (q (w 0xa1c27c832f007d 0x19fc38880ff082a 0x1a3c34981e90176 0x3e415280ad0216) (w 0x25c1638871025a 0x21412b809f013a 0x26fc067826b0b86 0x4245860105b6)) (q (w 0x174c172801b089a 0x2c42eb85a70b4a 0xc019403f804e 0xb1c43880c301ca) (w 0x180401f85d30a86 0x48c16d83fb0162 0x9c40e82470916 0xce2f8883a8007)))) (q (q (q (w 0x1a54095810b10e2 0x440e80030f0a 0x9c24580cf05b6 0xec44ca84148007) (w 0x169c2eb85510756 0x23c05886010196 0x105201fc48b0b86 0x4ac096806d10fe)) (q (w 0x1e143bf86950e22 0x214154868b007e 0x33c2e1800304aa 0x6c22689bf0916) (w 0xb940008295004e 0x174c438809e8007 0x24fc09580b10216 0x17201fc48b0d22))) (q (q (w 0xc186401f803e 0x6c226803f0db2 0x9c06782db0002 0x4302803e8007) (w 0x8ac186401b819e 0x9c00d86d90006 0x18a4408400385b6 0xb2440d801b902e)) (q (w 0xfe077889c804f 0x93c411879d042d 0x216424883a80d7 0xc127800108fe) (w 0x276068825e812f 0x2b62cf818f0521 0x61c52586211075 0x1ccc25f8337167e))))) (q (q (q (q (w 0x29843228661095a 0x1c4439d8a9d1556 0x1e143bf87830ca2 0x113410085c305b6) (w 0x1ac2a786008197 0xa92035c5c3011e 0x26c13582db0196 0xd72019c033010a)) (q (w 0x10bc206810701a2 0x110c07685d114be 0x1944388803307ca 0x1de43c2877f0e32) (w 0x4172809700d6 0x93c11582530b86 0x404240338006 0x2984074871e812f))) (q (q (w 0xb9404b844d08fe 0x23c36f873b0002 0xcc18686d9127e 0x3a40a7871e812f) (w 0x32e226847f14c2 0xc4c371848701d1 0x12ec52a872d0e5e 0xb943b780ed0ba2)) (q (w 0x110c49f808f0002 0x1a4590820a81df 0x1b9c0f48333165a 0x174c37f865d054a) (w 0x15340dd80c901a2 0x2aac2ff8a5b0a9e 0x3bc23f80b50c0a 0xb6c04d80970886)))) (q (q (q (w 0x1adc36b871904d6 0x23c36f873b125a 0xc3436c893f0f4a 0x25e00185c30066) (w 0x13451a80c901a5 0x15c18686db0d4e 0x77c0d18642809b 0x3fc052828700c2)) (q (w 0x134227840507b6 0x260405d870900ae 0xfc08587050dc6 0xb6c0008027054e) (w 0x19fc36e86d704d6 0xb8c18686db0d4e 0x1e94047848705ca 0x24fc04589bf012e))) (q (q (w 0xc019830d0db2 0x1462030c0010b86 0x113c1a6852d0382 0x1d6c55d804d0b02) (w 0x1bfc4c086eb0eae 0x15342ce85a50dc6 0x18458385ff0a9e 0x1d2c17182e50176)) (q (w 0x23c36d86a70dae 0xfc4df80970f4a 0x22c01382a70216 0xcc18686d9127e) (w 0xb6c00085c30006 0x1cec00080cb04d6 0x1b6449f808f0dbe 0xaa2026c033061a))))))) (q (q (q (q (q (q (w 0x12ec51a872f00ae 0xb8c172876f01da 0x2a7436b87190002 0xc3436d867f0886) (w 0x121c2a78b0680c3 0x23c030409b8b86 0xcc18686d9127e 0x622030c04d012e)) (q (w 0x1b9c199805b06c2 0x15340dd86430dfe 0x135c02a8aab14b6 0xf5c030847f016a) (w 0x25c0268443153a 0x1b6c353867f125a 0x1e9404786df0e76 0x170c18686d9127e))) (q (q (w 0xce00180330136 0x295439683130dc5 0xb943b780ed0976 0x2872026c4430002) (w 0x17407f82870336 0x1c5420a844f0666 0x1a1c587865500da 0x1914330864f0dd2)) (q (w 0x824103806500ce 0x4ac09681470406 0x1dfc32886950e22 0x33c2e187790f0a) (w 0x105202ec22b0916 0x19fc38880ff003e 0x195c07b8693089e 0x8240dd814b025a)))) (q (q (q (w 0x2c4300806b0b4e 0x26fc01f805d011e 0x33c14a85c30002 0x93c12980330916) (w 0x113c332401f8006 0x169c2cb803f082a 0x4b404780b100ca 0x1524348892d127e)) (q (w 0x26c58386d90a9a 0x170c000801f061a 0xcc24580cf0006 0x12fc1c1805c803f) (w 0x93c322873300d6 0x10c18682530456 0x23407b86d9029e 0x400f844d0c0a))) (q (q (w 0x122c0678003052a 0x3b407b40038066 0xe01980030886 0x18f410780230419) (w 0x1de43c280bb0d76 0x1e940518600803f 0x7e2e1801f011e 0x6ec04780770f05)) (q (w 0x40bc80848067 0x2c3c05687688087 0x176423b80d1167e 0x11c02681d10096) (w 0x1c6432887110ede 0x1de43c2877f126e 0xb8c0bc81750b86 0x3b422183e5084e))))) (q (q (q (q (w 0x10c001404b8ba2 0xdec1c3804a8087 0xaa4189872f0976 0x1c643b7804714aa) (w 0x5d40b380010ef2 0x110c21382e302f2 0x1a2023c5d101da 0x8e107820d0046)) (q (w 0x1ae4336878113e9 0x68c0de820d0d6a 0xcc2e1801f04c6 0xa9c152810b03d2) (w 0x26fc1358027007e 0x198439784bd0116 0x26fc15486490c8a 0x8c0de81f6803f))) (q (q (w 0x18042d484870522 0x8e2e187a50bfa 0x153c56686311595 0x1c8c36486bb0046) (w 0x1ac432c84bb0ede 0xaa4041864f0e5e 0x1e9404785d101da 0x7c02389bf0b86)) (q (w 0xa5416d800105c6 0x5e40ba816702da 0x7e02180030606 0x2afc57a8b0b152d) (w 0x9ac31388110f8a 0x1cc43c402394f6 0x8c04f4027893e 0x9c3934023830a)))) (q (q (q (w 0x7f45998af51682 0x242c42c881b14f6 0x61413582a50046 0x30c06e87268047) (w 0x127c039821b027a 0x216440d8b410012 0x17c42f985f51216 0xb6c0114033830a)) (q (w 0x5b40bc801f0066 0xe000800302ca 0x7e06e81b70501 0xaf415f80010045) (w 0x1f92011c2db0006 0x168c0d980ab0056 0x1f143b687af0306 0xfe15e809e8057))) (q (q (w 0x7f40fc86270055 0x4bc098803f14f6 0x2ccc57a81170046 0xab415382a50002) (w 0x6c13582db0006 0x9a00dc003057e 0x2bd43938b4102fa 0x29ec0fe81f91666)) (q (w 0x1f5c48588591036 0xb6c00082a50036 0xaf415f82ad04d6 0x6cc1c6401b8006) (w 0xa8c09781190502 0x2d040be800903f2 0x1f5c48588591036 0x17c42f985f50066)))))) (q (q (q (q (q (w 0x9ac16d80010036 0xc15e82bf055a 0xaf431288548037 0x18940a840238006) (w 0x6cc3128016804f 0x29ec57a8027146e 0xb6c00182ad0046 0xafc4f688168047)) (q (w 0x1c9a011c0030046 0x206c53d8af5028a 0xb6c000802310b2 0xc15e82bf055a) (w 0x9e06e8b0a8047 0x2bc23c8375118d 0x2ac015c0e70be2 0xed41dc81530306))) (q (q (w 0x1e409c81a11226 0x4642ef804f143e 0x1cc013872701ae 0x216440d8b410012) (w 0x8c2f885f30bea 0xaf400d84c9089a 0xab417f8301057e 0x9ac16d80010006)) (q (w 0x431388e48007 0x65c0db8a968037 0x3242a6828111aa 0xf1c15e808d0c02) (w 0x1cdc49f847f0f6e 0x8e0bc844d0786 0x1e8453d8027152d 0xb2457a82a50046)))) (q (q (q (w 0x20403f807d04d6 0x1edc1c0837f06ee 0x234400088e50be2 0x33c04640238036) (w 0x5e4011880b057e 0xc1e3801b11a2 0xb74082400385b6 0x2b434c40038006)) (q (w 0x29aa00dcb3f161e 0x8e00180010c4a 0x161a019c4810255 0x16fa01fc53f047e) (w 0x18ac535404389e6 0x40118047923e 0x3ac25f40038006 0x1cec147872f1552))) (q (q (w 0x1b6436f893701d2 0x16a42ce85d90dae 0x5e423f89470612 0x28a2011c0030002) (w 0x5e44a383090b52 0xf0c011404b8006 0x5e418486df0e76 0x13631288368047)) (q (w 0x18d2027c92b06cd 0x8a02ec9f9104a 0x241c011c44d0006 0x241a030c6270c4a) (w 0x18431386250096 0x196312881680c3 0x16608c813500b1 0x8a030c0610f2d))))) (q (q (q (q (w 0x188c03040238096 0x27e441285188097 0x7042e785af0b56 0x33c2e1895a80c3) (w 0x1a6378836680cf 0x8c035c62b123d 0x402586311216 0x8e0258001123a)) (q (w 0x103c1e183270629 0x24dc496873915d6 0x281c33d867d0cfe 0x11fc0bc8003018a) (w 0x2b044f887748097 0x1a943798255049a 0x6840b58a190cfa 0x12c19280c90502))) (q (q (w 0x8c156800300b6 0x1b52036c47f02f2 0x12e06480d70096 0x2d74461806d121d) (w 0x24013804b0466 0x109c1358023055a 0x20dc42a8075102e 0xaf415f862709b6)) (q (w 0x43c011406d8046 0x8c15f807480e7 0x5ac33e810680eb 0x23f448781a101da) (w 0x11fc0258a370466 0x136c02d807502f2 0x9ac15680270012 0x230c01182bd10aa)))) (q (q (q (w 0x8c15f8837102e 0x1ca025c06d00e6 0xaf442a406d8c4a 0x17c02140738046) (w 0x10e004811907ea 0x10c30f861d114d 0x54400b823315ea 0xab401380090be2)) (q (w 0x12c039802304d6 0x41401182bf102e 0x10e31280230566 0x31c1fb84a70251) (w 0xbe405980ab01ea 0x2bd403c843505f6 0x54400b8a370232 0x12c2f883fb0f9e))) (q (q (w 0xab403980270012 0xafc40b826b0046 0x189403680430046 0x1e5c01182b3020a) (w 0xfcc26184388087 0x10e31180428097 0x1b615f82b31001 0x46457a8b5f0555)) (q (w 0x231c0b5804080e7 0x87c15083750056 0x39c22688590fae 0xed40c180ab123a) (w 0x31c5a081530772 0x4dc03985b50bea 0x10d4237891302f2 0x8cc0d0805f1216)))))))) (q (q (q (q (q (q (q (w 0x177c08c805900f2 0x24013872701ae 0x247c15e88591076 0x8c156800307f6) (w 0x4091826b0fae 0x10c48e40038086 0xe001862b0002 0x206c01182bf008d)) (q (w 0xe02180010006 0xc43a82b3008d 0xe00080430046 0x17f2011c35f07b9) (w 0x24dc49f8a5104d2 0xae18486d70db2 0x2cba020c5b30f95 0x2dba021c103149a))) (q (q (w 0x11e16e8a3d1282 0x16fc155819d11a5 0x166163826b146e 0x56407981530271) (w 0xb34139836280bf 0x1de2f7846c80eb 0xe4a03ec5ed1311 0x6dc18d407f8bb6)) (q (w 0x216a040c9e70362 0xdc446883f056e 0x20e1278836806f 0x1402042c1b10639) (w 0x8642d286d90e86 0x17040d4854d0726 0x2160db80848117 0x2082046c2dd0eb1)))) (q (q (q (w 0x25e443883f0352 0x28da04dc001107d 0x36403a409f81b6 0x28e2958ade80eb) (w 0x21ea052c5f3023d 0x1a1440140ab8d0a 0x2be5a18882815b 0x6dc3b083f115d1)) (q (w 0x23d400187fa8163 0x153416740b58002 0x24fc54240bb8b86 0x220a062c5c3125a) (w 0x39c08140c793aa 0x12b433e80cf018e 0x5bc2268737129e 0x170c062895100ce))) (q (q (w 0x19e067844d0916 0x2f40808023085d 0x1c243968115097e 0x175c38286e30d1a) (w 0x2641d3859d0b4e 0x24cc04785ff0292 0x1dfc019812d1326 0x19c38b87110d2a)) (q (w 0x19f439b84d7129e 0x21f443b80c50e36 0x113424580cf0b86 0x15142fd402382de) (w 0x9b43b040338bae 0x8dc2c9406784de 0x1bc41b281cb07a6 0x2dd44cc834910ba))))) (q (q (q (q (w 0x984178888310be 0x16c228885b15de 0xc841f885f30a7a 0x186c4d880b110f6) (w 0x9e413a81b113a2 0x1f84274830b0aa6 0x18344158a05110a 0x2dd4057408f9042)) (q (w 0x19c4b140999112 0x107c232809909ce 0xce43d1887b07de 0x19e50287e10682) (w 0x1084584836f0a15 0x18cc410808f00ce 0x17e450287ab0c1a 0xea033c4891486))) (q (q (w 0xab405f82a5032e 0x2d5459784731006 0x1c64328893f0e6a 0xbdc17a87230e36) (w 0x74216885b05b6 0x21f443b84b115de 0xf8c2de87ab0f52 0x3b422383f10b6a)) (q (w 0x148c52183ed1106 0xfb403388870912 0xee3f08a05110a 0x2ab42a686d10585) (w 0x2d5423985fb165e 0x1c64328893f0e6a 0xbdc17a87230e36 0x12c4577801d085a)))) (q (q (q (w 0x3b42e88a430baa 0x17043d4887d10ee 0x11bc3f08447110e 0xfb4441803b084a) (w 0x1224502888507c6 0x284521403b80ce 0x14c523408f955e 0x220c49b897707da)) (q (w 0x20fc4d189b50ef2 0x27437e405385e2 0x15422c81f10c76 0xa6c0448613148e) (w 0xbbc17689f9053a 0x24dc36589770e22 0x113453687790efe 0x9842ea85c308fe))) (q (q (w 0x19ec056405585e2 0x21ec4cc80c901c2 0xfb4443804900ce 0x20ac01b805310be) (w 0x2bbc44182f104c2 0x152024c7e110b6 0x14e3d488770046 0x122402980491101)) (q (w 0x20ac3158037107e 0x222c3128a050fc2 0x20845578a4310b6 0x12145a28044806f) (w 0x38c06d88030ec2 0x16cc039404981c2 0xee41e085070272 0x46405384a914d2)))))) (q (q (q (q (q (w 0x9ac06b81ff153e 0x28244c140538592 0x26c43b080c904fa 0xb2400f871100a6) (w 0x29b440188830efe 0x11fc2268023011e 0x18ac24488810b86 0xdc1358a43155e)) (q (w 0x222c50286250fc2 0x226070806680ab 0x1944410899d0155 0x1243b0878509d6) (w 0x32413e80e301b6 0x154044880300ce 0x1263f08aaf0912 0x18c08380b9044d))) (q (q (w 0x1a1405184751626 0x21ec228852b00b6 0x208431a888906a2 0x84441885f0692) (w 0x8c242816f1102 0x1f842ea87a910fa 0x1e1432887790e96 0x1e0c39d877f0e8a)) (q (w 0x217402840219346 0x6e424a84a3032a 0x2545ac841f1112 0x2fc410803b1482) (w 0x156443883f01c2 0xdb403d858f05ad 0x21ec190806386a2 0x254540817b1112)))) (q (q (q (w 0x21f443b8821012e 0x221c2a685c10f52 0x113423f8745107e 0x23c44186250fc2) (w 0x200c16480551102 0x268c3bf87450042 0x12444385c10a9a 0x290c24485d5155e)) (q (w 0x222c3128037107e 0x34400d4021940a 0x1984364892d15d6 0xbd40bb87230e36) (w 0x3b4323876f05ee 0x175425883e5003a 0x6e23f85c30b96 0x9f40228b391305))) (q (q (w 0x14c4d887610192 0x220413587e1003e 0xc840318888803f 0x1dfc3a2817b012a) (w 0x153405d85fb10f6 0x220c00f8887012e 0x170c23f844d0036 0x1ea443e88771102)) (q (w 0x1f8441f85d50c56 0x107a00fc8210c4a 0x153401d80550ada 0x22407088870b82) (w 0x20fc2ea8821003e 0x8415682c11006 0x1224557883f006e 0x7e502888b1486))))) (q (q (q (q (w 0x1d82010c4eb1295 0xb1c0e9802700ea 0x57c17e402784d6 0x1e7c533898d03f2) (w 0x1ee41dc8051023a 0x36c1f889e30842 0x9ac16387ab0ec2 0x744414037804e)) (q (w 0x277c0ac82db0872 0xfbc2fa805914f6 0xb1c41587e10f56 0xf0420e401d835a) (w 0x1442b38221077a 0x7408f80a50b6a 0xb1c00881fb035a 0x76312802704d6))) (q (q (w 0x7401b80e31615 0x189431582c704d6 0x16c2958068803b 0xcec43d823108a2) (w 0x19c21088870642 0x9e1f682f101c6 0x221c1a8805d1111 0xd241f680670c06)) (q (w 0x28f41188778806f 0x1d8401088870b82 0x9f407080db1006 0xd244108027006e) (w 0xbc4441885f07da 0x7442d8aef04c2 0x7c5218aaf0912 0x222c31287e11056)))) (q (q (q (w 0x14ac331401d940a 0xc94410871300b6 0xd5457088871416 0xd243f0844d10f6) (w 0x14c402e8550804f 0x17ec2d780610756 0x1de45758337081e 0x170c2ea89750e1a)) (q (w 0x260201bc44d08fe 0x7b419b80910066 0x1d34328892d127e 0x11fc2e186350eaa) (w 0x30c153403b889a 0x221c2b08a23067a 0xbdc17a885b0076 0x9f401b82db05e2))) (q (q (w 0x2084444827b04ee 0x3041a4802706a2 0x7c10085d50f56 0x220400d888308fe) (w 0x290c44587e1003a 0x21f43d48489155e 0x291a013c0c910ee 0xcc17882ed0766)) (q (w 0x208444381ed0122 0x25dc328877f10b6 0x240d68021126e 0x1d8438687170e22) (w 0xf8c1fa8a2d01ca 0x7c2ea80c9004e 0x113423f85c31056 0x74440801b1106))))))) (q (q (q (q (q (q (w 0x290c44586250fc2 0x21f43d48489155e 0x8c401402190ee 0x10a01bc2ad05a2) (w 0x1c5c38886510e72 0x784337404382de 0x13dc358863d037a 0x16ac1c486ff065e)) (q (w 0x2bac19b840f0b5e 0x17ec04880330086 0xfd458a87830d56 0x6b44438761016e) (w 0x216c51b82330342 0x8c0b780cf0572 0x170c3d4887d10ee 0x1f84410844d08fe))) (q (q (w 0xbd41a740438402 0x27e401981e305ee 0x70436387830d56 0x19a401d40458a4e) (w 0x85441280348077 0x5a401d857d05ea 0x1144ff8b1503da 0xcac197807b1112)) (q (w 0x282c20785af10f6 0x20ac2ea8aeb066e 0x220c226847f0b86 0x21f43d487e10036) (w 0x39c54f403590ee 0x6fc176828b10b6 0x1a2c14b403b85ea 0xbdc4c082a908be)))) (q (q (q (w 0xcc01d83b3148e 0x1dfc0f685ff0122 0x1c4449b89770ca2 0x175401a870d0e2e) (w 0x113423f85c31056 0x220c1fa80b71006 0x21f43d487e10036 0x14ac027403390ee)) (q (w 0xd2443d805b064a 0xee41da843706ea 0x39c0b283cd0822 0x2a7c59984350952) (w 0xbc442d811900f2 0x22043f087ab05b6 0x287c44383f51042 0x89c014403584de))) (q (q (w 0xe7c145863d161e 0x7a41b586490cc2 0x24c25984af0252 0x60c49185f514ea) (w 0x3c40b2807304b2 0x1e454f843501ce 0xa60d080b70232 0x22240b5807b10f5)) (q (w 0xd244eb805d0d82 0x113421c843701ce 0xdaa022c2610fc2 0x248c114816902ee) (w 0x21f443b8045095a 0x1163f0844d1056 0x2cc3c68a6900dd 0x60c12c86c30bea))))) (q (q (q (q (w 0x10d4078803b00e6 0x46403c8a9f0052 0x34401a804510b6 0x287c0d088870066) (w 0x2dc13785df07ea 0x11fc415862b0f56 0x200c01b8821089a 0x1f8400d88830086)) (q (w 0x220443b887d0f52 0x26aa014c5d50c4a 0xa43b0403384da 0x290c01b80210066) (w 0x1f8400f801d1102 0x12245578a051116 0x277c30789228043 0x1c402f8439095a))) (q (q (w 0xae40114029800e 0x16f417880291006 0x175451b828110b6 0x220c226847f1056) (w 0x21dc43e87a90036 0xa60d987e1006e 0x21ec3b983df06e9 0x16d41f9899b023e)) (q (w 0x208425b8027110e 0x8c15c885b04d6 0x37401680391006 0xdc01080070052) (w 0x74440801b1106 0x290c31287e1003e 0x21dc2448a05155e 0x1e44587a910fa)))) (q (q (q (w 0x107200dc5290285 0x2c0098319063a 0x6200ec39d002a 0x1e1a00cc5b909e2) (w 0xf200fc33b066a 0x9bc4c7402180e2 0x246431289148047 0x20da013c8890002)) (q (w 0x265a014c7f70526 0x14441aa402d80b6 0xde2888356806b 0x9a01cc4e7004d) (w 0x1444279403b89da 0x10e28d8026807b 0x9a022c4ef004d 0x2694013404986a2))) (q (q (w 0x14644b8026809f 0x9a029caff004d 0x19c401340558486 0x176288821c80b3) (w 0x9a02fc07d004d 0x144401f40278102 0x43128726807f 0x3c00680050ec2)) (q (w 0x3c0068005002e 0x360eb843a800b 0xe641ad8005053d 0x9dc393838d072e) (w 0x1cc40b68433000a 0xc6421080c910ca 0x4006875101da 0xc6c18e80030ebe)))))) (q (q (q (q (q (w 0x189c3b6400f800a 0x343a8800f088e 0x4393831d0636 0x5e3b3800f800a) (w 0xbe2030c0390a15 0x141c64063800a 0x1a6002879e80cf 0xe62037c0050639)) (q (w 0x141cb4071800a 0x1d6002831880e7 0x19d203cc00511a5 0x1419e407b800a) (w 0x166002805880fb 0x37a040c0050509 0x1400f4089800a 0x160028084803f))) (q (q (w 0x440fd8009023d 0x216424890a8013 0x9e01380db00b1 0x16602289630011) (w 0x21644280010109 0x32047c8690f45 0x4602480530022 0x212029c0e3027d)) (q (w 0x18c404240918936 0x25624e80848127 0x1312042c4c10109 0x132426340978992) (w 0x27626484aa8133 0x22a050c2bd0431 0x14a4016408b857a 0x29616e8172805b)))) (q (q (q (w 0xfb402f8039011d 0x239431288dc811f 0x5a053c87d0002 0x4e00980150016) (w 0x179400ac001000d 0x2b60538a1c8157 0x151a057c0a70dfd 0x29c55c40b1814e)) (q (w 0x92412880ac814f 0xb400d81eb034e 0x118a00dc1c100b6 0xe6c2b8402d8092) (w 0x98451c40b3871e 0x9bc00640b785ba 0xfc439340bb8b7a 0xb440e980210112))) (q (q (w 0x2260bc87fa8043 0x5b440d80950041 0x59404487fb016a 0x22613787c08043) (w 0xd2037c3f100dd 0x27400e4095803e 0x1c6038807300ce 0x26e312809b10b1)) (q (w 0x1ea04cc1610131 0x215203dcb0d04f2 0x2644ae409b8136 0x2c4a024c049009e) (w 0xfb4024404f82da 0x175c2ec80ae8093 0x1600282808133 0x108204bc15d012d))))) (q (q (q (q (w 0x2dda057c33b01c6 0x1b5c36c8937127e 0x19c039809c817b 0x1ce2e0804680cf) (w 0x2dc40788ff11f2 0xac41ca40c382f2 0x30c3fc40c58566 0x1fcc03987d8818f)) (q (w 0x1c06280c70186 0x3d40af8a67020a 0x16fc011803d005a 0x2741cd846508ce) (w 0xfc421086030772 0x17a011c3fb00ce 0x1fcc3fd85c112be 0x2402016c7f90fb6))) (q (q (w 0x4601d805f0022 0x27e401dc04d1075 0xc2436b89370022 0x5e413082dd016e) (w 0x1084301801f005a 0xacc45940118002 0x41400380010022 0x1bc2108075068e)) (q (w 0x9f413a8023092a 0x6cc0d681b504f2 0x36c03e401188de 0x1a4004401f961a) (w 0x14c2f8807903f6 0xb613582c7146e 0x176c2e082dd1285 0x5e44be8a6b0566)))) (q (q (q (w 0xd043fb800108de 0x74c2ef8a3300ea 0x41431282d101c2 0xf60088007005a) (w 0x1b64028893f1689 0xacc16e8239017a 0xb4082846f00bf 0x19c039897c80cf)) (q (w 0x13401e8a6b102e 0x44312802d020a 0x882008c0070002 0x1a404e83bf0782) (w 0x14c04f807103f6 0x4404d402d858e 0x3b42238a348023 0x4443403d82f2))) (q (q (w 0x5448e40679226 0x121405e8b6e80d3 0x6d404d4071857e 0x11ac04b862080fb) (w 0xfe15382a5007e 0x26a04bc2dd1381 0xc3fb409d840a 0x26a05ec8f11116)) (q (w 0x6cc04d40c585a2 0x33e0d6809a8197 0x26a068c2c70135 0x7ec04d40d38442) (w 0x366100857281af 0x26a06eca7b0135 0x287c04d40df83a6 0x3a6099809a81cb))))))))) (q (q (q (q (q (q (w 0x26a075c3470135 0x27c04d40338066 0x26004809a813f 0x26a02cc0590135) (w 0x8404d405380a6 0xb6016809a8043 0xef406880d701a5 0x20400e85f70776)) (q (w 0x1a200ec5b5083a 0x32c037409b8126 0x3be2f8805881af 0x1e5a04dc8490135) (w 0x2b1c14040f18c46 0x1bc03c80cb0c4a 0x3ce04085bd0b6a 0x3ba05bc2b3016d))) (q (q (w 0x192077c26d01a2 0x243a032c0f301be 0x284404780470b82 0x17c061408f8c4a) (w 0x121415f81230bf2 0x1e8c020896281e7 0x3ca020c06101d2 0x1fca047c04d011e)) (q (w 0x104039c08f00e6 0x26c13680cf008a 0x102022c06501e2 0x202020c0730072) (w 0x104065807380de 0x114078809b00ca 0x1042de80808083 0x3bc0394041808a)))) (q (q (q (w 0x44020810500a6 0x10604d80f10bf2 0x41403680c30fed 0x206415880c6808b) (w 0x34a022c105008a 0x18c059809d0152 0x9ec022803f023e 0x33c07080db0c4a)) (q (w 0x26dc03c819d09d6 0x10404d86230022 0x56403b403f8b66 0xd400c84c30096) (w 0x1e401f85b9001a 0x188c00889b701b6 0x362d980410136 0x66404805d0fb1))) (q (q (w 0xfe36b89370119 0x13401f82390031 0xfe2f789628033 0xce01980d70501) (w 0x1ba00cc0190209 0x16d406880530012 0x31407080328097 0x13603e805e8067)) (q (w 0x11401780190135 0x188c020809b006e 0x17b404a40198c4a 0x26ec50885bf0182) (w 0x16fa022c03f07da 0x6202ec5f10096 0x188c0088041008a 0x3401f805d0136))))) (q (q (q (q (w 0x384019841e801b 0x26c3118011001a 0x26c0088b1c801b 0x9b4137801701c6) (w 0x1a2006c623001a 0x412008c00d0c56 0xfb40258901016e 0x247c01085bd07de)) (q (w 0x3400087fb0022 0xa040728a408033 0x12446389710192 0x1b6c49b867f011a) (w 0x25c48089490dae 0x1fec04d8021016e 0x247c15980191076 0xce000800d0022))) (q (q (w 0x20406d80eb0045 0x4403e80cf001e 0x3400087fb0136 0x7201fc0530032) (w 0xb439380090be6 0x14c01f80bf013e 0x4404d8033020a 0x8ba004c00d0002)) (q (w 0x1b6c03383490dea 0xd04228805b0176 0x231c48089490642 0xacc05b80970842) (w 0x1c9c08280e3015e 0x1fec136826f04d6 0x8a00ec0011076 0xa040728a410676)))) (q (q (q (w 0x11942df80791612 0x740048081092a 0x84008891f0032 0x8e04d8001001a) (w 0x16406e82db00e1 0x1704033402d8bea 0xb4082804700be 0x33c06f881b090a)) (q (w 0x8400e80090046 0x20ec04d8011123e 0x2600680010032 0x11c2e0804d1225) (w 0x26c24280011076 0x34406281051036 0x34008891f0012 0x2f2004c0070002))) (q (q (w 0x2d4003400d8c4a 0x26004800d0012 0x120c17182e5159d 0xac2ec85d700ae) (w 0xaf41c9803d160e 0x2441d824f0a9a 0x247c2e0817901da 0x3600380010ff6)) (q (w 0x24070897b0115 0x24041f6891f0ff6 0x3441d80b50002 0x1c31280010c56) (w 0x33421c400d8126 0x39c48083ed1376 0x16c39d8a35007a 0x28446386df08a2)))))) (q (q (q (q (q (w 0x20ec12782bd00f6 0x34033800901c2 0x5e405a862b123e 0x1c31280010ff6) (w 0x68c056400d8126 0x29c05882e303be 0x16c0b8804f146a 0x93c112817908a2)) (q (w 0x19fc36b89370dbe 0x24fc4e986db0d4e 0xaec24280a10db2 0x1ec13e801e8023) (w 0x15340338011118e 0x1b6449f86010a86 0xaec45884850142 0x2d403580010012))) (q (q (w 0x3440d80930ff6 0x20ec31280070002 0x3631280070002 0x3c1794011902e) (w 0x1df2007c0db01c6 0x3448e401984da 0x7e1f68b48803b 0x8641080010075)) (q (w 0x230a011c0e10021 0x21400e402b8a52 0xce00688f0805b 0x1fda01dc00d1151) (w 0x34461403d801a 0x162de8004807f 0x7200dc5290035 0x17bc00e40418bda)))) (q (q (q (w 0x11616a8010803b 0x10da008c4a50021 0x246a016c3ed005a 0x16f427a4047801a) (w 0x9bc00b80030066 0x29401f404984da 0x12404881790042 0x9ac08280030066)) (q (w 0x9bc00b85bd015e 0x12e001803304da 0x10f2026c00d121d 0x12c0268341036e) (w 0x1284249800b0012 0x9bc00b80030066 0x142a005c04904da 0xcc2dd8341036e))) (q (q (w 0x9b413780170006 0x8403f891a8093 0x414024804d001a 0x21a005c00b04d6) (w 0x6004800b0002 0x2e01980030079 0x4e00e80410025 0x28c37380250661)) (q (w 0x1adc3a180990422 0x2c1c01d86d90906 0xaf4050808b0b4a 0xe4c12781a90a9a) (w 0xc02685c10012 0xf4003808702f2 0x542228021008e 0x7600787608007))))) (q (q (q (q (w 0xa012c0b901a9 0x141400140338682 0x12619f80028083 0xa025c1b10005) (w 0x142c001404d836e 0xc60188002809f 0xa017c02f0005 0x144001405380c2)) (q (w 0xe601c800280a3 0xa02bc07b0005 0x9c0014005800a 0x6600c8002804f) (w 0xa00fc01f0005 0x13402740038ea6 0x36c00e40338066 0x9c017401d81c6))) (q (q (w 0x22400c8074804f 0x4c021835307da 0x14402480d90a76 0xe4019800d00a6) (w 0x240038015004e 0x2243d680128033 0x15400e801706a6 0x5401380190096)) (q (w 0x4e01c8033000e 0x2f400980150889 0xfc40024013801a 0xc4595801e800b) (w 0x104211401787da 0x44140860b000a 0x1602280ab0046 0x28d436d86a70035)))) (q (q (q (w 0x93c15d81790142 0x4c02d80070012 0x28d40c480248023 0xec01f805b12e2) (w 0x5e433f8a9d057a 0x28436d86a71406 0x20c1fd8009000e 0x1c010802b0012)) (q (w 0x4c006802300ae 0x1c0008005008e 0xbc00b80368003 0x8405086df02f2) (w 0x160098009000e 0xec0028011007d 0x3a000c0210002 0xe00380570006))) (q (q (w 0x4006801514d5 0x1144001803e8003 0x1c005803d0002 0xd401680288003) (w 0xc0068001002a 0x3800b0026 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  intro h27 h56 h90 h92 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3964,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1076,Z2124,(R Z3182 u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4070 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u90 Z1339 90) u122 122),Z2342,Z3436⟩,⟨⟨Z568,Z4146,Z568,Z568⟩,Z1609,Z2566,Z3666⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z1880 37),(R Z2830 u56 56),Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3984 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1127,(R (R Z2167 u108 108) u122 122),(R Z3263 u123 123)⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1488,Z2372,Z3486⟩,⟨(R Z649 u69 69),Z1712,(R (R Z2645 u116 116) u123 123),Z3722⟩,⟨Z864,(R u37 Z1906 37),(R u57 Z2921 57),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2224,Z3324⟩,⟨⟨(R u65 Z415 65),Z4109,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1520,Z2414,Z3574⟩,⟨Z704,Z1758,Z2748,Z3775⟩,⟨(R u27 Z926 27),(R u101 Z1940 101),(R u57 Z2951 57),Z3924⟩⟩,⟨⟨⟨Z259,Z4053,Z259,Z259⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),Z3384⟩,⟨⟨(R u90 Z485 90),Z4128,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1557,(R u57 Z2497 57),Z3619⟩,⟨(R u71 Z749 71),Z1830,Z2792,Z3823⟩,⟨(R Z992 u28 28),Z2056,(R u57 Z3118 57),(R (R Z3945 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1092,Z2135,(R u128 Z3200 128)⟩,⟨⟨(R u71 Z322 71),(R Z4074 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u27 Z1360 27),Z2347,Z3445⟩,⟨⟨(R Z572 u28 28),Z4151,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2589 u116 116) u122 122),Z3690⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),Z2856,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2177,(R u128 Z3298 128)⟩,⟨⟨(R u71 Z363 71),(R Z4095 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1497,Z2376,Z3512⟩,⟨Z674,Z1728,Z2657,Z3739⟩,⟨Z877,(R u37 Z1910 37),(R u57 Z2925 57),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1183,Z2232,Z3334⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,(R u90 Z1532 90),Z2435,Z3579⟩,⟨(R u7 Z720 7),Z1765,Z2762,Z3783⟩,⟨Z956,(R u37 (R u7 Z1974 7) 37),(R u57 Z3011 57),Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4057,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1254 57),(R u101 Z2313 101),Z3390⟩,⟨⟨(R u27 Z496 27),Z4132,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1562,(R u121 Z2519 121),Z3641⟩,⟨Z765,Z1844,Z2796,Z3833⟩,⟨Z1023,(R u57 Z2074 57),(R u121 Z3137 121),(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1102,Z2140,(R Z3232 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4079,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u27 Z1365 27) u28 28),Z2359,Z3452⟩,⟨⟨(R Z620 u5 5),Z4156,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3710⟩,⟨(R u1 Z830 1),(R u101 Z1892 101),(R u128 Z2899 128),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),Z2195,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u71 Z368 71),Z4101,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1503,Z2388,Z3524⟩,⟨Z680,Z1734,(R u37 Z2703 37),Z3756⟩,⟨(R u90 Z899 90),(R u37 Z1915 37),(R u57 Z2929 57),Z3914⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,Z1194,Z2241,Z3339⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,(R u90 Z1543 90),(R Z2456 u64 64),Z3599⟩,⟨(R u71 Z733 71),Z1799,(R Z2776 u56 56),Z3789⟩,⟨Z973,(R u101 (R u71 Z2000 71) 101),(R u57 (R u27 Z3015 27) 57),Z3935⟩⟩,⟨⟨⟨Z290,(R Z4061 u56 56),Z290,Z290⟩,(R u121 Z1279 121),Z2330,Z3413⟩,⟨⟨Z532,(R Z4136 u56 56),Z532,Z532⟩,(R u27 Z1566 27),(R u121 Z2532 121),Z3652⟩,⟨Z773,(R (R Z1868 u108 108) u116 116),Z2800,Z3854⟩,⟨Z1032,(R u121 Z2100 121),(R u121 Z3144 121),(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1123,Z2152,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z338 7),Z4087,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1468,Z2366,Z3479⟩,⟨⟨Z631,Z4161,Z631,Z631⟩,(R u101 (R u65 Z1692 65) 101),Z2620,Z3716⟩,⟨(R u65 Z847 65),(R u101 Z1899 101),(R u57 Z2917 57),Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3997 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),(R (R Z2219 u108 108) u123 123),Z3319⟩,⟨⟨(R u1 Z389 1),Z4105,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1510,Z2404,Z3531⟩,⟨Z699,Z1752,(R u37 Z2716 37),Z3760⟩,⟨(R Z913 u84 84),(R u101 Z1936 101),(R u121 Z2942 121),Z3920⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,Z1212,(R u37 Z2291 37),Z3372⟩,⟨⟨Z473,Z4122,Z473,Z473⟩,(R Z1550 u96 96),(R u128 Z2464 128),Z3615⟩,⟨(R u71 Z742 71),Z1818,Z2786,Z3816⟩,⟨Z982,Z2029,(R u57 Z3111 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4066 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u90 Z1325 90) 92),Z2336,Z3430⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1594,Z2560,Z3660⟩,⟨Z777,(R u37 Z1874 37),Z2817,Z3873⟩,⟨Z1051,Z2112,Z3158,(R Z3958 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3965 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1079,Z2126,(R Z3184 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4071 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u27 Z1353 27),Z2343,Z3437⟩,⟨⟨(R Z569 u28 28),Z4147,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1614,Z2577,Z3668⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1882 37),Z2833,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3985 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,(R Z2168 u122 122),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u7 Z344 7),Z4092,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1494,Z2373,Z3508⟩,⟨Z652,Z1724,(R Z2646 u123 123),Z3724⟩,⟨Z865,(R u37 Z1907 37),(R u57 Z2922 57),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),Z2227,Z3327⟩,⟨⟨(R u65 Z418 65),(R Z4110 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1521 u26 26),Z2420,Z3575⟩,⟨Z705,Z1760,Z2753,Z3776⟩,⟨(R u27 Z928 27),(R u37 (R u7 Z1962 7) 37),(R u57 Z2952 57),Z3925⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,(R u57 (R u27 Z1250 27) 57),(R u101 Z2307 101),Z3385⟩,⟨⟨(R u90 Z486 90),Z4129,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u27 Z1558 27),(R u57 Z2503 57),Z3620⟩,⟨(R u71 Z751 71),Z1831,Z2793,Z3824⟩,⟨(R Z994 u28 28),Z2064,(R u57 Z3123 57),(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1097,Z2136,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z330 71),(R (R Z4075 u56 56) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u27 Z1362 27) u28 28),Z2348,Z3446⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2591 u116 116) u122 122),Z3696⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),Z2858,Z3882⟩⟩,⟨⟨⟨Z61,(R Z3989 u84 84),Z61,Z61⟩,(R u7 Z1137 7),Z2191,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u71 Z365 71),(R Z4096 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1498,Z2379,Z3514⟩,⟨Z675,Z1729,Z2663,Z3746⟩,⟨Z880,(R u37 Z1911 37),(R u57 Z2926 57),(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,Z2234,Z3335⟩,⟨⟨Z444,Z4115,Z444,Z444⟩,(R u90 Z1533 90),Z2436,Z3589⟩,⟨(R u7 Z722 7),Z1773,Z2770,Z3784⟩,⟨(R (R Z964 u84 84) u91 91),(R u101 (R u71 Z1988 71) 101),(R u57 (R u27 Z3012 27) 57),Z3930⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2317 101),Z3395⟩,⟨⟨(R u27 Z499 27),Z4133,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1563,(R u121 Z2523 121),Z3644⟩,⟨Z768,Z1845,Z2797,Z3835⟩,⟨Z1025,(R u57 Z2076 57),(R u121 Z3138 121),(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1108,Z2141,(R Z3233 u64 64)⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,(R (R u27 Z1366 27) u28 28),Z2361,Z3454⟩,⟨⟨(R Z621 u5 5),Z4157,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2615,Z3712⟩,⟨Z833,(R u101 Z1895 101),(R Z2908 u116 116),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3993 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1149 7),Z2196,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u71 Z369 71),Z4102,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1504,Z2392,Z3525⟩,⟨Z688,Z1735,(R u37 Z2706 37),Z3757⟩,⟨(R u90 Z907 90),(R u101 Z1932 101),(R u121 Z2939 121),Z3915⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,Z1196,(R Z2244 u60 60),Z3341⟩,⟨⟨(R Z461 u26 26),Z4119,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u90 Z1544 90),(R Z2458 u64 64),Z3602⟩,⟨(R u71 Z736 71),Z1813,Z2780,Z3791⟩,⟨Z974,Z2011,Z3105,Z3936⟩⟩,⟨⟨⟨Z293,Z4063,Z293,Z293⟩,(R u121 Z1280 121),Z2332,Z3417⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4138,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1569,Z2537,Z3653⟩,⟨Z774,(R (R Z1869 u108 108) u116 116),Z2803,Z3861⟩,⟨(R Z1046 u5 5),(R u121 Z2102 121),(R u121 Z3149 121),(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1124,Z2161,(R u128 Z3245 128)⟩,⟨⟨(R u7 Z339 7),Z4088,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1469,Z2367,Z3481⟩,⟨⟨Z635,(R Z4163 u56 56),Z635,Z635⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u116 116) u123 123),Z3718⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u57 Z2918 57),Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),(R (R Z2220 u108 108) u123 123),Z3321⟩,⟨⟨(R u1 Z392 1),Z4106,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1514,Z2406,Z3534⟩,⟨Z701,Z1753,(R u101 Z2729 101),Z3762⟩,⟨Z917,(R u101 Z1937 101),(R u121 Z2943 121),Z3921⟩⟩,⟨⟨⟨Z161,(R Z4050 u96 96),Z161,Z161⟩,Z1224,(R u37 Z2294 37),Z3373⟩,⟨⟨(R u90 Z476 90),Z4123,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1553,(R Z2483 u108 108),Z3616⟩,⟨(R u71 Z745 71),Z1819,Z2788,Z3820⟩,⟨Z986,(R Z2032 u56 56),(R u57 Z3112 57),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4067 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 (R u90 Z1326 90) 92),Z2339,Z3432⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,Z1595,Z2562,Z3661⟩,⟨Z778,(R u37 Z1875 37),Z2821,Z3874⟩,⟨Z1054,Z2117,(R Z3179 u64 64),(R Z3959 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1087,Z2130,Z3194⟩,⟨⟨(R u71 Z320 71),(R Z4072 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u27 Z1355 27),Z2345,Z3439⟩,⟨⟨(R Z570 u28 28),Z4148,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1627 u28 28),Z2586,Z3670⟩,⟨(R (R Z810 u76 76) u96 96),(R u37 Z1883 37),Z2837,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R (R Z2169 u108 108) u122 122),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z360,Z4093,Z360,Z360⟩,Z1495,Z2374,Z3509⟩,⟨Z664,Z1726,Z2650,Z3726⟩,⟨Z868,(R u37 Z1908 37),(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),Z2228,Z3328⟩,⟨⟨(R u65 Z424 65),Z4112,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1525 u26 26),Z2430,Z3577⟩,⟨(R u7 Z716 7),Z1761,Z2758,Z3778⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1971 7) 37),(R u57 Z2954 57),Z3926⟩⟩,⟨⟨⟨Z264,Z4055,Z264,Z264⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),Z3386⟩,⟨⟨(R Z488 u76 76),Z4130,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u27 Z1559 27),(R u57 Z2506 57),Z3632⟩,⟨Z758,Z1840,Z2794,Z3825⟩,⟨(R Z995 u28 28),(R u57 Z2067 57),(R u121 Z3132 121),(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2138,Z3211⟩,⟨⟨(R u71 Z331 71),(R Z4077 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u27 Z1363 27) u28 28),Z2351,Z3449⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,(R (R Z1632 u28 28) u64 64),(R Z2592 u122 122),Z3707⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),(R u128 Z2887 128),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2193,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u71 Z366 71),Z4099,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1500,Z2382,Z3515⟩,⟨Z678,Z1730,(R (R Z2668 u56 56) u60 60),Z3752⟩,⟨(R u90 Z895 90),(R u37 Z1912 37),(R u57 Z2927 57),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,Z2236,Z3337⟩,⟨⟨Z451,Z4116,Z451,Z451⟩,Z1534,Z2437,Z3591⟩,⟨(R u7 Z723 7),Z1787,Z2771,Z3786⟩,⟨(R (R Z968 u84 84) u91 91),(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57),(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4059,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u121 (R u90 Z1270 90) 121),Z2325,Z3397⟩,⟨⟨(R u27 Z503 27),Z4134,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u27 Z1564 27),(R u121 Z2525 121),Z3645⟩,⟨Z770,(R (R Z1865 u108 108) u116 116),Z2798,Z3837⟩,⟨Z1027,(R u121 Z2093 121),(R u121 Z3142 121),(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1109,Z2142,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z335 7),Z4085,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1447,Z2362,Z3458⟩,⟨⟨(R Z625 u5 5),(R Z4158 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2616,Z3713⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),(R u57 Z2914 57),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1158 71),Z2211,Z3317⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1508,Z2394,Z3527⟩,⟨Z689,Z1749,(R u37 Z2710 37),Z3758⟩,⟨(R u90 Z908 90),(R u101 Z1933 101),(R u121 Z2940 121),Z3916⟩⟩,⟨⟨⟨Z156,(R Z4013 u56 56),Z156,Z156⟩,Z1199,(R u37 Z2278 37),Z3351⟩,⟨⟨(R Z465 u26 26),Z4120,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u90 Z1545 90),(R Z2460 u64 64),Z3613⟩,⟨(R u71 Z739 71),Z1814,Z2783,Z3792⟩,⟨Z976,Z2022,(R u57 Z3106 57),Z3937⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u90 Z1316 90) 92),Z2333,Z3424⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4139,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u27 Z1571 27),Z2541,Z3654⟩,⟨Z775,(R (R Z1870 u108 108) u116 116),Z2804,Z3866⟩,⟨(R Z1047 u5 5),(R u121 Z2106 121),(R u121 Z3150 121),(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3980 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1125,(R (R Z2164 u108 108) u122 122),(R u128 Z3246 128)⟩,⟨⟨(R u7 Z340 7),Z4089,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1470,Z2368,Z3483⟩,⟨⟨Z644,(R Z4164 u56 56),Z644,Z644⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2642 u116 116) u123 123),Z3719⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,(R u71 Z1169 71),(R (R Z2221 u108 108) u123 123),Z3322⟩,⟨⟨(R u1 Z398 1),Z4107,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1515,Z2407,Z3545⟩,⟨Z702,Z1754,(R u101 Z2740 101),Z3763⟩,⟨(R u27 Z919 27),(R u101 Z1938 101),(R u121 Z2944 121),Z3922⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,(R (R Z1233 u84 84) u96 96),(R u37 Z2296 37),Z3380⟩,⟨⟨(R u90 Z483 90),(R Z4124 u56 56),(R u90 Z483 90),(R u90 Z483 90)⟩,(R u27 Z1554 27),(R u57 Z2490 57),Z3617⟩,⟨(R u71 Z746 71),Z1822,Z2790,Z3821⟩,⟨Z989,(R Z2034 u56 56),(R u57 Z3116 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4068 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u92 (R u90 Z1328 90) 92),Z2340,Z3433⟩,⟨⟨Z553,(R Z4143 u56 56),Z553,Z553⟩,(R (R Z1604 u91 91) u96 96),Z2563,Z3663⟩,⟨Z788,(R u37 Z1876 37),Z2824,Z3875⟩,⟨Z1058,Z2121,(R Z3180 u64 64),(R Z3960 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1088,Z2132,(R u128 Z3198 128)⟩,⟨⟨(R u71 Z321 71),(R Z4073 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u27 Z1358 27),Z2346,Z3443⟩,⟨⟨(R Z571 u28 28),(R Z4149 u56 56),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2588 u116 116) u122 122),Z3689⟩,⟨Z811,(R u37 Z1885 37),Z2855,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3987 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1132 7),Z2170,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u71 Z362 71),Z4094,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1496,Z2375,Z3510⟩,⟨Z671,Z1727,Z2651,Z3733⟩,⟨Z876,(R u37 Z1909 37),(R u57 Z2924 57),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2230,Z3333⟩,⟨⟨Z436,Z4113,Z436,Z436⟩,(R u90 Z1531 90),Z2432,Z3578⟩,⟨(R u7 Z719 7),Z1763,Z2760,Z3780⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1973 7) 37),(R u57 Z3010 57),Z3928⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,(R u57 Z1253 57),(R u101 Z2311 101),Z3388⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,(R u27 Z1560 27),(R u121 Z2516 121),Z3635⟩,⟨Z764,Z1842,Z2795,Z3830⟩,⟨(R Z996 u28 28),(R u57 Z2070 57),(R u121 Z3136 121),(R Z3948 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1100,Z2139,Z3230⟩,⟨⟨(R u71 Z332 71),(R Z4078 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u27 Z1364 27) u28 28),Z2356,Z3451⟩,⟨⟨Z605,(R Z4154 u56 56),Z605,Z605⟩,Z1659,(R (R Z2593 u116 116) u122 122),Z3708⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),(R u128 Z2893 128),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3991 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1145 7),Z2194,(R u128 Z3304 128)⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1502,Z2385,Z3519⟩,⟨Z679,Z1732,Z2700,Z3754⟩,⟨Z897,(R u37 Z1913 37),(R u57 Z2928 57),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2238,Z3338⟩,⟨⟨Z453,Z4117,Z453,Z453⟩,Z1536,Z2442,Z3593⟩,⟨(R u7 Z725 7),Z1791,Z2773,Z3787⟩,⟨Z971,(R u101 (R u71 Z1999 71) 101),(R u57 (R u27 Z3014 27) 57),(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R u121 (R u90 Z1271 90) 121),Z2329,Z3401⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,(R u27 Z1565 27),(R u121 Z2529 121),Z3651⟩,⟨Z771,(R Z1866 u108 108),Z2799,Z3841⟩,⟨Z1028,(R u121 Z2096 121),(R u121 Z3143 121),(R Z3952 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3976 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1121,Z2143,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z337 7),Z4086,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1450,Z2365,Z3477⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,(R u37 (R u1 Z1678 1) 37),Z2618,Z3715⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),(R u57 Z2915 57),(R Z3896 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u56 56) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1161 71),(R (R Z2217 u108 108) u123 123),Z3318⟩,⟨⟨Z387,Z4104,Z387,Z387⟩,Z1509,Z2401,Z3528⟩,⟨Z693,Z1750,(R u37 Z2712 37),Z3759⟩,⟨(R u90 Z910 90),(R u101 Z1934 101),(R u121 Z2941 121),Z3919⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,(R Z1205 u56 56),(R u37 Z2287 37),Z3359⟩,⟨⟨(R u90 Z472 90),Z4121,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1546,(R Z2461 u64 64),Z3614⟩,⟨(R u71 Z740 71),Z1817,Z2784,Z3794⟩,⟨Z977,Z2026,(R u57 Z3110 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4065 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u92 (R u90 Z1317 90) 92),Z2335,Z3427⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,(R u27 Z1572 27),Z2553,Z3656⟩,⟨Z776,(R u37 Z1873 37),Z2806,Z3868⟩,⟨(R Z1049 u5 5),(R u121 Z2109 121),Z3155,(R (R Z3956 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3983 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1126,(R (R Z2166 u108 108) u122 122),(R u128 Z3247 128)⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1473,Z2370,Z3485⟩,⟨⟨(R Z647 u69 69),Z4167,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2644 u116 116) u123 123),Z3721⟩,⟨Z859,Z1905,(R u57 Z2920 57),(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4002 u96 96),Z88,Z88⟩,(R u71 Z1171 71),(R Z2222 u123 123),Z3323⟩,⟨⟨Z410,Z4108,Z410,Z410⟩,Z1516,Z2408,Z3572⟩,⟨Z703,Z1755,(R u101 Z2742 101),Z3764⟩,⟨(R u27 Z922 27),(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3923⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4052,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1235,Z2299,Z3382⟩,⟨⟨Z484,(R Z4125 u56 56),Z484,Z484⟩,Z1556,(R u57 Z2493 57),Z3618⟩,⟨(R u71 Z748 71),Z1825,Z2791,Z3822⟩,⟨(R Z991 u28 28),Z2049,(R u57 Z3117 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4069 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u90 Z1331 90),Z2341,Z3434⟩,⟨⟨(R Z567 u28 28),Z4145,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1608,Z2565,Z3665⟩,⟨Z799,(R u37 Z1879 37),(R Z2829 u56 56),Z3876⟩,⟨(R Z1072 u69 69),Z2122,(R Z3181 u64 64),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
