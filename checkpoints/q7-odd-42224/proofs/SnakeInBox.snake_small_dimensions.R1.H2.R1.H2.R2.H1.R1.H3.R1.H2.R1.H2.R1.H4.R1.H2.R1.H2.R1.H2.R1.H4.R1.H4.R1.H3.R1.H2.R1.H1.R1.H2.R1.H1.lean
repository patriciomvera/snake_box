import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 9445881521099197104318) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583015338118) (lf 116560447045686) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 99135754527527676485877768) (lf 13134568226422339960868)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 132506252353741) (lf 16040943843)) (node (node (lf 119307280507029) (lf 3408241) (lf 119307280507029) (lf 119307280507029)) (lf 532521) (lf 5973385241) (lf 9372026984762097385646)) (node (node (lf 14966579351) (lf 10201096216) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 9298167940976811344028) (lf 8523800663))) (node (node (node (lf 78582687194285503361908741) (lf 3187075) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (lf 12175328519692063703106) (lf 108203214755541699262988326)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 14698586323) (lf 68727060930605)) (node (node (lf 120407060603027) (lf 3539321) (lf 120407060603027) (lf 120407060603027)) (lf 9224227823600260169882) (lf 1794139) (lf 141303419363561)) (node (node (lf 123705863938201) (lf 109961632350236) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595480224) (lf 140202833862815) (lf 8523833451))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (lf 100344827939109294114897932) (lf 57731273498665)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (lf 3557072917) (lf 119311307415701) (lf 139104396091597)) (node (node (lf 88521223397525) (lf 10200743943) (lf 88521223397525) (lf 88521223397525)) (lf 95509714830349899516968988) (lf 53332555816989) (lf 1007699)) (node (node (lf 8338730055520019054755) (lf 15033172008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734143692805) (lf 123710025212065) (lf 1711436586065690684))) (node (node (node (lf 24740957888517) (lf 3178789) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (lf 1695943) (lf 7047028777)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 9076798002144061571270) (lf 69826438291503)) (node (node (lf 8117414157133615890572) (lf 14227767303) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672815) (lf 123709890977949) (lf 2056403)) (node (node (lf 88253503491431971867082756) (lf 1597492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8412670172895966150788) (lf 6913024035) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 138550679928886) (lf 3288670247) (lf 3288670247)) (lf 128107668906183) (lf 130307766132901)) (node (node (lf 3288604689) (lf 3547567) (lf 3288604689) (lf 3288604689)) (lf 62125695672361) (lf 132505178546321) (lf 9224444023324234498218)) (node (node (lf 972861642219094152) (lf 3506545) (lf 972861642219094152) (lf 972861642219094152)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 62129856946225)) (node (node (lf 53328528793629) (lf 116558433779736) (lf 53328528793629) (lf 53328528793629)) (lf 9371806279240076607646) (lf 69825498701915) (lf 17114783959))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438178) (lf 139650862661696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1925325) (lf 135805726941383)) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 14698569875) (lf 59930162339885)) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 14832853203) (lf 132507057660081)) (node (node (lf 123705863905425) (lf 11543085096) (lf 123705863905425) (lf 123705863905425)) (lf 565315) (lf 9371954918371161194702) (lf 17114833147))) (node (node (node (lf 1630343) (lf 3490065) (lf 1630343) (lf 1630343)) (node (lf 130304812916909) (lf 14228774996) (lf 130304812916909) (lf 130304812916909)) (lf 14832738501) (lf 7047274569)) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (lf 4228309031) (lf 9003002018649834406036) (lf 139104127590573)) (node (node (lf 121506572230805) (lf 1105960) (lf 121506572230805) (lf 121506572230805)) (lf 103916399599773) (lf 53332555767885) (lf 679987)) (node (node (lf 29140078338083) (lf 16912449576) (lf 29140078338083) (lf 29140078338083)) (lf 97926090784102505085681668) (lf 123709622460577) (lf 141304224768221))) (node (node (node (lf 95118293082253) (lf 3457325) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 53331750395977) (lf 132506789388489)) (node (node (lf 118207768879251) (lf 3506533) (lf 118207768879251) (lf 118207768879251)) (lf 450613) (lf 9076798002144061472918) (lf 140203907735787)) (node (node (lf 6375596059) (lf 15033171975) (lf 6375596059) (lf 6375596059)) (lf 106115691405471) (lf 123709890928845) (lf 1728691)) (node (node (lf 94569074278532) (lf 14227767348) (lf 94569074278532) (lf 94569074278532)) (lf 98531217785703672605851654) (lf 15772459235) (lf 69826438225983)))) (node (node (node (node (lf 1597587) (lf 141304358772929) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 116560715481146) (lf 32438747504683) (lf 32438747504683)) (lf 128107668971721) (lf 8707908163813707907236)) (node (node (lf 9731940489) (lf 3162439) (lf 9731940489) (lf 9731940489)) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 62129722712109)) (node (node (lf 32437673631771) (lf 3506547) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559979) (lf 119311441666201) (lf 13577312605488510992464)) (node (node (lf 87046201075363972919787536) (lf 131951596797976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115691421857) (lf 69825364451415) (lf 16577650871))) (node (node (node (lf 11074183301) (lf 3391749) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 14362894422) (lf 1417261) (lf 1417261)) (lf 1925339) (lf 8781695141208057757862)) (node (node (lf 14161207443) (lf 3244369) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 51132995510293) (lf 139104396091627)) (node (node (lf 18143888236565) (lf 3506557) (lf 18143888236565) (lf 18143888236565)) (lf 35738221977645) (lf 16846151899) (lf 9445818464107209818288)) (node (node (lf 2885984291) (lf 12885426216) (lf 2885984291) (lf 2885984291)) (lf 1614019) (lf 1843297) (lf 17114816747))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 16913129596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832738445) (lf 62129454227529)) (node (node (lf 117108525670547) (lf 3318163) (lf 117108525670547) (lf 117108525670547)) (lf 100617327796375) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 121506572181645) (lf 12214919222) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472861) (lf 53332555702301) (lf 2007267)) (node (node (lf 24741763391493) (lf 13087637548) (lf 24741763391493) (lf 24741763391493)) (lf 125908377215173) (lf 9445746397716005126304) (lf 139105067049149))) (node (node (node (lf 918828891648401540) (lf 3211569) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 53331750363153) (lf 1925227)) (node (node (lf 100615985488019) (lf 3424615) (lf 100615985488019) (lf 100615985488019)) (lf 450601) (lf 48934106603593) (lf 140203907735727)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 123709890863261) (lf 16443547861)) (node (node (lf 56628003282983) (lf 15435874356) (lf 56628003282983) (lf 56628003282983)) (lf 8486430125394151096454) (lf 15772442787) (lf 14093884496544365527102)))) (node (node (node (node (lf 4630618117) (lf 141303419248833) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783114616866) (lf 13087801408) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 14026940553) (lf 3375433) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 5704933395) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029098) (lf 123709622395033) (lf 13577312604388730732592)) (node (node (lf 123705863954585) (lf 100066027552796) (lf 123705863954585) (lf 123705863954585)) (lf 141300197630113) (lf 140202833862875) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 16107724912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 6241755205) (lf 1908841)) (node (node (lf 29139004465171) (lf 3424597) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 12544200348022960848916) (lf 139104127639725)) (node (node (lf 51129237020685) (lf 3408255) (lf 51129237020685) (lf 51129237020685)) (lf 68723570810925) (lf 9224371956933029675162) (lf 974947)) (node (node (lf 11476967587) (lf 647208) (lf 11476967587) (lf 11476967587)) (lf 1613893) (lf 12986944727638820388896) (lf 16846119099))) (node (node (node (lf 684626317392527492) (lf 3277089) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 647239) (lf 57731139051561)) (node (node (lf 117108525670533) (lf 3440993) (lf 117108525670533) (lf 117108525670533)) (lf 1107989974220161190) (lf 103367511405016791359471638) (lf 69826572574823)) (node (node (lf 8117288054694580748428) (lf 1105987) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 68725718556701) (lf 2023651)) (node (node (lf 29140078338053) (lf 12214255668) (lf 29140078338053) (lf 29140078338053)) (lf 125907840311429) (lf 6913040483) (lf 139104127525053))) (node (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 101553901283135817486237712) (lf 16040960235)) (node (node (lf 7895918115861830975622) (lf 3211631) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 532533) (lf 5973401673) (lf 140203773452463)) (node (node (lf 10671579287) (lf 10200973336) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 139103053717661) (lf 974951)) (node (node (lf 127005338427555) (lf 102266795671606) (lf 127005338427555) (lf 127005338427555)) (lf 57729259987013) (lf 13134568226422340206660) (lf 140203773386943))))) (node (node (node (node (node (lf 1106053) (lf 9445881518900173848766) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 125356540198966) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 99135754527527676485861384) (lf 130307497681093)) (node (node (lf 5435957261) (lf 3326269) (lf 5435957261) (lf 5435957261)) (lf 62125695688749) (lf 123709085556881) (lf 16040943787)) (node (node (lf 720660063086346376) (lf 3441009) (lf 720660063086346376) (lf 720660063086346376)) (lf 335897) (lf 6510288969) (lf 9372022478413690945710)) (node (node (lf 14966841503) (lf 13087473688) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 9298154428528259072156) (lf 7986798679))) (node (node (node (lf 9463472261) (lf 3195139) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 126456722931776) (lf 129204227498147) (lf 129204227498147)) (lf 1695949) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 1080969475564880016) (lf 14295916691) (lf 62129722466349)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 6376104027) (lf 132507192074449)) (node (node (lf 106113677893777) (lf 13892812828) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231053472) (lf 140202699612375) (lf 8523833435))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 125357748158536) (lf 95119232770189) (lf 95119232770189)) (lf 14027432133) (lf 7584161895)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 121510330671253) (lf 139104396091565)) (node (node (lf 88521223397517) (lf 10201653272) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187757) (lf 68725718605909) (lf 1007667)) (node (node (lf 1351717) (lf 15301640232) (lf 1351717) (lf 1351717)) (lf 55530236715013) (lf 123709890961617) (lf 1711436586065559612))) (node (node (node (lf 42334217805837) (lf 3211559) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 1827023) (lf 132506789404901)) (node (node (lf 47832447000599) (lf 3391845) (lf 47832447000599) (lf 47832447000599)) (lf 4362526773) (lf 8191327264458147414166) (lf 110620845065368920025317422)) (node (node (lf 2214846487) (lf 14228185172) (lf 2214846487) (lf 2214846487)) (lf 96111964126363120197550110) (lf 139103053766869) (lf 2056371)) (node (node (lf 88255274378863047984037892) (lf 13422362676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 7181459491) (lf 9335178535360133824700)))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 139650191573046) (lf 3288670245) (lf 3288670245)) (lf 119310502125705) (lf 128108474179749)) (node (node (lf 5436088337) (lf 3178821) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 132506252353681) (lf 1941613)) (node (node (lf 972865490711134344) (lf 3359091) (lf 972865490711134344) (lf 972865490711134344)) (lf 94905178124558541550600218) (lf 119311441764505) (lf 62129856913489)) (node (node (lf 53328528777241) (lf 117657945423896) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 69825498701911) (lf 17114783927))) (node (node (node (lf 10000375941) (lf 3293443) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064430763) (lf 13423370312) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1794255) (lf 131407143297191)) (node (node (lf 10403094675) (lf 3457357) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 8043744303020015894674) (lf 68726792233005)) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064438813) (lf 16846135515) (lf 132506789224625)) (node (node (lf 123708011454617) (lf 426024) (lf 123708011454617) (lf 123708011454617)) (lf 581699) (lf 8265145767599913156766) (lf 16980599019))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 15033172047) (lf 103915460010125) (lf 103915460010125)) (lf 15906480325) (lf 7047274537)) (node (node (lf 46732801122309) (lf 3359067) (lf 46732801122309) (lf 46732801122309)) (lf 3691307031) (lf 9002984002601856041108) (lf 130307497500845)) (node (node (lf 121508719730843) (lf 11543830572) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021037) (lf 68725987057749) (lf 13651140118577370775602)) (node (node (lf 55528357404707) (lf 17046683688) (lf 55528357404707) (lf 55528357404707)) (lf 97926681079912863791333380) (lf 9445746397716005191888) (lf 141304224768189))) (node (node (node (lf 112710479126669) (lf 3522861) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 62127843418185) (lf 128108541542600)) (node (node (lf 100615985504407) (lf 3539301) (lf 100615985504407) (lf 100615985504407)) (lf 4362526761) (lf 9076798001593970114710) (lf 132507192090799)) (node (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 139103322218709) (lf 9224480056518695862450)) (node (node (lf 125355399856260) (lf 14362001460) (lf 125355399856260) (lf 125355399856260)) (lf 98531217821735768159698950) (lf 15369789603) (lf 14093884496544902529118)))) (node (node (node (node (lf 1597603) (lf 141304224686305) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 117660227125306) (lf 32438613270563) (lf 32438613270563)) (lf 8560262142083443769540) (lf 9003056068993060733092)) (node (node (lf 11879456909) (lf 3211591) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 1728595) (lf 68726792478821)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 105015911211163) (lf 123709622493385) (lf 13577312605488510992432)) (node (node (lf 88521357631641) (lf 139648178307096) (lf 88521357631641) (lf 88521357631641)) (lf 141300197744829) (lf 69825364418591) (lf 860249))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 15033983072) (lf 59926403964965) (lf 59926403964965)) (lf 1053962173398220994) (lf 9076843046387410583718)) (node (node (lf 14161240211) (lf 3342673) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 12544200349672429731908) (lf 132507057873069)) (node (node (lf 15944730714125) (lf 3539325) (lf 15944730714125) (lf 15944730714125)) (lf 35738221977629) (lf 14967070875) (lf 9445818464106941382832)) (node (node (lf 6644129827) (lf 548904) (lf 6644129827) (lf 6644129827)) (lf 1630403) (lf 12986944728738600517712) (lf 17114816731))) (node (node (node (lf 84122371432581) (lf 3326235) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488486540) (lf 17047347326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15906480269) (lf 62129454227497)) (node (node (lf 86321931657349) (lf 3342687) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 52232775721031) (lf 9298240007368015970476)) (node (node (lf 121508719730837) (lf 12483354682) (lf 121508719730837) (lf 121508719730837)) (lf 139100905906333) (lf 68725987057693) (lf 2007251)) (node (node (lf 55528357437477) (lf 13892943916) (lf 55528357437477) (lf 55528357437477)) (lf 117111478853765) (lf 9445746397715736690848) (lf 141304224522429))) (node (node (node (lf 918828892453707908) (lf 3375413) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 62127843385361) (lf 7449976939)) (node (node (lf 118209782145171) (lf 3457383) (lf 118209782145171) (lf 118209782145171)) (lf 450585) (lf 5973401685) (lf 140203773485287)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 139103322218653) (lf 138554908639444)) (node (node (lf 88858040197222780681601030) (lf 16107044916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8486466157489704943750) (lf 1876069) (lf 14093884494345342271550)))) (node (node (node (node (lf 2483200005) (lf 1157564759124345056) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 109964048269376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 8560262142083443769480) (lf 57731273482311)) (node (node (lf 11879587985) (lf 3457353) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 6107619411) (lf 62129722662989)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 1008925627905638600) (lf 141303419363565)) (node (node (lf 123708011454623) (lf 102265050841116) (lf 123708011454623) (lf 123708011454623)) (lf 869299194305052832) (lf 123710025195679) (lf 8389615723))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 90673421238057828838834188) (lf 16913031292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 7315497029) (lf 62129454243941)) (node (node (lf 46731190509587) (lf 3473749) (lf 46731190509587) (lf 46731190509587)) (lf 837769598262853778) (lf 12544200349672429617172) (lf 139104396091621)) (node (node (lf 51131384569877) (lf 3441023) (lf 51131384569877) (lf 51131384569877)) (lf 68723570810909) (lf 1810525) (lf 974931)) (node (node (lf 12013838499) (lf 1695784) (lf 12013838499) (lf 12013838499)) (lf 46734412161093) (lf 123710025212121) (lf 2072701))) (node (node (node (lf 900799099506311300) (lf 3326241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 778319) (lf 7584161865)) (node (node (lf 702645114753925252) (lf 3490145) (lf 702645114753925252) (lf 702645114753925252)) (lf 1107989974220161174) (lf 103367511432038939215052822) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 1597575) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705591) (lf 68725718491165) (lf 2023635)) (node (node (lf 55528894341157) (lf 12482723892) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182341) (lf 7181475939) (lf 9445872513900345131228))) (node (node (node (lf 1433735) (lf 3506485) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 101553901350691461298487312) (lf 15906726115)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 3557105689) (lf 53332287332425) (lf 9372026984762366017742)) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 139103053652125) (lf 974935)) (node (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (lf 57729796874309) (lf 13134568226422340206628) (lf 9445881521099734106334))))) (node (node (node (node (node (lf 1204357) (lf 9408965512754617893054) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 126456051843126) (lf 2751782949) (lf 2751782949)) (lf 110514274869385) (lf 134706081112293)) (node (node (lf 2214731785) (lf 3277119) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 132506252353737) (lf 15772442795)) (node (node (lf 7969714099905612644488) (lf 3457393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 6510288921) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084410014100092207262) (lf 9298167940976408625308) (lf 7986798647))) (node (node (node (lf 10000343173) (lf 3227907) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 131954281152576) (lf 129205167038635) (lf 129205167038635)) (lf 1679555) (lf 131407277777063)) (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 14698602707) (lf 68726792429645)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504365) (lf 104576584825608357357961242) (lf 132507191877809)) (node (node (lf 123708011454621) (lf 116558702215196) (lf 123708011454621) (lf 123708011454621)) (lf 1153027620096835744) (lf 122610245099679) (lf 8523833403))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 126457259802696) (lf 103915728511141) (lf 103915728511141)) (lf 14832771277) (lf 62129454243913)) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 9003002018649834406084) (lf 132507057627309)) (node (node (lf 121506840682651) (lf 10470088732) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187741) (lf 51133398294557) (lf 811091)) (node (node (lf 24741763391523) (lf 15435874344) (lf 24741763391523) (lf 24741763391523)) (lf 55531042086981) (lf 141302345474265) (lf 14020088513050138345532))) (node (node (node (lf 9887797112474236461060) (lf 3522857) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7449600047) (lf 139652339056726) (lf 7449600047) (lf 7449600047)) (lf 1958095) (lf 128108608659657)) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421737) (lf 9076798002144061571222) (lf 110621361578709332567638062)) (node (node (lf 4228128799) (lf 14362001415) (lf 4228128799) (lf 4228128799)) (lf 106115691405495) (lf 121510733455517) (lf 1859795)) (node (node (lf 125905692565667) (lf 647220) (lf 125905692565667) (lf 125905692565667)) (lf 56630687899719) (lf 106993846205060452603936802) (lf 9445872510601273245884)))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 13087752250) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 128106595147913) (lf 9003074085041039229124)) (node (node (lf 5436219409) (lf 3195205) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 8265082710607389065360) (lf 62129722712165)) (node (node (lf 972865490711117960) (lf 3391859) (lf 972865490711117960) (lf 972865490711117960)) (lf 94905178115550791936065562) (lf 123709622509769) (lf 62129856716849)) (node (node (lf 53328528777233) (lf 123155503644696) (lf 53328528777233) (lf 53328528777233)) (lf 35738356260897) (lf 53332690001951) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 3326211) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 14228676692) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1794243) (lf 9076870068535266394310)) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (lf 3959840803) (lf 1744981) (lf 110016382146554406048989228)) (node (node (lf 981886983952621714) (lf 3441021) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860077) (lf 14832853147) (lf 9445818464107210014928)) (node (node (lf 123708011454609) (lf 12214255656) (lf 123708011454609) (lf 123708011454609)) (lf 680003) (lf 9371954918371161129118) (lf 16980599003))) (node (node (node (lf 40134925950981) (lf 3227927) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304812884133) (lf 15302516836) (lf 130304812884133) (lf 130304812884133)) (lf 13758931085) (lf 57731273269289)) (node (node (lf 86321931657363) (lf 3473755) (lf 86321931657363) (lf 86321931657363)) (lf 34638307581975) (lf 9003002017000365523092) (lf 139104127393965)) (node (node (lf 121506840682645) (lf 425991) (lf 121506840682645) (lf 121506840682645)) (lf 106115557073053) (lf 53332555767837) (lf 2023669)) (node (node (lf 55528894275619) (lf 11543150636) (lf 55528894275619) (lf 55528894275619)) (lf 117111747322053) (lf 8302034753247350751392) (lf 139105067180253))) (node (node (node (lf 95118293049477) (lf 3522863) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 62128917192781) (lf 131957033582792)) (node (node (lf 118208171548823) (lf 3359079) (lf 118208171548823) (lf 118208171548823)) (lf 4362526745) (lf 1777753) (lf 140203907735783)) (node (node (lf 6375596055) (lf 15301927012) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 123709890928797) (lf 16980549861)) (node (node (lf 1368103) (lf 15033172020) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 15772475619) (lf 14093884496544902529086)))) (node (node (node (node (lf 873787397950718084) (lf 141304224686273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (lf 7969930299079227113608) (lf 9003074083391570215076)) (node (node (lf 10805715081) (lf 3227975) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 5839167571) (lf 59930565189677)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (lf 138001528610971) (lf 123709622493337) (lf 13577312605488510795824)) (node (node (lf 106113677910173) (lf 10469310492) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744801) (lf 105784551419033653416149022) (lf 206716105719896))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 15301640259) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 12544200349672429731860) (lf 139104127639781)) (node (node (lf 18143888187405) (lf 3359103) (lf 18143888187405) (lf 18143888187405)) (lf 68723839311925) (lf 14698569883) (lf 9445818463007429755056)) (node (node (lf 87650737709102135901454371) (lf 1597480) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1728707) (lf 12986944728738600517664) (lf 17114816699))) (node (node (node (lf 110511187370117) (lf 3522845) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 117661971955796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8707854109071898083468) (lf 7047258185)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (lf 135802505322647) (lf 103367511432038939215151174) (lf 1957999)) (node (node (lf 121508719730829) (lf 12886007872) (lf 121508719730829) (lf 121508719730829)) (lf 864795044787617948) (lf 68725718556749) (lf 2007219)) (node (node (lf 55528894308389) (lf 125355869110316) (lf 55528894308389) (lf 55528894308389)) (lf 125907571875973) (lf 9445746396616225063072) (lf 139104664527037))) (node (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 62128917192721) (lf 7315742763)) (node (node (lf 118209782210711) (lf 3506535) (lf 118209782210711) (lf 118209782210711)) (lf 4362510377) (lf 53332287348809) (lf 131407411994799)) (node (node (lf 12819112095) (lf 85772107743256) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 139103053717709) (lf 2023543)) (node (node (lf 88859811120685952352403462) (lf 16912449588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1646665) (lf 57731139264581) (lf 115457101795695841518534718)))) (node (node (node (node (lf 4630683653) (lf 1157564758318907584) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664867) (lf 13893107776) (lf 96218878664867) (lf 96218878664867)) (lf 8560262142083443753096) (lf 108203214782563847118798918)) (node (node (lf 14027202705) (lf 3490121) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 5839151123) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150619963546) (lf 1008925627905638552) (lf 132507192107217)) (node (node (lf 88521223381137) (lf 105563585773596) (lf 88521223381137) (lf 88521223381137)) (lf 1153027620231151792) (lf 140202833862871) (lf 8389615707))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 17047249022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5167947789) (lf 7047274597)) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (lf 3557187605) (lf 121510330785989) (lf 132507057823949)) (node (node (lf 85837127663781805736280084) (lf 3473791) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 53332555817045) (lf 974899)) (node (node (lf 11476983971) (lf 14227767336) (lf 11476983971) (lf 11476983971)) (lf 55530505183301) (lf 123710025212113) (lf 68726792364093))) (node (node (node (lf 1155085) (lf 3359011) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 123159664394326) (lf 4228259887) (lf 4228259887)) (lf 909391) (lf 7584161833)) (node (node (lf 954846693886673028) (lf 3514795) (lf 954846693886673028) (lf 954846693886673028)) (lf 1107986125593821334) (lf 118211661586583) (lf 69826572574767)) (node (node (lf 8117414157133615939724) (lf 13422878792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705583) (lf 123709890978005) (lf 2023603)) (node (node (lf 55528357404677) (lf 12885426228) (lf 55528357404677) (lf 55528357404677)) (lf 7822338331541218279556) (lf 6778806307) (lf 9445872513900345131196))) (node (node (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 123709085556937) (lf 16846266603)) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (lf 434217) (lf 6510288981) (lf 8855513644349823500462)) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 9298167940976811344076) (lf 974903)) (node (node (lf 127005875364007) (lf 13087719478) (lf 127005875364007) (lf 127005875364007)) (lf 99135754527527676485877828) (lf 13134550210374361710628) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 1335429) (lf 141304359002353) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (lf 128107132035271) (lf 130307766132933)) (node (node (lf 5435957257) (lf 3350935) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 123709085524113) (lf 16846250155)) (node (node (lf 972865490711134356) (lf 3482023) (lf 972865490711134356) (lf 972865490711134356)) (lf 94905178124558541550665770) (lf 123709622509781) (lf 62129856946257)) (node (node (lf 1318945) (lf 13892780056) (lf 1318945) (lf 1318945)) (lf 9371810785588483047582) (lf 1826911) (lf 17114783975))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 1794253) (lf 128108608413863)) (node (node (lf 3422740499) (lf 3293515) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 14430134419) (lf 68726792429613)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 14967087323) (lf 141303419347153)) (node (node (lf 106113677861009) (lf 138548935098396) (lf 106113677861009) (lf 106113677861009)) (lf 1597507) (lf 140202699579551) (lf 8255135803))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 131954818023496) (lf 130304007577765) (lf 130304007577765)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 46731190509573) (lf 3473751) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 8117540287063797563540) (lf 139104127590605)) (node (node (lf 86322065875085) (lf 327687) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472891) (lf 68725718605853) (lf 811059)) (node (node (lf 55528088969251) (lf 16107044904) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021381) (lf 141302345474257) (lf 1711436585126035516))) (node (node (node (lf 95117487743109) (lf 3309867) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 126458870415456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1712209) (lf 132506789404873)) (node (node (lf 100615582834835) (lf 3457381) (lf 100615582834835) (lf 100615582834835)) (lf 3691421721) (lf 9076770979996205891734) (lf 132507192090855)) (node (node (lf 6375612447) (lf 14362402902) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 139103053766813) (lf 1859763)) (node (node (lf 125905692565637) (lf 1695796) (lf 125905692565637) (lf 125905692565637)) (lf 98530627489893313900199942) (lf 15504023779) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 141304358904001) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 13893058618) (lf 1400875) (lf 1400875)) (lf 114912455598217) (lf 9003074085041039229092)) (node (node (lf 82209907429036952849055752) (lf 3227973) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 8855378520966094717072) (lf 68727060930667)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 94905178124557991190806554) (lf 123709622509721) (lf 62129722499121)) (node (node (lf 87045020344130017658339344) (lf 125354526933016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691421873) (lf 69825498701855) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 14362001475) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1925315) (lf 9076870068535266394278)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 46734814781461) (lf 132507057873125)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 14967070931) (lf 9445818464107210014896)) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (lf 811075) (lf 9371950412022486253726) (lf 16980598971))) (node (node (node (lf 40134926016521) (lf 3195163) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 16107823216) (lf 130303739076749) (lf 130303739076749)) (lf 15906611405) (lf 7584161893)) (node (node (lf 117108257235091) (lf 3277151) (lf 117108257235091) (lf 117108257235091)) (lf 105015642841239) (lf 9003002018649834291348) (lf 9298240007368016167116)) (node (node (lf 103914386137229) (lf 1105972) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472877) (lf 68725987057741) (lf 2056437)) (node (node (lf 29140078370853) (lf 102266124582956) (lf 29140078370853) (lf 29140078370853)) (lf 125907840344261) (lf 9445746397716005191840) (lf 139105067180221))) (node (node (node (lf 112711552966797) (lf 3178801) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (lf 62128917192777) (lf 131957033566408)) (node (node (lf 118209782161559) (lf 3408231) (lf 118209782161559) (lf 118209782161559)) (lf 532535) (lf 53332287348821) (lf 132507192058031)) (node (node (lf 6375858207) (lf 16107233392) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 139103322218701) (lf 16980549845)) (node (node (lf 56627600613411) (lf 15301640244) (lf 56627600613411) (lf 56627600613411)) (lf 7896134315035445444742) (lf 15504007331) (lf 14093884496544902398014)))) (node (node (node (node (lf 4630585349) (lf 141304224555201) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 9003074085041038983332)) (node (node (lf 11879456905) (lf 3342663) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 6107603027) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7010609527555859234970) (lf 119311307448473) (lf 13577312605488242360368)) (node (node (lf 106113677910169) (lf 10469408796) (lf 106113677910169) (lf 106113677910169)) (lf 106115557105825) (lf 123710025195735) (lf 2056315))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 15302418532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 12544182333624451366932) (lf 130307900350637)) (node (node (lf 33537319477269) (lf 3383707) (lf 33537319477269) (lf 33537319477269)) (lf 33538661785629) (lf 16846119067) (lf 1007735)) (node (node (lf 11208532131) (lf 13422362664) (lf 11208532131) (lf 11208532131)) (lf 1859779) (lf 12986944728738332016672) (lf 16846250171))) (node (node (node (lf 110511187435657) (lf 3178785) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 663631) (lf 7047258153)) (node (node (lf 117108257235077) (lf 3408225) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 103367511432038939215151126) (lf 69826572574827)) (node (node (lf 6936696433977169445004) (lf 1597447) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1135011022429847708) (lf 51132995575837) (lf 2056439)) (node (node (lf 55528088969221) (lf 138550008840236) (lf 55528088969221) (lf 55528088969221)) (lf 125908377247941) (lf 1859683) (lf 139104664395965))) (node (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 101553310987325458780586000) (lf 7449960547)) (node (node (lf 6715326495144419672198) (lf 3309933) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362510361) (lf 6510288983) (lf 140203773485231)) (node (node (lf 14966595743) (lf 10200875032) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 121510330736797) (lf 1040503)) (node (node (lf 100617059360931) (lf 17046683700) (lf 100617059360931) (lf 100617059360931)) (lf 44535120453701) (lf 57731139018789) (lf 141304358887615)))) (node (node (node (node (lf 4630814725) (lf 3162371) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (lf 745549) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252833928) (lf 3162443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 14430150867) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (lf 9224218816401005428890) (lf 1008925627905540248) (lf 132507192107185)) (node (node (lf 106113677893785) (lf 13087506460) (lf 106113677893785) (lf 106113677893785)) (lf 1153027620231151776) (lf 123710025162911) (lf 8389615675))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 116561655005256) (lf 103915728511147) (lf 103915728511147)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 29139004497941) (lf 3539285) (lf 29139004497941) (lf 29139004497941)) (lf 4094074917) (lf 121510330785941) (lf 132507057823917)) (node (node (lf 85837127663781805736230924) (lf 3506559) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 1007715)) (node (node (lf 12013887651) (lf 14362001448) (lf 12013887651) (lf 12013887651)) (lf 55531042054213) (lf 141302345490653) (lf 1711436586065690716))) (node (node (node (lf 24740957921293) (lf 3522851) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (lf 1712335) (lf 62129453998121)) (node (node (lf 954848892909928580) (lf 3342691) (lf 954848892909928580) (lf 954848892909928580)) (lf 1107989974220062870) (lf 122609976533143) (lf 69826438324327)) (node (node (lf 8117414155484147122316) (lf 1695879) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216705567) (lf 139103322218715) (lf 2056419)) (node (node (lf 55528894275589) (lf 548916) (lf 55528894275589) (lf 55528894275589)) (lf 8412634141899923931268) (lf 7181492323) (lf 9445872513900345000124))) (node (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 132505178579145) (lf 15906726059)) (node (node (lf 84122774184073) (lf 3375473) (lf 84122774184073) (lf 84122774184073)) (lf 434201) (lf 5973385289) (lf 9372026984762365821102)) (node (node (lf 12819095703) (lf 105563317338136) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 8265136760400524181660) (lf 8523800679)) (node (node (lf 819750800901554310) (lf 13893025846) (lf 819750800901554310) (lf 819750800901554310)) (lf 99135754527523827993837576) (lf 13134568224772871192612) (lf 9445881521099733975230))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11407780e701d609e403f86fd03f600540298c0f87aa303628d810c9817185430887550e9a26b4604c37105b2201413c86250df91b4e22786d3086215f2603c46f0e31301639b87c298070bf44e045858cd218322c0c585084e1602600c5e70bd21c0a5ffc68304512ff615483290589227e446888b124a248c457889f08f21084045853f0b692fee3cc87ee97f31dec3ca4bf780d206740b04bf59246207c000488f9226223a5f9c77b0c9e1e52061c0c30192063a5f8c9191236240a5f7c7570e9a2fb636087da97d71e7c5f4c5530f852f765ee84e497cf22a42104be5958a0b6a5f1c75b09892f8624f850909912f7e2b1853897bb1da416d4bdb88e210020bac2dd05b609dc0ba440b89ca102c2754bd9979e20dc3e14bd786de01fa5eac3291625133e3b484ca898f131c3a984ce97a71d0c3a387c517a3239c2fd4bcf8a9612d25e6c3ed16ce18b42f6843297971d0425a4bc9877e2e9a5e3c7c5178b20dc25a4bc38f822b6438c4bc187ca18825dfc299052601fa437c29110de01d2585c5f911cf2c2c4734bbd8d321f0241fc83f00e92ed65da899297772e444fb4bb98bb218725dbc35907452ed617f89f6976705f40964bb181d202d25d7c26904552eb63ca88e316a52eae22686149753198c30748a3914610825d3c5d90bf12e9607784e697470efc3288600971b02bc5c64ba18a9a2e725cfc5fd0e8a12da5cec4fb077e12ea5cdc3b909752e4e3d48b9313ed2e660cf816094f31de453c4b9781de0b6a5cac45302c121d6162883310e92e4e3d48b9185fa272a452c3d70c2920a6210882911492e3e13881bd045d2e360bc812c971703bc16e810702162e260128ac4970f03bc16e4b858bce1e341f686650c652ca63c087990b16152c3f78b290f852cc62fd873f0f81287e50f87dd08922cc25c1c46d08ea1084032889f124620ea5b8c56316e12e0649b88c096ff0ac41b2831a96fb02ac2968126910b210c47d888496f7193c34c879516f32a243e04b7782ee026c03f4b7583ce079400a4b7387ae13125b8c4a109992dbe2f383d10cca184a5b6c6e916d71ac43964b698dce17b43164b678b2e12942704b6581d601fa55bcab710fd2d8e25084c496c31abc2f4860c96bf035c2654b5d86e21ff25adc00f01bd0416015802f020a137c20a4b59853e0a5c03f4b57813609bc03f48219042227c2104b5581de0fb42734b538bb217ea597c4750e312aa63cc87c08fef0aa419482c515521f0238dc71b0fee1bfa588c6790dfe09ec13a8318943f1f843ef86b10d822cba45ec6730cee17e23f9c49509ad021e1ff808707f91fc63f987370fe121de3d283068e7b1cf43a187ee8973152c25c47e5833e068450f44b98fca0b143a187490f8612e441bc92d106b246c45c47e590ee21ec41a8837125a22f458847e18fc21d3c3f24b518b3e01fa5a7cb4500fe046c1bc831a968b087c5a24b3d843e2cf25a6c3d10c192d2e36c871096930fb42754b47914210825a2c37706312d0e31c879496830df41bf807e967f2aec1624ac585662b1259ec11b00fd2cee110831e967303542bc876f093e13221b4c36706d12cde2c587ee966b1e444f54b338e9a1f7a598c7ab165f1eb42194b2d8ede2cae2bc83510fbd2ca65698926964f0dcc1ba807e964b152c2dc4b2386ca0b6a55acab505892c8615c82b700292c7e2f3860c963b1e2c1c182da9637112c22487da96331ea43ed48339066245c3ca4b1787da1e342734b158f321a9c3e04b138f3e1f0a588c4b90e821f0a587c62b10092c3616d8757063521a611e88690f812c2e483892e96130dc43c587fc88330ec41d9841895372a6c2fe436986d201fa42ac85506da2c1e3ae82de82eb05d403f485586da0b5a41cc83910a921a6497890710d1238e54388e2960b2404581c92b11c52c0625084c895ff106c20c844307c12bce3b887650bd62bcc2654afd8f121392427c925109d2bee3b686c90fb92be62a684fd09752bde54a8916945b28b400a4af58bb218f42fe4af3819e0052577c49515dd2bc625180b495df13cc25b4aed923623924a9ca0d12a60052575c5190356042a574c9ef0cd227ca573c9b103562702572c7eb15a62352571c075084220fc49288a095c30b6416e817f01f12b7e2bc87de91b7237446d4add925224ac46b4adb893e139a56ccaa312012b5e38987eb15ab2b4c47f48f1923623c2569c93712692b46478891b12752b3e48d8918959b187c565c8ed12292b260bc80af01ed2b1e2c387ea958b0ad400a4ac38af21f8a560c93b118b246c4624abf82f614e255ec5710ac210ca55dc83910f92ae634587c0956f24dc4934ab5954e21ea559c0cf09461322558c5590f8529163258a44955f242c3a54897912e20be03a882f108d2ab62a985b495570ee425b4aa9951e24b2553c83711792a9612b8253037208ba551c92b12512a8647088ed926e23b254fc13f027a01840898111153b000403a8823124a20fa413c001104b209c4124a9b90f22a6648388e6952f0dc41bd8354952b24ac45b4a9380021084412891311452a462188582951f20d443b4a8d8f3e1f02545c001105e20b2544c929150f24ac48b4a85925621d2437c83d124621ba541c7b10f6610ca217c42f00292a0623685510b7129fe1e884c494fb29f4536864314dd29f6327863d14e90bb617182ed12f1) (q (ReplayFast.packedGroup 6 0x292c2c089950a1e03244df8a53892a12d21fcc0e101de26fc24a84d907f212ca525c9bb136a040c525835906de30a44b987ed16b2026436a873294970b6c3aa8ac5181228f6014861292e726ec1ac836518520e4c4d78091180a0c22485c749057a12d2419c0e10fe51bd641989288cef1eec25686f5121619da37ac7750eee1dec3be8a7914a628f44b9899314ca282c3338c030a22292c1f680ef0dea2e2c274805703fa2d42485c3390a76246448d892d0f861e645c8467798460ce41188676913f1ccc39a844f0cf210ca33bc7bb095a300c17e867712161e5427684fd1382206424285d3113e26d40aa83a507462f5c1b2835692170bf43dd8c030c72242c2c08c1317af0bf44a489bb137e055428880ef0f22042c0838b8b00ae01540668ac5002a0b6c0fb8bd69217146440c84850ba6118c293889f0e661cd4227867911af26d4219489f88c60a5c14f894916a226fa33bc2fd0f7612b460183f50e0a14ec268849509e61e544dd89cb136626e40aa87990f86249c494892d126e24ac48d890b126a235c45c84b5096602dc15e80cb01921d2c4ca85f50cee270428c85611032121408385d301d616ba33bc7990b161fac2d98677086e227c1e54c03833e06ac2c04847908e299e17e89c6908f01ec29d884714ce2f3627f8b6785fa26da533ca6716871ddc5c84a6786721a843e389291256245c5334a6b86b21b543f64a6785fa1e54469c65b136d211e29d83390d421f1c494892b122e235c4938937126a01ec46988470ef613cc17e87951382272c3cc858b0fd61c2c2d9484791a6211c27e8c02908f14ec17f807b11a61eec256884706721a843e389291256245c17e8c23137e272c52587771685292e288878d07da30b42be89698a52149c270484787ea0ce435087c7125224ac4808927126e24d45e68a79108e13f45b348478d4225a45258a6b14ce1e644234a798eee29e25b3c3390d421f1c494892b122e2d9a5e6c3390d421f1c494892b122e1dec2798b6785fa1e5432189c491a70bfc6118c27182d1bd628c878d07da2d9c616841b179a10cc2de84870dea307427448478eee1b6432187eb0fda1c44389816f011a0a0c03a8847110e234c4598595083e11da616c449088a104a563c78d07da179c31684e90daa2b1a613c53b06721a843e3892d123622e4494892b122e249c49b88c1035614646168c2f184e30ac3bd849509e60bf43ca84b517e618e432180b7020e0434070805709b205544e189c507c603ac2f3878f00fe18b413c863298570bf44df4c27985e30b46138c2a985f0bf44dd4c2d808a010c5754c2b8a3206ac0aa879101de041c085802500ae2b1416d8c2986de0db403f407b80f60552522ca450cc219244e24a8387620ecc2094a45948a26da401c9490cc2257203dc07b184a305c11884ad0f7620440d58371073e200c541846508c62002541c2310f762a0c613c2fd1369200e1b8881103560e7c1d1878b0ffe1ff42de85bb0b4209bc4018097021a042c0a980a906ae2a445be80df05620c840038228984b0bfc611c2fd12ed308607582da983f03bc0854c1d81da01fa401c5d308c6168403f80450086042a400c8030eae2002541c7b5150615c41ab4a9188522a4260cc74d0ff501ee17f82fd00f626c43dd84ad18260bf42c0880f183225dc4dd8949183a0e8c5ac839f0296054c17489ad0f1603ac08182db020e061456285a700aa146a60ec3711821306e232845f0e6530662c0819f12ed01ee03d8c1785fa26c2602c10f02ad01ee17e82ff00f625da369c64f0bf61ce43ca407b8f7612b411886d30a76300c27e82fd067201ec0e18c0b182e18441dc89c70d421f1c496891b11720b0425d449189fa12446028794982f0ce431c84910f8e305635089c698230ba44d64c0f9232245c48d892b125a22dc30bc7c30e8212ca308c6170ea21842605c1db11230bf44e14491925a246c45c89291256245c3ca82c10e7612d203dc53b180613f417e833900f622443e389291256245c24889c70c9e270a472c49509b1224635386a114dd124629d833905fa1e5439b87390f8624b448d88e5138e270c35085fa82ab0ba4061c2fd135901ee17482fd135a300c3dd84ad0b02067c11886d318260dc43c580c300f61d443b385eb0bce0b6c16c804501de039c00a80d30922185c0aa80550cd905560cf80d3092200dc0aa839b04d60802248c029181d030e3dd84ad04621b4c609853b09fa0bf42c0833918160b6c16c8c1101c2011407780e7036e00540698027006a26ec4d989b9128e271c4df810d0d421dec24a851b0f8e0fd44938929125a24dc495891b1182235c48b88b90fe613645fc8bcf0b1a0f8c321841707d2119c22288910b721244491808110ae030a605c7670eaa302c6048639008a183401a8ac498271094216857c982318e416d80ef138e26fc3508bf9181b2a243e34c0b8562302407789af137e2f545448bf898130b7c0238ac501a612e6013810280f70ba43dd84ad04621b4c17e807b0846109c21484490c2a1d543a6874f181626b41b882db01de03ac2d5407b86720ba43dd84ad0b02067c11886d305fa15f4218842d08561ecc2938c0b077212e405b8c110c1e26b41b8878b100a302460686fd00f62b141ea866c981b199431283dd05be00a40778c0c982312b43aa874d135a0dc416d82d9100a) (ReplayFast.packedGroup 6 0x246c2f3887d11722ff425a84bb038612541dc8613137e1d545cb48439232245c48d892b125a22dc411cbcb0f851f9617e89948e37143c3c880ef0216041c5c482da8d9f305c1a188fa861f1e341f6862c80f7210c03a401f982e019c256834d003e0bfc506839b130e01ec1874363910a0d8a187c34d06da0dbc614806902ba058405580dd025a001c0188431061d18164118000861f08bc128407b869a01ec1b4401f982e019c17e89bb069a0e6c1ac83a505fa1eec49a815518520dc41b6836f00d22fdc0ae80cd01a6043c0968427086210b429b8535154a0054562871b003e20643678b750bd6094410781bd0c0a272c4d789c714f227143cc82a90db20c3c3f68881125624e200fc359069a08c43f2894713662704194879f0552152c27e8bd5124e24a4499892d126e24ac444891b10fe245c43e88b906120c1c087801f016e056a49ac34d11f70e6c1b281548c0b1e3c31786050ed523e632b865d14dd237e2888b169183161c40248a1877e214648e8a990c0120b649b887e903f24a45438a82892317ac0e041e38e8e17ea0d8c0f305b501ee034807b02c20574018811f01b9007e2a5832917fa2f3c25d8491036212642fb801f0002078c40f892310c1209658782e0853b24dc5574295853a0a5403f45e580021794416888711bd16fe11083188b071edc18c458184460702211c0cb0232000441288508627108437188a1124a23e2124cad3122901ee1a4815d06260942033c07b00ce0532122c58709c1053617e89a880cf05540a68c1700ce3092092c79101ea0b6a033c06705320a4c3dd84ad084616046018a5d11f601fc0758125048a17142df8107030a14b4055812a848b12b43dd858100ce0a4c601829b053223ec2118a5d00fe0494075839f04920914460899b095a29743dd84231522160429d8583172224a449687990eee24ac48d891711720bf44ca89b5138e032449a84ed09e6042c08389bf004a1e445f249358f2a12ec5bd8639077218444e148c18f16168458e85c78ec61ffa092c0eb14ba0d0c158839f161a0b6c16b85c5024a1e3c1008107000e037a205c44f08a2094a033c06718490fe63b182da80cf1eec25684231522160429d8c0300ce0e6c1d18343102220642e385c50b7e160c494892d1256246c48b88b907f213cc17e89bf0f2203bc5ee43f997221ddc3ca82fd0c7226544e380c90cb6190c25a84bb16ce2714249849507721e3c4df841d01de102a033c4ad0f76300c52e84230b0214ec1ac837106ca266c614806717221e643bb87c3124e24a449682fd126e24ac48d8995136e230449a89171172032427f8bfb096a1e542c38493092a0fe452289bf0f1e143c2724a5d8016011400180431483037c081497389fe29020a8cbc50f8505360aa814d182e0d340a88293053223ec6178c25034a0e7c2e285bf0e4e25cc03f4a4b81de138a4b9c0eb030a052408348fb8e4e30bc614472785fa25220a8c34d034a0e6c1a681a50a760d6417f82fd074a17143f282a90f3e0ca45ea8927126e21fc1848307021e083c47d806902a21c9c086804312e523ee3cf815704a6094405b868b03861fda3f2c365135d1c9e4c38943185114063b287610d110b7e54487be829b055425687bb1826292c60b834d0a021c140a6829305320bfc17e894912ee01fc6148c0305be206c1cf42df8f1603ac16f82db0ec61da41598ac5040201b40698103020e055c02a817d0a36201431584ea8a03305c17e814d0536271a0a6cc17069a1eec2568a4b02aa053427e896b0a01053617e89490f7612b417f82fd069a05341cd8c0312ed05363dd84ad05fe053417e834d14960dc41b68c29034601a41d2881b0e4e25dc3dd84ad149630a40d1809f06e20d6417e8c130a762e443cc877700ae014c4e089af158a0aa41948bd51652249c49489bf126e24ac3c880ef10fe245c16e89730f2a033452281fb00291c9e22287270afa10c4552414d869a0d941cd8c0312860532280c4ed09fa297428088fb01de1f941cd8b218216015c6144aeb888a113c3984abd83aa29ba541c7790c861e52532c6bf0c21266e19d83291335290632d8794942f164c2c88ae2863b200c259414d8346053418e43f78b660fdc26a48fb89fe13f4520485780ea063c41e892310ad22a603c8077071113a654487c289c7138c3ad84e88b0714ec5ea88a9142e0cec215c7990f85108e211842b0b05019e28c8c03090e015c04f806900ce2bac08680a901bd22164428074908723ec421431d8b020d345258a65028a065403f821f062f0c743b183168a0313f4280898c93ab07544ea4a65982616045328a83089e15f252ec4fd09e62972541ca4b18261604532857d08a2055c59e825294cb14b4532815700da2c82532c52b0a5a0c6a525c423085615f244fca83113d283617482ff12f50f861d883e09153283455e899a908f04bc2c148038e8a12bc2fe467781d2139203dc07b05fe211c60b83390a7619dc5c887990eee1f0c4938929126624b449b892b1112246c43f88c1122e21f445c8155179a1e5417e890b0c72291440189b7136626e44a389770f1e19544e185e707f2292c05b82c5096a12ec0e181d90392126424b83b907760004309882d0eaa221c16d88a906b20d9421089af042a0c1a525c7bb095a300c29d87990f8624b448d88b9124e24dc49a887f020e))) (q (q (ReplayFast.packedGroup 6 0xebc14e4b8b8f4a163c5b74aff8e321c4c2368afe97131e941ae86dd0fd92e0e3468601078a223246bc9bb11ad2126424893a94670d3c5194b7d8b0e2dde36c877f0fd51a3634685db0bf52dd624b853d09692dc636b868d0e252dbe1af87ee8b0b0f3c2c24b6d879e19943064ad78c8e1b6456b4b5795aa1c4a5a9c7ab0d6a1f8a026c00900992ca6089830c94670e941cf836f177d28761ac8b2893ab287451948cb8012232a0e7c1cf13a92d461f186d50c592d3e2ec86410bf52d1e45d8a990bf92d1636386b5146f279c51b4b3d83a617ea4ffc9ff002600240088904960b2c14389490991b6242259bc7a515e52ca63d28ac8964318b431982790dfd2c7605e80cb15252c461a8816095831fac56084d48dfb09bc37e4b0f88e211a441e4b0d91b616e257fc6d711192bce3c08b3695931dfc36c87ec958f20ac44a83e8958b19641df8b9e919f00244674aaf82f6060c29c4a9d869e1b0c3f0483d8b12163c57145e18426178441e4a878a9a16d202fc28700be08f2453c009114d29fe00888c89477126425a4a3993ce1f843ef86b10d821eb451bc0130022002446e4a338026004400488f294631a745d146e380ea23f4371421988da2b8a000c00110ce0862453c0110026229a516cad30fd923460098011120d233e009801112a5232e00980111195013600988d08043031c03083c1009a07440104595919e1652515c21115392866144871893fb116444b83ea93c301dc150408f80be11c404749d1937226cc54e49b5869201a4128499f8e9e1d8426449838de617b4344497186ca0d0c1cd8293177e03ac4b7c2b105ae0b6c3ab878f06320884100496d8442160c009496b890e027a282c5050a0626124b3c4e309ca1e341f849638ee2257e2f4876a92bb0ae415b842c92b7015c244809e92b31dc453f4957819e2ec24aac9510816094c22684cc92a3113c22584cc9297046c1bc831692930ac41bd89458f6a0c624a1c34305260a6449449378bba0a72495c7710c2924a61b4807f02360c5a492c2b7063d248e3a78761099518d63aa8769099918c631887590c69234600888d092370ec4266491384a6094435986bf002600240f540238a22008a488c349150d1fde3cf87f6802b25bc00a490f92d6243a486c9711219241e4a18906920b254448248f392aa23ca46ec94f11b923464b18a2c919b259c46848cb928a2332464c96d119522ae4a488c8914f252c455488792ba229a230c7ad125110ce4af8432807300e444343b380920eca1d3c959074d0fce23083f287df11841f743f188c20fc21f5c45907d50fa622c83e887cf11641f343eb87560faa1f4c3ab07d10f9e1d583e68867256c2194013802610ca004c009086500460088432802b28e400a490f94660052486ca3b0029241e4c18014920b27f400a48f39432005246ec9e1002923465188014919b267c00a48cb946e0052464c9b5002922ae4e88014914f28ac00a488792ae0052216c42d00290ece1d98014874f0e9c00a43b5876a0052212c42500290ec61d88014876f0edc00a4883910e220a42dc88710b5214e443885288432344210407591a201d2000c8d100012136489884c912b244c44a488d924a2d1a302c9250c092226492888c9063248c41842679112099a0dac88903692196444886490d72224435484992362122422c92b108900864958020811f2374047489d91ba232244dc8dd11391106483844090db241c482485f920e23ca42ec9071135210649b8840907b24dc41e474b92221d2a424c90f0e952116486874a8a4b2334292484191961492220c8ab08811086453842084cf21b413341b590be06d241ec85d0369023e424808e80eb211403a4831907a01d2415c84100e900864188020800320ac0004a9f86562a7a1fbc4f507ed2a463328ac6913f306c44f410588ae2e0a011c02302092a1e1588b4e862711741894a1f8762287a232c465162129761db8af28833106457f493589ee2fe2494c4a117bd24664038b6c921718f45a948fb85622d120fac03f03e907ce01f81f281cb00f407246e588ba1b9223cc45708f10f2e1d483ca8dc71174371459588b616521e4c3a907910fae02083ea87d301041f443e780820f9a23bc45708ed11ee22b847a91bf119460048b988ca2d5a45bc77116dd118e2318b76891f1dbc5b843dd87620f7202dc04300b50166021805888bf117c247448d88be123207cc04501f103de02280f68407011c1014201808e080237ec4650df907fe02381fe8b5b118c2d644ab876a12aa1efc3b107bd1bee23286fa8dff119437f470188ca1c022d7c4630b5d16ae23185aa8b53118c2d443f387660fca1f7c3b307dd1c0e232870287e30ecc1f8488584ea2ffa38dc14916f91b3e0228ac88bef119c38b401f982e007c36785f7184a13cc27e84ff09da0bf40aa89bb136a26fc4e089b701de2c8438d487f86e2203c1d1487d8db2176430f45f78fca15640648c25133622040aa85f706e20e8c407887e8bef266c42188810f2a18e40aa82fd17221e643e18933125a222448d887d1172242c25a84bb058a124c24a83b9038617dc53289c7137e2a0c32d80ef138a237c5b345f7925a246c45c84bb0f2a24cc444887d12160b142fb889091031cdc39d815090ff05543c5884305fa1e5431c89af138e2f54541864f126624b44e289c31112) (ReplayFast.packedGroup 6 0x2bc6844d198efe1b6434c863b198e1c4c1ac88ff05b223b40f68d109a2f1a642a587131a2b2b643df4c7b8c761b6463d42bf8a960afc16087c7106e2f3a663c7990d32331a689c69918c11c5636a87149a1f112c1f04cc58d3233143874cf58e9233d41624d0d873609f46684d0b86e61bc43fe470f8d321c362ec863b0bf50bb6176897a8e131e642c5870f18b21c343848adc8e1f24e449f8aa311b61efc38785b290fb1dfc43e49fb856a30a468642f785ee343c4fd42f785ee342a686cd0d00fd34462ec863b0c3d343e4ee82e712fd343607882da9a170bb44ec4a1f8eda1aec50f87dd0ebe1852684c17901f1341e06a8517098d34162f686e70c6d340e15981fb05b9340602d810a99ff0be44d84025820e00940854cfd8c4e0fc20f1c1e3058933ee67d89b105ee25da67dc2f505f625fa171ccf913620b8c4d64cf985ea0b944fd4cf780520f8250dc9b705ea286a67ac87b151e2a9c496882297d30acc1d9498d931a0bec4e04b07800a003c0f540bf819202fc4c4433386760ccc5134ac18f322fa24d1c3bf0ca21c5c4808a9516062e7a465c9a311950b5e58382d691e30f943c084f50b1623c439f8745158133ce139827703812eae2298baa99e30cac1844cef8022002406d4ced97961efa675c4b70e8a17e22a0c5410b1216d2674c46f0b6530f62ed8c3c95b703bc3c8850b15b5339e2c38aac97a32f4458a4ce18f0e338265cc547197104ee17e89ae826f04dc09d85b897eb15042c485b296cb1e3c5b2488b97ea222c1e44ce595122aa2671c8e30bf5338637c83730ff9337e3c782d899bb07344134cdb8cc6335a66cc3bf15dd335e2f38cd58eda1832117c25704a21acc1174cd183463342669c6e70bda0c3a668c19500fd31f63b68c7c96bb1db43ef45c78f162d741b8878b073e0e742e388b898d70fb46354b4d8ee22d32667c9af199b0bf44ed4acb9596188a665c2f113f11a5e3cd86970f8133260c383a2998f18ec65f4cc591ce2aa2661c693038e2a4a660c3e511c92d5e5ab87ec997f2b2436c8b56997b2b4c5644cbb8eb6132a65cc79d0f8532de3e187c1087e14fc4514cb586b2061c1cd4cb387ca13622e3c17302ee171a658c5f9195f1cfc3df4cad8d1e1e6c3e04cab8dba1b5c5714bd9892a152c5ec4b4b88de19145a549cf8cfe08ba4a9c1ed0c4503964a989ce8147028c0724add8f7e2b742d94ca9893a21340724ca78c761dfc36c8bb890fb18ec43e4ca58e721cfc16fc2df0f29171e2e382da92a707940f3895299470acc3c781fb05c1328623785b695ab1fc456a8c82993f11241f04c8795921cfc30e483b990e1832032c8311076019264bc7a1192d327624a84d49937127c2624c998db22b243f887a11079325e3d18ae2992b1d1430e4c938bda1daa648c0d7099600a40844c8f8ac61322646c7a30fd5322e1e98b5e843311d410c45ff8e8a17fa644c7350e5a09bc3814b4f83aa2d3a58ec53d0a922c72643c03507b9081e31f85d9040d32161f2861c990711bc32f871691eb1eb42b187de9187162c2d942079186231c581885d10be17f41ff82070c4123c630e88f511e2227449d84d50e823162640c54d141f125425a8a0f09a931fe25a8a0f952a230a467ca0f0ac6233a63ec6bb0fba287c3af860c98f72d5c62c442f83ca079c2174c798ed21322467c575119d31de28b84ca98eb0c8418c8345024d0f9e44983e6845309c411445bf856e16fa114c1bd04512c8e1588b2298e70f9c44a88a2912f187c30e81f1112e0f9a07bc17301ed31c62648c6f80660f7a5b2cc2905b20b6c0fe8b6498931a546244c6d893612745494c6b8f2203bc56d4c6985660ad41d84c678ea21d942654c658b162b92631c6f70ff931865548c5f95b21c4a62ecc550d4e316e54c892f0f8131663c0858b0fd5315e3e08ad90e212d463c08b8115a613545a887ea98ab1a9c59e4c5384f207fa429c5f90e8a12ca33ac307061219d408c885317cd3146350828917852b9657285b2989f03cc2538b16989b04545d14c4b893212da624c5db1679311e2c38bfa82c7058c0b685b4988b0ab42ee884495631e7c1978ab09887176c2fc4c418e8a188261fc6e90f621fea61ec8a30bba209a61dc29b003d30e63338c378f1e17bc0fd862e91ef2c0c54a83c703ae2e7a0fac1f504191ab6356842111ed30d624b84b298671b5c3f64c318aaa1a7c3df4c2f88ae116c2d94bfd875a0ea42594b9b8bba2ff23dec68b0f7a2e6c30a4c278bce19943074c23816e2aaa60ecbf9183725dc60bc2ff13552d263c68b48970717ac30a4a518cd20f72524c68d17061a6c446490d94a2004c00480111219261e2c387ee809b292402648d18f5a1eac4c3800911a1304e612897898131db435d87da94ff1eac3d689d4949b2934527c6bb0d8e005652780130012004400a4a4d94de29343608013001229fa602c9f30d7627ba601c77b0fe530063d587ad146d2ffe4e686cd0d7228da5fec1c70bf52fe61818bf785fa25e2468c9870f561eb44684be5831a16e257fc71915fe11d441f4bdf8a7a16d25eec4790b712f5e44783ca95170ed41db876a926f2f9c4108a8b11160ab449b83ca9763125c08a8545176221025e6c9f7101627725e2c6c90eda1f8a5d8c4970a4612d25d1c4970a7a16244204b6f8f4a05b45b7416782ca059c3f74b91875a)) (q (ReplayFast.packedGroup 6 0x34003895d0442093c4a182531af6289e4fa895585fa27220a0c24f028225545138d8906ca29d617889d885d7276417589dc941327d41748a0892ab08841a485bf0ec21d3c006800712ba25b41278141144e29d44aa8cbf81aa29e669b897894eb250c6c64a27849e0bf40a0424f801a001c4ae834900de093c4b64141801a08844d582ed056e26ac1a48221028209440db82f9136205543c78d2e91c7252417142ed928633fa0a0cd7d04420034003895d0692289c2df896d062e1d7c3a787b5114a046c17689ab138627144e58141139218f4471414186920034003895d144e25b40378221062e0bb42df874f0ebe22943da87611afa094448989550386050453a8cc491c709fc4a182951362271c19a86d91a250bb61108349144e0c5c08d85bf0e9e1d7c006800712ba25b44528d7d11c6050453a8d850692289c2df874f0ebe0034003895d12da22946c98349144e16fc3a7875f001a001c4ae896d114a35f411083170236238c0a08a750f6a360c15b8349144e16fc3a7875f001a001c4ae896d114a35f40378221062e046c47180d5028229d4538875705da0b640db825104fe0a5468c8cbe94ef094c128868b038617ea53ac22106920c5c08d800d177e0e6a538c2fd13e9238e03785770f6a1d843a78349133e2544266895509da09541dc83cd052a070c6b88a7514f629c453b8a8311c62bd253aca790f2a245c5818d9315ea35bc53a4d9385fa27ba513c24f1afa0d24006800712ba08846bc8d9304a60944489868b0386289c1b28d959b2a365e1788d549b2b30444d54d93801a08846c94d7d8ede35f26c9c9431b2336246c7ccff1355363618089dc957b271c55e89f2944f0d64513837b1b173624177c9b105de26b26c4c30105fa2772513ca7d198a289c6c3cd8713e60bd45124d87851a36164f882f514450a361468d8295bf1dbc56f4d8394520bd44fb4a278602289a67dc2fd13e132fe67d89f2851b1e645648cbf12720a34581870f144133164d589c31392271c4e589c5198a26c26c0c9c3138e272c66389c49aff101c31780489af307941c38254914b079436588a496831e6457943878d6e35e2127c221001a001c4ae8349056e01bc034801306d22d042f889250f6e05ec488838719e609ec12786889afb0034003895d06921ebc2bc87e31af71b3435c80129227094c36289129af31b2c0094d6b938226dc4df8d6b138935de4f98ac913e1331619a8cc49aeb09b44a183869ae724940094d719ae2194c32f8a429ae329bc32c8a469adf1a6430049b599f62772494c3cd0aee13120fcc1b7037a07e44da89289adb1f7422787de97b7013c5ed4d6b938e23c44e54d6985b61d543b187db13e92cee2b1857513fd25761a481230f72257459d4d67851e0a1441e4d658f4616243f587070b6525161b589449ac709245794b0586ce0c5a11cc6d91609041608282389ac30f6c31a4d5f8e66111c3974d5d95122c526adc54b09fa0b7a6acc65519d70efc27f8cea9aaf152c25d48698d4e074c4344d5585fa27626a9c6b10fc123f6567879484cb1fbc13287ea80eb01d447e4d51874a0e7c14f8b269a9f2a545518cec94a31854307844914a124963db89249a9b1abc3074d25941a276268dc7b902460c6a2c1c67f0b05342e35889fe8cef129c33b4cab8a9e1f1a633cb4d07a2145c6334c958ede158c3ed49fb875627ea5aac79116a90fde2a587990f86249c5698c5909de2e0424a87810b1613544968835096624c446d83f715e609943f9816b08ba00f42da85b3011620ac44a83e9086e20c445686d908f124de1d4893692ff0ea44bf4b0f88b62c3a22bc45d1955086622b821895af1dfc56b4a1788b6285a5d8c7a7176120f622d883c98e71e0c64a49fb88b631ca005c00b13f52f662778bd891170ea44454c6d875a31b2047c18d011d24a61a2892893a3251c4e8496d856e25b20bacd1b02e92d562888b5497d70cbc5f54c4d8f4e31322f0c2ad0bc10b463ae82d0979318fc5e44cfd901e342a5d2c79117492ea62f38ba897471e8c5d14b6d8bce2db22c2c6bd0b09300e2798c0293fb01044fe4957894e255a66dc7911a49334e3338cd296a71aec66d4a9d8eda2d4a527c6b5149d260e3d8898293a7205454e48a793a6229a1f9c04719f9012602483f287e301241f8496b80d225aa6a5c1bd0401352629385ae9a8f025402d4d4587a2132a6a1c6b90fb935064f188f113d5117e221845e9a7f176431f85fa9a7b0c840bc8c748c8b19141f28c95970223b464a84d89a771b2412b44b7877e12da69cc36505620b62684c7911a111026275840909c934de1818c1698e7162c2c48c729a6b0acc15a88dc9a671a7414187129a63036406888dc9a571a6434e8d2b13e92aae35a87dc8baf175c3a28aab0c250b463b482d109d52b8668d8ae087df01241f74d2f86ca0b62696c3510af61f82695c34f139934a616c876909c10bce17f82f313b1349e4e189ef05ca280a478c6450db223c2692c4a701e613aa238c4710b6d2f0631f85d917810b2e165862092ff0ef41e18a9285ef0b740bf82d885db0bdc176897e9a4700cc1ee4d218f6a0dec3fe474b89b222743a54d1f8672076c1624617952a2a8c30b4d1d91ce1f1a68dc045008e0b72340c6810ed5310662084d899eb33d40a849d79a3627d419289d69a370ca419689cc9a13) (ReplayFast.packedGroup 6 0x3607f800c93cf03fc6bd438781fe0e1a4ddc0ff1aa1267607f8d78932703fc50f498f81fe33ba005c0ff0015263607f8cd0930703fc63e497181fe2d924b7c0ff1465002607f8008802303fc008496d81fe2efa009c0ff002525ae07f897092bb03fc614494b81fe2c9a14ac0ff052905d607f8174929303fc5ac436981fe0da203fc0ff00fd25162f386bf16990cd639d87370a9607fa199c333134e0cd44ce494380520f7a492c4c500661322489c4c509922c6c6374911953217e247cc5310ed5238e1ca82da90f314244ac47858e721e1241bc6530bf51e1634e865316791dce1e884c68e1b296c4d385770aca2432380c5790ac615d4465455b89fe1e52232c47517c910360f680e105ad101e34c864f1ab50216042840286ef0f9426a43158772180217ac69f0ab61f1a177c6a10f810bae23a818d0b6d0b9616c8d0905ad0b8e0cf839a85931d045bb41ff877e1a6425988370f7d06f60de81fe8547038426d428d81ce0b72127c791172d080e2c58af3196a16d20fcc4f90f2903fe4dd82fd13cd003600680ff03f20bbc18a800c828323e44e3409b93de195c4d5400d9a320d2411082c912920034127820312960bac21486fb05ca0bd4003895d1af20a3400682210692001c4ae824f1af20b244a4894b04060bac17a814108521bec17282e306b216fc3af82b7001e070c12a82a31a1e113c2238079012e026c0b080dd12de03bc08080490b5e10542e68d891ad50a3613f87bb198a0c04146423984721c32146ca21144628a4512828d13b90bd61a4800d0442093c10182c912960bac17183590b7e1d5c15b8251036e0b62175c2950d8a094a171c349049e0884164894b1292080c2148d19001a001c4ae8d790df60b943dd834905c633141bb868b04a609fc1808a21144628a46638a2485c70d240e18abd04a209fc17582f505c50dde53e87bb1b0e3312172c36506ed0b2610184291a320d24006800712ba08841278d79056e362c4a1894504a6094434586c503861bec1bb83590592281c2328a0285930b2469382e513e627c44fb86d90e1a1e143cc8a2d11c10dde1108349049e00344a18251036e3432164ca7d1396270c4e289ad138e1e643bf85d90db21c3447088ed15a6187c16487ec85d709fc14a8d80851b1a645a7420386920034003895d0442093c009896d0be224943db811b051a094c3448943052a09b4101837705d61c021bbc28d04420d24006800712ba004c492811b01fe260a101c22106920034003895d0026249408d824f051a094c14a89430be225b468c8d79040626c2146c349049e0884006800712ba25b41ac8d191af20adc1bb8407051a270c4d88943128a07e412889cb138a070c206428d8692093c110800d000e257400986b306ee101c3b98d7905c60a323b9c349001a001c4ae8221049e35e453e865303f22882171c349038609444a18a2103aa2772146c40706ee1a2c1a4800d000e25744b683591a3208841278d790ee627741718a23051a0bae4a482ea8ee7101c006800712ba0d24127822112da0d6468c8d79056e25140fc83651a4e0bc4232ca05141610363878799197a2382203c377001a001c4ae80130d660d244b68a25138e0d9450382e513e50dde006800712ba004c3598349049e08844b685f11af234641bb820384060b8c4d5420387161eec1108203038626ac4718cc484070d6411082b704a20704679827f040625246c042f5880e0bd44f78cc713ed101e53681d513e10dde1c58d8885f7194c0eb83c71add0a8e12881c104d60a8a171c0ff03f20b8a176c879151e2a644968b3081ff003411080ff05f60bb418ac2fd05f707e40a2cd89135503fe15b822103f61e3c1a48949001a001c4ae824f1af2094c48980ff0cde051461b40ff86920034003895d04420adc2f781fb049e244c129878f129234643dd81411af21dcc07f83ed0c6e05162328d7104f60b6207fc0ff028a0adc11085ef0f1e0d244a58141049e0034003895d001e12ac3b5898d06ee0c5403f815f033a03720a2c221001a001c4ae8349081605146b940ff8442093c1a482530f1e07ec2f78d190f760504006800712ba03fc20582fb00261edc33c8911186e18dc203840d12d5101e1a4800d000e2574110824f1af2244c07f840b0026094c33c866f186d03fe1a4800d000e257411082b70bde07ec127891304a61e3c4a589490282003c0ae816101ba26341bb831500fe119461b863705ba03bc07f83ef080e027a4c6c78f03f60b620fcc141049e0884006800712ba0d24007894303f226341b2897112da03742058160931b088400681411a32250c0fc838b131a26f400f89aa931b088400681411a32250c0fc838b14ea0034174801f140126064f982e9140d25064de806713550836131825f04190bee205857c83f30d24006800712ba08844a1824f122635e40a081f9056e251468c81a5033e33441b3827d0b7e25b436a8797086a0bec4a0898d13d9250660d82510386094c3458d371282263c4c989891302194c2a58d170f7e249c4968ad315da1a3453b8d670e721faa17dc9f3138e0bec4c84cf98f0227aa4c1c221049e0d24129800d000e2574009896d130635d2175ccf905d52d3e3298239169d09164768ad3194e2ddc1f182449ae31edc3da86fe9a3334641808d1905f226aa68ccd191a5f36244d84d198692)))) (q (q (q (ReplayFast.packedGroup 6 0x342e569826499e71b046854bbf81ae2efa483c0d101b2241a4f3c9e70fc53386014810c99031a942fc4a3587520ebc51a864f0bf931be0598d40951700240098a8a81eb1a2c07a4239851208e218ec4fb063930be27c8ce09687011c6404a5389de294a563c4ef158d073e3c781ce8c3f079430f49458f2231ba459c7a9128917ae3b885ea888f111422387e08cb330bc459445b88b62d0a165c7830595075632c81d492271dbc48944d78efe135a31fc77f0c7d33863c18ce0987b0ebc61e4c8189de3202570c49f19e519163c186448007000c5704ac78f022b1a0e7c2b3039d35fe6bf83ee9377203c4dd4c8b8f06360a22cc04108b131ae28b8c8a97cb1db45f24bc18f062f02523c50918d525163b78a46914b198c4a245eb8bd622922ffc7910bfd243e2b5890e969f1db45a743358f1e0cd26b3c44d1acd06f613881bc9b4b03bc4f54da38eda2d143f140f58fc61a746ba4045808a03d403f4da193d6367e07088e49b3b155435287be970f1e445c34d9b8d961adc51b434b8d860d2a511c0110012288a6ccc053013d364e1d483af0bf108e6323823898b719441df869918b635ba6c6cac904922a0a6c3c557078a12ca6c2c7590d110eae1d583af0c39360e24a84f106ed36062a187c295970a8c32483e50fd22b2c3ca4d138db218ec6894d7d8d4235ee36c8c608473074c34e82389af3125427984b49aeb1db44f74c9d805e0f72570c1e7193917fe25380f309c9102e2ff87be84eb102c2288aeb04ea2a92459c82f107a22cc57049a39812268c5a94d51878a12ea643c54908da16e2477c123185121163d185890fdd1d2e21c8d508c7f1b644768ad3190d0b2e1f2863f0bb221143a588ef05952d3e2f48b4e810b02142db4c8f8ede12846474c7198e2326a2ffc92d15da20d42ff84b2977318f45dc4d7389fa195418e4c4b817a312a22dc45d08b61fc227ac58b09ea33a20bdc31902f60c7a6b8c5b5161e16e26b5c56307ad135e36c84d69687115c64b87ec947702f451d417b82f6049a0eac4fb03a9075e0eb8b42921f158c4874d67805e0f7a6a8c43f0c01314e319862d036e314a488c8bb0e7e2442371c45d0dc52d0e1e385fc8c3f1db45a144d791da2b4c30f873f16ed0b2616484d69a971e546a2c24916ed0a8e32483e50545281e503879485471e5415189148c4317a434442a397020a8c310416b82d6135a6a0c535095519062ec864118a9349e1e88669082502563c880ef0212041c04a81749a33162c26b4c678cd2319a68bc7711a89343e0e9890a97bf16245ef4d0d8ed22cf45d24d098eda184a681c6f50f8532060648c8099ff35044f94cf98dbe187a0f9c60510c607ca310cad30c41281e46d891e8c432e0447684d50e821d143f78a070c41338632488fc92370ed448d4ca38f2a18f44f748fd91fa24ea103c3bf040d327635f829504ad0d2e3d7834a972f0ac418c82d9145f09c46a543ad87560eb4517858b09a900f601e804109b5010e0218b9699271b0451b4be58d7619a43074b438d922e0a58ec6570f292c262c58c0294a715340648a5295fb24543ca4471831a11c2563c58b1939116622c8ac692cb00f402088e512c9268e22489a2958b0be418089aa945b16b427541d5877e2c0c54a81d5145929b63c78d02945b17f418e8ac50bb6177458e431d877e2c0c54a831d1739268e5a986bb07ba00d45d448c18f5e1f72412c9bf07ee26f23bec26506261faa3bac7ab19250cd62f78be4839f003c51640c3808e33e44fb40478ef2011c17e89c4808f1df417e89ad008e0bf45a1877b05fe1dd44bb89bf01de167428784e315fa1da43b0882506e233fa023c2fd0efa26b40e780c305fa2d0c17f87370eea25dc4e489c101de0be44d8837118de0b6c65182d7008e26bc3b387550ec61da415a8cc5065229b45aa8cf31156271c4db89bd08de140c2a583350f86270c4968931106a236c25c85b30c4a23020e7c2fd0ef626fa061c77d01862d0c3d482fd0ef61dd46128cef10160dc45368b090b8e338436a8047069e31f41d1827f0542025c4df89c1138e03bc16d8ca305ae042c08187670eaa0ad466888ab0c4a13b428880b7006600c44de89b70c2611bc4e181cf134533ce077850b15b632441d94cef85fa33fa668c0ef0a162b6c0128b3c95f70d3c57d45c786e2011c2e34c298012004c6144b5f8ee22d7a663c04f0801331663e81fd10a92d7e1ed8b5e997b0a7c39a4cb587b6079c49544b98e7612cc25a83b9016e12e43094c7d834e065c03f4c6f81de2c8a62fc05702192ce62858b389853004448348c98012004400988c886970d2c3ee4be9813a1cba5f2c1fb0c65258e4b183d6866b13ec19a4bbf80a604325b2c05716c92e5e02b807e96cb06740864b5998be1f022e3c80b0f52171a5a7c6b50c2929863bc877b14c1243e2ba890e8e1b12b4380870c9253127c2848928967b0ad45f44b2b8012004400988cc921f00440048013121d290e330865714852c9e00481e895c311e42d943d787b60f5c55ec43314ef004400983b094db203c3768b0894af247c46d85b2948f202c5954a338bd61daa516c1fb15c128a61e984c69447004c4434a1f8cc219745234a0b8d8211fc3964047808a011c16b49a594ae15cc4d24a0783da28161ac82d690f31bb431741cf9816073c4d446878d0e070207fc49f10f1) (ReplayFast.packedGroup 6 0x1c9c1da44258e4e10924b3c72712cd25ae393896a803f1c9c00f495d8e4e25724a5c72712950a56393829491731c9c45c49498e4e2522231c72708c50da6393836894bb1c9c52e407f8e4e01fa088c32b02212f1e68680ef00492a3e2c781670b6928b628484e0940b0a2438947c58f222e94077850f14591d0e1f286490db219140708a050c7d1866378837310010a3e2ac80c906760a3c162887b151e2a9c4968bcb0f890a3e3a18749178d07fe2a58651077e1a640ff87410e8a0a3a172c61905c91bf630c86fc85c7337c171487990f20b8a204c6190811360e6da82e296d32da41714d779b060b8a4d1c9a305c52e5e30c8b9698a7314c1714a47948e0b8a536ca6d05c51dd63ba82e2839f073c1714a618c322982662ccc505c52c7e58f82e2866b0cd41714a2f8c3228ba452c8a505c52d265a482e29a0b18646bb4b5596aa0b8a66bcd0505c5322630c8c88861f0c3c1714b2196420b8a669ccd705c5313e66982e297532ea41714b5396a60b8a5a8cb5105c525c64b882e29873313c1714b6d96da0b8a613cc2705c530de61c82e2970b30dc1714a458c322912548ca9105c522de45b82e2962f2e141714a7d962e0b8a0fec1fd05c518ae31582e28c4f189c17141fb83f60b8a1f6c3ed05c51bbe37782e28c4b189417146f98df20b8a379c6f305c51b9e37382e28bdf17bc17147878f0e0b8a3c6c78d05c519ae30c866a8f1f1e3c17146658cca0b8a333c66705c5080630c82008c6f18dc17146318c620b8a317c62f05c518ce31982e28c5b18b417146fb8c321bea488c61914f91bb637682e28c5318a417145ed8bda0b8a2f3c5e705c5012630c80488e07186438143f18c320fc2331c66305c519b630c866c83ff0efc27d854b03fe24442594add8aa62b726f9c6af0e59253e32787168e4f1c9c4a740ab81560f826f8c18118d937be3cf82ee85cb09ec381422984520b926f6c3390d422aa26f5c78b0f520dc440587fe9a3313dc68c4de9869e1ebc4b588fb18f9379e0f386149b730d9415883189a870d3c6a14ced8a962c4a0e8c0470f2a245c5518b03152a152c34c8ced03a20b0c3e34ced8a961a646764cdd9056337457145b788de2fd427a858b0aa216dc238818908ae36e438b4de5869e2f1266eccdd0d1937562a68dd49bc7144460f4cfb874a0e7c14c8368938b0e7c1d2829f06d10b8e67d89c484a70d141b282e282872634582821f0286094a6f0c49f0a1613226efc2a906192b0e3b78ac2900f201c58c4ddd8cd22d326edc79d0a7e1efa6ecc6a114310bbe19682ee9baf020423b4dd5831216d255bc5591af10c5634583148e7b0d7c39e47c186122adc3e04d3f87a215e46834d0b953a0f6c2478008962303545884ca58d5e1af40044b838f3210ac6858926870f0e1c5c146e595462c0c0e986e4976720543ee444d8aee0f3468341d1994a17ea0e2c1c503a22a4a1f0c533176500be017844d07c1340602382a90f4a0a724c9c351132503a625380e909cd32062a98dcc94570e941ce81a706d104463d2830910ee04440898a2a98db00946804be3834e0e9224ecb41067624e45518ac08937127424d8c6d12fe3202550cbc1154234fa340c7b10d021ff207bc74d17c502a607e80a901ed374e3b48a6894ef0f4c1e68a7698c71ec46314dd1808e1dec4f54dcf85e628344bc44338866004c004801107620ed4262443d8d5208f421e860087bf1d843d687ab099a254400483de85931e045c08ad30591336636d81f10c4509ce3fe82730d112d1e334898296172d1c66c4a9b95360b12147cb0b0f7d0a16147828515c53736350833d0f8d372e3cd86930f7d372644788b090472a5455188229b8f122439944db8b16136a66fc2b119bd01063e087c3087e0104356416986be0c240b487ee91830d1c4604993902a264a2c1c3690b052c161a4898d043e2c126e2c795008e25e26b7c64f1add370e1888273044d2386581891711c22b4c4768ca716ee134c3ca426186ba0c1c13087ec90f31e1c43c4dc1884e10c43684dbf8f5e1f7a6decb031b77245c2ad4d2991da2b4c43e8ca715922ddc0f683e306b2161c6944db98fd61fc412e8c969663154c68146e58d4e2cc207cc17301f113a62748a82837706dc0dd82d8871b0e3442b445d98fa364221cc4390bf101d622e80750dc936ce35e873483630ad40d8405d80ba04fa6d4c3d71b5132de451879d196d33760ef8cdc8963152429e84b11b65311662283ca9aeb2e744f745318a6216ba6a8cd7513e91026275840907e129be2a48d5093f30a9c15489f8949f293c52686b114dd071e0e386049b6f1af4334872c9b6b2c6c3638cd6972b2e543f14a698866004454545e1838a07bc2f049a7934e15c453446838d0608a26c0c79d1b0136ce61e85fc9b630ab41098876998730d461e85fd198617e264ec44d193920ee41d860e9b5f03340b04dad89e627aa0fcc65503f127c64f883ed13d530d62a18c34957b249426283cd157933c63cc8bbc8e7b1e94088858f0e7a33c20a7c3d708aa053c2664d418ec21eac3d68d408d9f13ac367853897a3076c5e84dab906222b423d4da98d7a1832339c7b90ed5010633985df0c3900ee020803b0801148e291849b09a92f463538bd09a9b17a46a64da783ee0b5a514c0d71451360e2f386631752183419a8035806a0ec26a0c3d70989)) (q (ReplayFast.packedGroup 6 0xf5c49584ad0f521db445385751a82104422a81e9049623363f0881d0e02392a453c7ad0f560044443cac511e61c0451b47cd97261eb43d587970ec21db42f9868b0d8e293436487cd0022004c00488d7114e350444382890cca243c28488cd0b162b5a4c2cac513a91f9609780da8e0326143f2876d0f561eb41eb87610e0213344c7c0d5184926163d587ad07ae36d4468812f130a1eac3d683d71b6a18e43d787610ebe1db402382fd135e235c28182a9064e1b1c2ba87951256133449081c3016e2cfa4c2c76d0ad6261428a8d40930b1eac3d683d70ec21d7c3b6856b102e13344c78e1f0d8e24ac3f08031069e07a2468c7ab0f5a0f5c3b0876d11a2132c26685750022004c00488870a2e3092468c75f0f561eb41eb89a1025e371449584ad0062261406d80fb11a219945b34985819e26444c24dc58f561eb41eb87610eda1b1c3e68011002600246a084cd110e145c06d49a18eda1eac3d683d70ec21c042668991134203544c2c2ff1309264633284ad1a6e23463d587ad07ae36d43af899110361aec4958c131b8a234459dcdf505d22cea6e2c7ab0f5a0f5c3ab87610ec61db41a787d11a821334080803103d206dc16e81549323304c3d587ad07ae36d433687611322145c3e889589b6b1eb43d5875f0eda33543098d458d8e1b24593c013164d26463d587ad11a215d44c5c2fd11ad23463d687ab0eda262c36386bb009a23446da8d4093172e4c3cb86390eda1f8440b88150cda39246a080ff09da145c4c589910b1635146e24e4b8f5a1eac3b68a3713d215d46a087e1102a19b428b8a789c930bf44de4df59bea33ea47cc487082914de1cf83a506de25b2297c52f11f114d629a85370ed5391e1978d028db71b6c1418716908713f42a588430f2939160cd807e9c87143c5254e41890e06b42e94e3f8b42200271ec3ed0a1a104a71dc5110b3e01fc02184870835313e24285130b2e0fb46278a77082538e60d58106913f252444f4e378a4e14bc2624e358356042a638c49f18e138ce245894a9c6319942f38b4c9c5f0fb45164c3f8f12167461f49e58ade1f824dcc9b913c938b65148e2b8ad61f7a712c5cb0baa05dc0d68df980fe25243778732959714640d585d491c30cac6fc47c18efe2b2a0a7c577029d0a8e3bf82a28e871dfc3a1463b8c762382393c38b0e4d0e363cf87c084c31e9413041f382ca0e320b4c7a502d107564dc81d4807f00fc0f94da9884e36a25e8c33917a138263bf8e08921f144c48743778f060dda588c19f162133663238cd889b71e0426d4e038a22380a6dbc47f1b6d28a62898e248c33203c30c445d80f211724e0c517145126962b589a4903720546c845b18b62206a28dc5b10a3514762d8851c8aff16c42bf457d8b6215f228fc5b10a3d20762d8881c891b16c424645ad8b6216b22d5c5b10b5516a62d885a88ba7174c4e045cd8b9a27022e8c5d11381173e2e789c08b97172c4e045d58baa27020d4c1a9138106b60d689c0833306644e0419b833627022cbc597138115862b089c08abf157c4e0455d8aba27020d5c1ab1381141e28389c08a1f143c4e0450d8a1a270228cc5191381170e2e189c08b9317244e0448389062702245c48b1381121e24389c0890b12144e045c18b8227022dec5bd1381167e2cf89c08b4316844e0459b8b3627022ccc599138116762ce89c0890312044e045698ad227022b8c571138115be2b789c088fb11f44e0480d901a27022b6c56d138106860d089c08ae715cc4e045bb8b76270240cc819138117162e289c08a2b14544e0456b8ad62702409c8131381202640489c0902320444e041a5834a270240bc8171381144e28989c096d71b9c5b54e298d6a2d32713c76d0d8e2db2712c7610f561eb44874e238f1a0fb43194e21806a33524dcc2fd1371153e2818a8288d311a42a785b882f70d0c0bd4a5d87a2145c52e4e1f801e001c06d4cbb8e9a32ea4f6c587030927064e082fd13d90a3615a828c9c3b1e3c69c4e1b84020b62544c7370e7e338c3ca42ef8f3e0bbc54489729c3319542ad4e17834e25c270acb1d0dca245a709c3390c7a17645e84d5d9aba07e2659c0e11965384606784ca99fb33f403f4e0f8bce1daa706c0eb18d9382e1948a8c9c131e6432386a105121b645ab4e0783a628c26facdf51c0b065c4a44e0387da03a2700c6370cca0fba6ffc6bb175129f62848a7c957b31a43b5490f8ede243c55e4dfd87a22d4a6fdc7ab0bda1b9c3444afd8e862bf26fccdb102211f4e1cd87d307452fb640a8bec9bef17bc3c782b30ed534863c58d209beb33ec1ce836d18f937a64ae83a299f70e7c1d2829f12b92aae3b68aaa92a703ac16b474391da1b6432183e512a61d0a625c327058929ae0fd8b8514d60b6261ecc4b019630f2620c33b158128ae5c088ed188105ee67d8a2b032e25b2006c00f044200340bd4db58a2e19b261dc49f0f1a1daa00ac5750ac60052393c727187535de3938de899f71c9c67d49c58e4e27120a1c72702851176393845c8b071c9c2c14b058e4e2c1253bc72714ed00d6393803494571c9c5154a8b8e4e2a2a66fc7271aed246e393891a98fb1c9c63e4cc58e4e33124ddc72713752636393898c98d31c9c634442f8e4e10ba4b8c72712e125be393896e92db1c9c4b643b18e4e0ec21dbc727076d10b6393842c876b) (ReplayFast.packedGroup 6 0x1d8c3af876d0a9a0c0c626897912e2020403b81a704d602ec0638137036a1d2415684b30c0a0ee441f8b53171227ca09bc137065611bc4e689f3102a25ba0dac9b9129a277c130883f15c6181410b85e3060e06d40f6835a84d7153457c8d79077209ac4f5445585fa0f62208c077034630740ae80cd025910261ec87ad0f560f3e17e8a3685ef365c1ec426b85ee18320dbc7ab0f5a01441ec834f164e0d443e887cb01b602fc5c987af0f2e1d5c3b1875f0eda0bf44ed89e9132e102471383cf0b0a27cc17889d9183a1b643bb8411036e18240f4836d04d600b412783a308aa27ac0d5846709e61534632441186b62e1c6d68d8c88130f6417e8d3712f22e4c3d682fd13c6036c4f487770cc20bc44ec84830ec61d843d483f1082227ac1f28409170224542ad448393c60d444cb80db13d201441a784030fa202fc5c987a90f5a1eac3ab87610ec61d7c3b6897100ee120c1f780ef05ee29b47104483937201dc03c84ff129a277c3bb8b270806337c3e289f30dfe2c844f586370c16156c0db8915123e24740f48ad311b621b401685b709061152208c24f06de1f12204c3f101b627a44f184ff0f5e276c5c9877700a20d3c20187d10f9602fc3d487ad0f2e1d5c3b087630eda1eec208860906b6102430fcd8d13e518260db8200882301f41b687c51b4235a2204c9e305ba2e1c07083ef082227aa1adc35906b60b644ec43f3890217521ecc0db017e01440e18b930f5e1e5c3af876d07e60f6419187cb0fa20d444d589af137a265402382a901920b144398a8515a6245c2048e27079e161430689c70c721e545bb8c2509da13f42c381ab0b9d1026028834f13561ebc4d782a903860c8c06d89bd06a2265406482c5150a245c05f875f0eda26dc204815500a226dc3e580bf0eae1d7c30486390cb633544e384430e6a0e3c0dd460981b626f44db80470ab510466608cde8813100c4d58047006a183431c855a8807001400781e887e71eb43d588d687b302fc0e080db00a2070c3d7875f0eda26ac4d789bd008e0aa427e83d90fc234b422489950c1a0324193863910e90f6602881c3017e070406d89bd0f5e26bc1548c2509fa011c3d687570ec61db43e4881b138e0fcc201892115760b141ec815488072a0c3ca8b6d11a50fce1938325132a26a40cf81e503ce01bc6d7842487b302dc0648995033e05840ad806b171a0b4e4ae82da8383205c4f2415f835a257205fc0510f5a1eac6a2405181b602fc3d687ab146e1db43af8b450c2a0f3c30783d9175636445c982d30cc627cc4d58a750f5e276c3bb89e313d218e42ad891515a62e244d5891f113613fc1dc87970eae1d840af89eb07e60704201847308120ffc025805112f2143c71a440987c627f4275835f130d100e3ab876107fa100c1f1805109ce143c4bc43f397122e2c23783fd0806013c4fe415f93c627a43bb86390ab62474436891f11b6245c54a891515a613fc3d687ab146e11241dc87af0eae1d8c57780b707e6057c4cb43f3937202dc4f186390f5a1eac51b8449088627a44a689df0f521ebc2db80c1102e25e43f081ab069e1042169c0bf0f5a1eac51b876d0ebe2d1430a83cf13c6036c4f48b930eee183c31c855b122e2a5448a8b8109fe112422183b91b221e5c3ab87610f7619b440a89931356265c17889d905a627ac24a8aef06ee162c060858712f206ac2e842d38eee18e42ad891515a6070420485870fde0d646b441c181de053e1818978817f02fc3d687ab131502fe6c880db0f5a1ebc3ab87630ebe1db43638bab0c2a183c1e7844308920f640a782fd05fe070405b82d307e602fc0af897487e702dc3d487ad0f561ebc30489bd034e032420889950f960582169c0b705d228342988351173107060a781551b221db43af86c70c2a0bf41e789b707b2183c06d8b93184a18e41dc87770f521eb43d587af0eae1d843b189bd0c1201e403b822b03820b741f987c5137e2bbc54a8dba838318240d380770ec61d7c07383b1038207ec169881b0cd918263ab876312ba0b6416d80eb01ce01fc0fb83b082bf0d44696815f02c22e3447145319332032450044118ec61d7c20880eb01de039c29883b10ba2146c08682d300b6070403c822a85a707ec169866d12920e8a208c7570ec21d8c16d82dd020e0dbc1f987c50a62146c2e842f7970e189c3e2424b80fa27820a7c75f0eda1b1c5d58d910f561ebc3ab8763069e095c12a896d171e0bdc0aa410185d2280206dc7ad0f561d7c3b683d701b618543638ac513aa1c045a240db81b626ac3808d8e81b7092c2ba876d0f561eb41eb88a70ec213346c4870101b610940678a7881b71db43d587ad07ae092c3b08575099a3624380814f0c1210443f0881513e612b472587af13b6205c6a080db07ea2e4c3ab875f0c3e06dc4e68289060625e4285810107de27ac53686370b16276436a835b15a910466c4876d0f561eb41eb8761049615d42668d41114e1d5c3b1870106a20d3c0f481b71c3e040416e8a7484971db43d587ad07ae229c0088013110d053e3d587ad07ae36d206dc7ab0f5a0f5c6da87cd01b6278c4688a1a81b71db43d587ad07ae1d7c49588a7095a1ea43b086650cd2243c125800f002615d46a084cd0a2e104406d814f1199229e3d687ab0ec200c400485750999092e3d687610f56243c33486650ebe))) (q (q (ReplayFast.packedGroup 6 0x147e3c88a3288971dbc2bc844b08a625442638b110a3d0f7e3b7857916ba1f841ef8b2c9237076c300447388e61c62223c76f0af204bc40b81a51612269452687610f561eb422380130022002448d8c2905fe34c2223c5790fc21dbc223895108a6174406883e102b9147e24f851e9b6b1dbc6da4dbb8a3206ac0864db5902e38b26d7c53302fa16aa24dc7450935228e40a856b11462b5261fc49f0a0e1322406c80d187d2236289888c9b571ba434483110ff936866e587bf0d4a09aa55ccaa3157131e63aa8c789b3f02642ea44af895e0a726c2c65513aa0c7448b4abd8e262af43884b5d90622d726a2c6610ab531ee4188c7a9a8331f46114d3b805e1072611c0431bc5273640c839f139a0e720fcc4950a3201e402b81f918460432685c1ab0a32229c1cf83a506e20dbc4ae809d15fe35242ea417382e601fa4e6c19b129105360a689cc957b02343804a33856628ca301c76f099a342c3018abc9613205c5844619901e18644bf85d095c72b8c2634d2983f617bc3338e2299eb161c2c5856b0a26204c24285ca97bf16243d18bdf04ca022c54787c498f71db470747098f321c2463d442581a2036421249138ac61eb4250891296c7158c5b14cf184fe2eda671c49509de162c5a84cdd81de142c56d8791093e0fc464884e5167a093c5c3845d04ee060c0214019865a33c44938933125a21ac5768018998f145471c4cc3903225fc1d14cc18ed21d6c251849f01f20b6a64cc817193239141d14cb7869e34ea64cc1ad102e0e8a343c5f10d0e1daa64bc1790a71322e2cd85d098cb17b43444ab594a6032455a4c638d8e1ad40084c518b32157c2e8487990f21bb43338c4f87de18da0fcc07f008606a447c810b07c6367a03ac07503f1312e3a3873f061130f66408a6298332bdc5294be78b5e149c4ae8bd989161752566c77915992f263cc8cf492a70dbc4a94bb38356165440c88f312b92eae0d5851502192cde1548c4a959b190c36c8d8d0f2a1cfc56642498f2a092459b4b998b16135a5cac58719b52e3e29385aa904715644114b6d8f3e2f6259fc03318d1117e0e180b700620b1446e4099898e117c04c810c833306a40cc807e9643128c1da4b1794d215ec5ca435584620d52584c76f1c552bfe0d484870ba50c5618a87da95c7128c1e983b495ab144c54fc4850ba92a4e21384810ba2060c2d74a4d8ada145406a8ab30b9e0f840ad49a58f5e26943b787de9493223c2e84a2d81161f142da4085923e236c44d858b09ee196c23780850079286e28b8958941b27cc6028bb2940f056c015815c8117022c2da460f8bce183a01ec58b122a2e0401e84d1075a2474436891f11b62b4c2db87c51941260e40a898293fb0ba44d549e585d20bc44d544f589ee196c50384f493c3205449b408b811616ca2cac81903560e8a17bc2f70b2927562818794917b1de432385d903a61a746718b1c8e0f12140d085190ba9172628186551a05098e40c85c880eb0f942ec83bf122a245c48f8b8111da2c0c44d8c8b11ca2f0430e8bc9010e0ff40b68263117a1c1c03a445d9bc603bc22e817483971aa434a81ca93732a5458184b30976125c24c80c71006072e0e587cc90a72a54581885293531dbc2b587da93430bf44f448698c1a110c396484192920e3c71f45478336167c2e9426d84da09a46c28c62888b0cb454641118b9e11142e940838ade1f6a032c4f90b160a8a00ccad3105a0cb43cc869d03a60a243298c5118ba21a43c28c49173610f43008c610e8e1d140418b89003205a422b8065022226642a387e91081266608981150f99264e1f7862c93231e44694498789ee295214ac2950e6125fe0cd81ad00fd25d612487ea926f20c4604490f8ef607e2479c48b0ba5172624585c91bd123861f28cc691a320c43b688131345138e28c80ef162e0fb427181fd1c75233603b8e0c914f03bc0d5810b178e015c4ae824e914712144474897890a199c28683ed111e38f42ea841b185a33da447c819035a066c6fc488d894215744ac4887893e1e341f68a2d0cce313a43ac6e71be521be3c6849f1c5d0f261e4888f01b5215e60c87dc907f209c05f44f1892a13c425a483180a22b144d880511b1120be4dc8cb6905726e44704829937230f22dbc9b90b6d20864dc8cdc893726e424d428593720a12020c9b9008107ce4dc81f2822326e408841c593720712258c9b909611f464dc8cc28f9b26e454947cb937236aa3e4c9b9192d0d8e4dc83628f8b26e442b4701937221ba356c9b912fd19d64dc8c9880cb26e4032460b937219d22f1c9b9112d120e4dc8afe88ab26e45714421937224da208c9b90d5910264dc8a4887b326e421043079372208217bc9b910510ab64dc888c84d726e45f34217937220ba03dc9b900f506de4dc883e826f26e441840db9372228a05fc9b9105501ae4dc8a9e80a31eb43d583d9079e115405f81b703822e4c035877f07b2036c02887570ec627a432584fd0f2a0bc448a89d9170204dc0da80e101de2c244f541b585ba0b6c1b68608826f053c1ec406b836e0f6405f87ad0f5e1d8c3b682f7081210d40e08b6d08aa278c09b89970af62fe44b8819f00d610440b0413793721ebc4ed8b930eee036c4f486610ab624545698b8b123e236c48b8a95105a248427e894d13be02fc02881c30f521eb43cb87570ec2) (ReplayFast.packedGroup 6 0x8fc0a6429385260532039c23100e50896112814c8447088c0a64247848e053235cc6b902991ade35b814c80db01b40a64221844205321a9c353029907a611881e880e308c403842a184620a82113c231044d29de552814c84ab09540a6406f80de0532365c6cb02991b36366814c845b08c4116425784ae0532539c231152d0d5e11883568d671acc0a646c58d8a0532361c6c302991b26364814c849b09340a641e783ce053214cc29902990d361a6814c86930d240a64a6586ca2e5a52fc4ff0caa0efc607855a8d0f143c2e745f189561a1a2c0c5f10b01108e05e8422949b20c457d41df8a16077a10fc21f0299077e24f8c9b156624941d84001839a077c000425184a20532444c4f70a0613f417c82fd184a26c40aa87a3937a26fc4db8a4708ba337220fc155022f26fc4a289ae814b125c2c487a3083e1ddc0c887950dba245448b891f15a62e8c54a88db151e25ec5ba844b149a022c2da80bf1112213c00e8131014a209c622811694bb1ddc36c8643032129362818ce88f431e846194233865608cc3518999061928c64f483d1111a366c49549b9890a19a439a47138ee21d946358a5c870f0e1c0a6434f8d161b241a78712884b1f14643434f8512053214dc6550ab60efc48b89b91606109462142758d9a0d3c40a829b04ea274a50ccb21056a1daa4fdc69d143125d66f2814c911f190c2c587a51a9521a64ae839c90b3193c6de8a308fe3196c0238afc8f93073c3ca4473851611ca38ac4670e291cfe3b78b628d7f1214333888e8d7b198c35e88688c3b204c60445e3978a05322efc6bf0299135e19e86e484bf1c6412f871088eb157451b446d8ef22ee20ccc485033106464ba879480f701ec42c819087cf191c36c846f08ea11b45c088ed15a611342ef84d70fe21fac0f8873f0e821e843e4861d055a05ac1f345df8c8e1b64237847508da162c2c785e30bbe20f44fd8cd8944b15bc5b5855f11910d0e14d83430741288627685ce919715844654a15890a146444789cb0a4e174a4fbcb530eda24dc6b589289397121456549b59032223c39a85d10b3625220f2c1e50299269e68b87730ed2128c250844f151517be009800900220eca1dbc5ef076d1c261448d7c89df1a64384420389de080a486c6a11bb22b643e348cb919615bc4d348cb921a15cc46549a58d421c4a4d1c65b131e2fc4603498f8cb627520b5c58d02d506660cc85d28a7f27bc32a89e288bb03bc3a6875505b6117402b895c848b247c46d891715462454569853f1aca376a054c5f30a0e127c569824516ee1d343c880f70b0e30fc6388967088602a42e6498d860626aa4bdc265011606da4b7c35917f52546532814c925320c44d1491b9bce0532488c96f0299241e2a587be91e31a6460348b385360532442c6b119251ebe2ba8bec8ebb0d0c0a6474388ce175237dc077032e37c2368c08b04ca196233dc4ef096509c6442822704e218ba2e3c34f0299160e2e38bb489b326fc4bb8adb1379114e56d89be889b162464640a7814e1362225c53d0965111e2598499092e1f32212c6a90d2a2a5432a83bf17fa26e21efcbe909190bce0838d47021108a627c874283c717bc0fd878f186e313a0e7c921122e2aec58181e281a303441a88d2e81a300f406880f996ce278a068c2530ede15e406880f915be2d743f087ab0f5a08ac368801301aa28e417f890681f3094c07c8db51a5d03e612981cf13ba206c07c8a2504a6034453f814d14422b0c3458047131e10920e7c0d104a615e401e814d102a27940e7822904562b0c36882f3079b299c4f942f38af208ac561867f0cf61a2c40a88b3079a1da424983df1b72160c179897b0a2e2d921efc76f0af22f846e883df112210963b7857917c2193c212879505fa13dc4df44258af2245c58183950772341c61243df9ba22f344f789db13d61e9432784f70b161e5448a891d17022b4c43684d517162e245bb845907a70a2c59743cd84561dbc5f084cd09920ee41e984ed0a2e34946dc8c690ed61e3c4888a83122e0f345818ba713dd0f3648a891715a62c0c1ca8a73142a297c36c87a518b10e56327891a84571dbc3b087ab0f5a29dc266422981aa30720e7cd3f14f203e669f8c2481a3094c068844d136903461e6844d0ede24a42bc80d1039e2cb2068c4290452373c40a88b3084e1dbc2bc81cf1586114c07c839506de05840ae80d10259073e3b084cd184a32fa07cc429084e073c07c8424839f1334660816081f303e400781cf0df608ac0ae839b049604b2115c98d073207dc13e40f9975e08ac116839b1b4e003c07c42298f5e373c5bf8db905620d94114403d807a094a134c7ab1555094e4d089bc810b262417f89e8807b34bc1a884470896011c45983510af20fd469b8c2516722c4406a83df102a0bf42818155138e272c4df82530cb623c44d78795122a2b4c5c48b8b010a00f41dc80810c6a25c2129c3510f5e094c6dc809304d20a82301c9e513b1112e65f83f506a2111c4a888b30ede15e422589f7135634dc178897913b22ce40cf89a519fe056c4188da30bce1e3c29a444b87ea0d4422385790eba1d8c3b48ac3089626ac69b82f112f2276430189a587ea2ce41f7876f01aa067c2bc8b1112a222cc6b3848f099a18d43b2875b0ec22c5c56189f719fe19e4337862c92a31dbc2bc88151471)) (q (ReplayFast.packedGroup 6 0x270c30e85e90eda14ec6bc88b5117e2e0455d8b3703862d3c5288be5005200cc4db8cb302050f3e3588dfb037a335a1aac355102634dc60983859bea365a1aac81313560554188cdf518490a56409857306a2354a11fc3bf078a0f1c21041c1890a199c5b541ad8bb61a542fd4159835a056440981c10ade06e411f8bf884e709fc664423f902615bc5f78481012606ac1f985d10a1e16bc549818105b6365a0e0c3cf035b06b44d541b98eaa1d8c3ed41ad9026235c2b7893702b234b447781c1068e274c4e189af18160aa40d684ed02aa30944e58515137a032425b41ad902615bc1f981ab184905663608a370d82262a06ec56b0a2a1dbc21940939b22037404985a10b32252444282ff182606ac43f82e919e5024e0498d91102618647198158812703743608093035a304c2af81b8835b03743ec8d91035626ea06ecd91012608fc24081ad0b7a157c6f580dc847f364460e81ab0126204c628823f0ade09b64c58a36847f204c6c88c1d0f52302430c89cb0b42252439887350cd61bb20dcc2ff146d06b66c8848b12961ea4409880702b21d342d08cfc82b31ea43ff88010e9a1c7458c40dd8026002400889ff05d22372049c7a910261ba435880930ff61d3458c80dd0b8608fa06ec6e91026024c40080dd035a252a06ec8130dd21ea404987fb0f16362a049c7a90d621ba440985a104e60a54049857301ba1a2428087510eb21d9c34087dd14e6056206ec0dd0f1605662d088130dd21ac413987311292362a06ec6850b42204c37486b104e61cc44a487a904da0a54404880d08621ff40ac8a2f01ba1f746d58a8b070a003c15981b90be1056643c81bd03f6348411340dd8eda024c2dd88130dd21ac413987310b421ea4136807f012e252448c829510122034024866b082a327c00382271a42362a049c8130dd21ac413987310b421ea4136807f0126118c4a48295123220244068c091aa6201c3a8874d0d121ff46d58a8b070a0d54007800703c60f8433581590e0e0372139c5a10d621ea440985bd0916201c03f87510e9a09ca11fc7a910261ac439887fb1002215c3ac874d10821a2458c8311047e15cc1aa4a3d93e60be451e48cb825e232a52cc949073528f64f98a7b00ce2962013c7550ece009c51e4b659546271c5de833b135528ae1968cec8deb0f94515465b9bde196c37a4b638daa1e3c31642f381ce0bca59cc49f0a12345a1c3c3d1111a0e1a597c3f114d92cb627684f3114e26fa593c9490b292c162a587c6849313dc12447218dda1c8434f47c99b1e309419b80c903b6011c58289c70c9e1f22582ca9b1392032440d8a85054f206c15482a7027626b41a38df49537076c5824a85866e076c02382c5146221ec5428aa7122e055454d854d14a61e5425a89bf0c7a124c5aa4a9b8a32272c453853b1af226fa25bcdf5136e0c8c32a84b69463076c19b89b70caa0ba425b89ad0e8e0aa45188116896f0efc1628a9b10f61d1455384b6962f13fc4db84fd09e613b44df88a702a906860d088ee921324242d94a6381922a544118a5314c522a60d58c6d021601e404b8c99074a0d1c454469f8baa35242e945e38a76154c26380d581aa23ba2b6c69f19550d361a688ee866320c42f140d186620cdc06888ee892315b4477421d83ee0874248465f85121a8432f4b1388de2432546c4fd01922dd20d2c1a511dd197e32f8c06939b0cbc58948f3865e2a320d6c1ad11e5267640b89a88447088c4ce49c5903227144e64b118cae3852585c65513a9202640489a896131ddc5c44a7d893e29f2347c79b0d1e356a53fc7770f321b5437787ed06b2330a4cdcaa3160631543538cae932f0edc3164367835625aa199c367066507e603b81f8867f0cfc441826a932b20644e548ef932a0bf44cb46c58b8e244463e836d05260e721b3c99b06720d9c4b5815486cf266c19c832318fa065c10f8367062e1b1409382b9015e0c643ab87b985b63652362c32313360ce463e87b911f605520a1c33911660ca41918727033e050c4be86b30d8a23bc53f4143833e050c4be48e78d322ef44738836909f25ac1588e1686971dbc1a5438783ca0e1a386c4811b65046608c884f036d00f63dd838b132a1c3401e89d2938b0da40d689c48b6b098c39a41f38a961e642c583f715e616d40458265067a07ca582c6a7051d1bee0d589490e561bec2e94afd835623344a4859517ce2eca571cd3b013d19363268c84954b003c15a8e1a8fa3195c1df84ff0fa117f624c80bb096912c630986150c721a2c6ad44478d1a18045cf85fd0d3612c42ee844689932b8c2644a4d8f562a92518c3bf16150536526814c868728c40a6427584ea0532138c343029908c6118827095f7366c0a64adf84623702068c23101a100f6118803c95b332dc0a649d78462275a14ac29502992b0e65a814c86970d2c0a6424b8462092a0bdc17b02990036006814c8a6f14dc0a64aab84622c9a201c23108052a966a1814c952f35dc0a6414382860532393c72702992296452814c951708c46e14a7f960a05324f3c9e7029916062c0814c8d0708c43414003800605322dfc5bf029917ae2f5814c933b26740a6422f845e0532217c42f029925b64b6814c93a7274c0a6496b92d6053200fc01f029923ee47d814c80d301a40a642438486053210ec21d02990906120814c847f) (ReplayFast.packedGroup 6 0x11862f48e2887ff1eac1ff4427906225d2210c76d1bfd10063588dfa83631e440d843ff8d6a18821efc00713e50bce06782f2827f2c84708413d8b322eea030c13d027e01844cc43cf8ee210a46d44349869223ba112c22518c9072e3b8888d0a260f4424286691a4e2d842f78da90eca072a1aac59d17750cce2a58aa30c2e32b42b6882f003a2f5a052c53d01490abe2aa86ab0f7d094636b89a48233098408c830883d707ac12889cf04ad085605f8455104e08541578b2886170f7c39642e79a3623ba172c08117f61e8450b41a98a3206a20b0c16111dd06a602b81a9021900be017841685ab206444b42cf92ba0e3c245873483bb122465e414381f61eec0a1833281e320643b88b1f07b6183c2f386ef0dce25fc1eb84a10aba26d4245872500fe166c2e7850709820fbc0ee878f18d2337c078853501690776629875703ba330a165c3d10ee2179c452858516c228dc4bc84a1116e1dc450d8c6b13b214ac0f4878f146506be2f389f513c627cc6a888151306389c5a986bb106224dc0a6835107aa06bc2bf85291bee180a15dc56711dd0aae46588ee854f0ac433942958aca23ba13ec78f07da34a47018b55076a1d4c2528ca519bd08ee3cf85591c8d03764d486c70d6a0372116c78f042631f40d381fd12e21d9c3b486370c662d7c377866e8427035c5df810d12e200a43aa84ce840f167c03f41cb8ee215a45b941c183fa18ba0dfc3d5123505ce2cb868682b31bbc39740c3845a09f2049c9ef19d6278a003cc1d1b2206ac00383510381001e477817309da0564003855f1b22274c409893701260bf447789c3137a0a9c0de40939b2206ac0e080070f5a204c2af87bb03961f6c3a68753012625241c7859b135614e417881791ad22762049c0070f5a204c2af87db0ea61d343a881b901262eec6c881bf13b61e940b9850f13d605644f480c309da06ac218859506b2077410387350e62174436a827b05ca161c3fa83890c4a24fc16e889d1065081e6c8859501262eec00388130abe06fc4ed87a502e6143c4f5815913d212544e589e3126e27bc1f784ed0916098c03f89d904f609dc15582cb0c6d07762cd8abe8397001c2af8d9113a6204c0df89db065624dc4f789cb13c619540b9850f13d605644f4894d13be148434580bb03a626aa0e0cd91000e157c40987e1074a25243948c8a837f36441a389c4837b032454241739026001c2af89371b22274c0ac81ab1396173c2cd8949084e1754245853302e601fc2ca836d0c0623bc17482fd1402280c2988b17146105ce1a8815d140e01c20accd911026001c2af8937183a272c28a891282731e942908db10fde161c230810f0612312c18582af0bf2085435640bb892a0efc27f860111d623a44358aa715de361c25980c7017604e411d80e9842608543e6405185b20b6c0fe8172805707740e54023945226a2003cd91000e18e404988130e0a03a4015863d0c9629140118a4f137a26ac2428b47137224dc3b68c8906460d1c1a889490a7635345b089af11de070c1dc82a901920b1443d8aa715de12ec4df84ed0a8d00ae00380e90c72204c0ac876d029a01446c188d11bfe00ac5554159800e05642b781bd0cae195446b802b136d06f631c8813144a270c2428a4282b3001c074809310261c140ac8a4f138606e452184850d7e00ac44b89cb13de17444648a93182616bc0c08bef05ce0b6c5014159800e03a404988130cae19544db809b090a1afc01588971396174446b8a93182616bc0c086c117de06e416d82e7135903a631c88130ad624dc01188a3148626dc32a89c2804718f432589c2800f30740ac8355068e024c35888130356008c6fd802b01d2122c003850f0f1a05b41e781bd037e173c26f88a8837f06ac287816d0f1a1f5c3ba84dd115106f628781bf03720aec2de867682db2f1c4b8400781d2122c015809310260fbc0b685c315fa03a4409848b00560fbc0b685c30d621eac4ce8dfb0dce06ac1aa85c7052a06f4318872b000e2a2c2ca4007801e001c06f805b021905b63d586b103721f6c4b8874d079d03a61aa85c710261ac401586e71bf60d1c5b58731052e1bec113850f03c63652015c8130381008e0d58159052a0d542e386b10f56267421488130056143c07484850a8e174c4a487310dd601fc4ad802300e503a61f88d950f2203bc0748107004a037a015c15906aa171c1a386b10f56267421089a102b236542318355068e171c210809317761ddc35887ab133a1eec17e89eb09e6278c1f2802b01c2039c07588e509562c9c10382d5059e35444af89ee8057056435887ab133a204c14a83550b8e36541a3842105fa118c4f189eb129a277c0498afd058e06ac07d842917761c142408949164e16bc13185b512ba0db42e887310cd614ec3eb86d511be05b40d780531b3200ac08141af83d229420b6c08107ca1254279877711de001c0d78073013e012c25b80c70176209c30288b110960ffc44c8b8118e613540b680a287ff0ffc20083bb08f512de1f284f30eee35e450788b51176164c476885d0c460ffc20081f107761f2a240c07d00ee254c100800f000e016c520446383560a5440986b10f56267404984850a321a7c03e80eb12a6041c0128b5b040110860d5809317761ddc14a88ef0d621eac4ce8813135626f44d789bf01920aa42798495150a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6152806306a2171c1a3802b0cce001c40a81310ece1e0458e82fd122a276c3d28ce2826326ac0de89c281a3104c67b841a808b01145a4408f89fa261a031cd95102a37d460e404b94fa1bb4437403d8ede23d2015c815005600f4025804f8ede28e42ba8563180222143ee404b800e00ac01e8777102a030438283470b8e0d444ed89e30a7e25344ef89ef0f4a275448a8921122e247c48e813915a621945818885171626ac53a8c4901a204c42c5858913d6012c3f6835d161e018c22a804f050e023a025c1d313be001c40a87050daa1cc4233806306260c0c12c820d12f2012c63e850b183d018e354855100c60ef422041318eee275448f88db122a2b4c281819104ca11c437140d18f1e0e3c14f8397052e2524181800b12f204ac4b880eb030a33442d4403d902a00ac3b7803d0696274c2e38a4d04ea158c17f8b3b185100f617e802b01a200f45b340d1902a270c060c007106227dc35d8663099e1b9c185403d807a001c28184ad01a2011c32a8b0b03b60ba448a8921122e247c4168ad315762c0c46d81ad01820d1c09d82ff0f4a0aa459b8261172203144a38815135a25dc098876312e2020414f81a7176e20aa098c0b70f4a1dbc0038815096e075446b86b108021f6c107853b061a04c46b841d58ede158c18a848e8183205418889ac807b12b440a83510af2354c01e402b902a130407c80c1053600ac34586c31c92001c02389c30caa2c2c0ed88a08057001c07c802b01820a6c02388150982075418e8e490586270a18ec81503aa03244de42c397422bdc585429b9356030607c802b102a13040038a4305fa27a4161854d053603044f489ef000e1ddc40a8d8503a6171c4bc8df514e90b0e00384fb102a1c1415d81d513a61a2c602877703a6228458e429b800e27a427d854d0eee1e5448b8a951ae907561a881d4844b10d418e41d585761f820e6c2bb02b500ae07c8253102a13040158039912227ba015c8150eee001c28180390d6210a4373830b0c721e5448b8a95086a2ff448f88db160624545698401041e0efc6c28b9d089612cc0e187410e8a126454785f90056074c4e985c71166095c097873100d21232015c915105a251c4d5802b039a0b0c21182251bbe26ba01cc81509820a6c5b3881509820a6c724881509822244023800708a2004c008800900720e9c585891703aa235a228c81508a209d40bd8c2488a3001c40a86c1086a011c0ed8d84886b14ec2a683510fc10a6e003894d13be27a451b89e313de22143bb843508a2171c1a8854d0535114621a8007102a1f8429d84510af6361414d81c31166095a37dc6671b8d04e648a8ad30ac61eb43b788150fbe0d1c4ed8007064620b44e983510e7a1ddc3ed868b13c227bc29089171606248443589df129a278c29f813906ba26ac0e98c4900be18041de845482bb01a40ae43178eee2e2c32b869d05122e2405284828483057412083168df3198c6ee830a8def03546f046f5852a2c0218fc37b0d01088606a8491098d00361a48221001a048c18f46f38bb60dec34446f193ce2c82343c6d50b0e1a1a273c4e70ddb06042d6403780da00da375c6d50ced1ba6374876a8cf7125433d46e998de0c6a35fc05501a604321bcc379023606122bfc6470d0104be097857e86af04bc1ab40df825e037a039c12f00e5049e0978126825304bc094412b825e04aa0abc15711dd05760ae88ee82b7056c477435386a623ba2b9c57311dd15c62b888ee8ac315844774193832623ba0cac19511dd01a603488ee80db01b44774149829223ba069c0d311dd036606c88ee82a7054c47741a3834623ba0cec19d11dd067e0cf88ee8af315e44774345868a23ba1a8c35111dd033606688ee80df01bc47745778aee23ba2bdc57b11dd048e09188ee8297052c4774147828e23ba08ec11d11dd046e08d88ee82430484477411f823e23ba35ec7e7103916c63f385b087131f9c1c445ad8fce16b22d4c7e70b511aae3f387028d3f1f9c37f45af8fce16ba344c80517751a1e3fd8bba8d0b1ffc5dd46818ffa2eea33bc801177516862d08bba8ce720445dd46538de62eea328c6f717750df61be8bba86ff0dfc5dd437586ea2eea1b9c37317750e061c08bba87070e0c5dd45a38b462eea2d3c5a71775193637c8bba86d70dac5dd437186e22eea323c6f1177518ee3768bba8c631fe45dd437b86f62eea310c80f177518764058bba8c331e1c5dd46178f662eea307c7b1177517c63c48bba8bcb1e2c5dd45db8f6a2eea119c6910465170e547897a853713fc14d41f38f0207ca2dec2b314d516d627c87c087cf1dfc1f342a389f20a8a2cec7230e41108e064842283231ddc0c8459b8ee2269a2ccc77f111d00060ed80008b2f1dec31d42f3800a0bca167c393059d15b640c8a488acf1e0c37a43af875e17922b2c6470e1109263bd82488a7b206450a45318cba281227ac77b09e914ae3bd8d5c83a313f40e842d5910e0b5206ec83101b901463c7805087931e0c32643a987520f22283c65111e1140632989fa892f179c35e41998a320662225c4970895138e3bd8d18872b1a741ca44df8cca138a26ec7990fd9133e3b68d8289831db449442258f6e08921c3c771070d12de3b787ae844710c4111421d83ca087213ac42904e9003615b800c89031464453447b8a322bfa231c66310e9) (q (ReplayFast.packedGroup 6 0x278c13389ef13e61b642cb8d891a0a24f442f846d10fa134c102820915ae1c3c6958db513e9099e3bc84f71ac6328a108c91515a6247c46d8a8f0da107c627b88c280c327bc0e98779129a277c65189151242245c48f882d15a6178441c8b0311b61cf46878af50d5201840c68659042207c41ae86e10502099a030c54100c200741d4431386e217943404311897a0f6c6348962861717a40f28ac3143210ba170c795122a247c48e882d15a6236c436873d1612119424181b70d461a4415642df8c3218ec094802f805e09d2161c3550d090a6e14f862107450a1e13a86810746193415042758c761884340426d885215f2028c1a700a109961b886730745096603680d302c1024666280cd056a040c0b0809112e108c624a8519035211ec2ea80b70b0e14ec63f8c02844f127c4b3421f843e0c62106c20d0441083e3b780d506a6323c4f3420d9ace05820dec4c31a4506b60d5881900b237d40778bc7170e233463681ad049e09dc4a4848b010a0dc4167873108521aac33141af80b2174c39885270b5e18c20d6c1ab103201644668949164e02141678aeb0cd618945c3859c83030b3c1d1417d92a62c9a0b8c5e507021a020acc47513d1054e2f2831e8297186434041398ef2278c4f486490ab504a61ba837300fd03463cc82de818730343ca409585fe27d202cc44f000e30745628d91103206ac02c89c91b2a26ac6fa8067137a1574248851511ae021433e86b30cfe165459383570e520ac4190817d0ba5016660e8d9105fa36540d58819089e001c6fa805909da02142ca8b2711661ca407585d3020e149c0be8153146e0d5c33e867f05620c82042c8191bea06ac003837112ba0dbc24585d30a4e16bc5e3809502a6211c25f808480b320646fa8323089e14ec00380590ed21d4c3ad87610a5229a433c80c306e225741c7848b0e6618e403989f481871d6c3b48c21164d016640c8df5064606ac29d800700b215742488515010a16545938729119a174c0e585a113ea026c03940858a2a06ac40c837112ba0dbc1b2848b177e04a42e985af090233445d28b8712ae0fc40fd83b280b320646fa81ab089e001c02c85270b76211c0a98107030203bc59385af06e1016640c8df5064606ac227853b000e27d40428595164e1ca40758058810b0dc44ae807308f619844f140738eee1e6468140638cae266c48b8b1c80b3174c0c28515029614b442340458bca0dc4342402f8c321d7c30b860f0bde18b2015c0090c3220545c9863b0d02004e1b88d9480132054015866700c60d1c2e3802f1416004c6ca86670f1e30dc02280090bde00444cb40458bda08c42004013805e018c2e3834700562054218801312921bec03f8d9503fa30dc1b680c28027004c6ca80eb1839004e03b8013094201144ae8d94802701f43d6801300562abc0228059183a145c63e873f080a042a02cc7ad00262abc017802b0cce0162022c02f0056199c02280599b2a1e3c316876705b5011603b807d00560fb46ca878f0f722cf460e8c7d004a13b40228d95002627840d68c2a808b36543c7801313c227a44f7813913d500be009802b102a1b9c377802f091211fc38e807f037201142f786290c561eb43ed8753155e01641708d94808b004c40a802f0e3a1bbc015848900fe1c9423f86e7008a00243d687db0ea62abc03980130dde00ac017848900fe11fc373804500121eb438e88150fb61d4c55787250a7205c41d140598302325a022c815000e00ac333806306a2004c373802f091211fc38e86ef13c20344042826d0f5a011402c8418810b06e404240d18ede1f6c3d6822b002210cc28b87e4805f00bc60e407382ee0e8a017c02f02b21c7c03187d50f9e1b0437786e700260d442e3802b102a270428b8c7d00e610cc4ad84a100fe2abc1d1402f80c6056438f87cf0d821bbc373801313c200ac3338007102a09b406881af183a01dc63e8043005e027a0d7c815000e00ac33380630026278437781590d821f3c38f86e704da034403b83ed183a31f40218ae3074613b41ac89e106a2171c1a38007102a00e40d7813b05fa0aa40de89bc835f276c04d824913d5034603f80d10c5636544a98c1c81a303440228c7d1bd23652022c07f0a3a1e3425285a5008a1b3a0acc0130056199c40a81dd03723074042c9711b29004e03183470056199c00388150fb202146fe85750ac6012c080801316d61cb446488cf16561b5446b87a519ea13dc32b819082030a5c0ac401388ce001c01580850ac6012c2ba866700c614ec2e383470026089c20088cf165600242f780110f4a1ddc67a89e509ee24141db8b6315c9004e01580850ac615d400986e7186e3652042c02b0cce205403187d903ba02145a983d5035e27a417f8989020207566348970835f001c015806306460d1c1a880850842070c5a983b90be6199c40a87d903ba0fd43dd8705035e032417f8af9117e2aec1628b37054a27e44b8897c810b00ac0ea80070cce018c1a8878d07da083c288808500c600e41a885c7068e096409d82a90419096601581d5000e199c03183510f1a0fb4107851114f1083e4b48c2d025d083600384fd102a0bf417f81bd1825075603183510b8e0d1c003881503aa29544f58a1309fa0aa417e813118490756031802b0cce20543ec81dd1b2a30740d6c0390f1e001c27b897104a6) (ReplayFast.packedGroup 6 0x42e1bd810a824721b4280410b82460c6a078c3a701aa145c07887550ed20ae463588aa81e3042c62f80f0822b27ac52389e28217067407840bb81de0094686824f024a0e04611409d80fe010c04f409780d2256a03acc1d1b2219cc1138b931b2a01142d0831303560994137807f013a099c6ca8d91035609943398227172601142d0831304de01fc04b809d000e05042c381ef0832057401c819b068e0d4466785c706460b0c4d589df129a27cc69589eb13d2074c24a807502fe278c70380bb153215143d381150a4901d65c9815d13d613cc00389f3129a37442b785bb146e042c20280e100ea08c44f142c39b2219cc1138b93083205740cd83510b8e001c01c82fd138e26f44df869d09e61f22133c5150ad617520a5c64d0295066e1138d9108322e4c339839f033619dc34085c11665050601c864f028105762f882c2815701a40ae80ab02c1066e1cf839d033622e2113cd37144e304c01c83ed0d4e27946c88673071606ac13389ad06e20e7c1d1832304fe049c4d583db06a6011c4de89af00ce1e7c21089c7164e089c2d087250ba110863278b7b178613b43a142679b220fb44f2826705fa049c4ec4267883200e41f681d31b2206ac35389e50ce6108417e89d9074627cc0be8b270536089c14b81ed0332099c31d89e3154227aa210c41900720fb40e98d910356279433982fd13b20f6c1a9839f13d20c8c4ed879f18b6239c4f18739090236b45bd4419802636421f6c9e51b220fb420c8a26840303ac4a9820105660b6a1f6c673135a25dc2f2837103560fb220cc41918250e860d2834d074110666c880390026106417e841b93e622cc2ca44198356195c339869905fa36540af817b04ca0c8c4ed827f12da1e7c2d086eb16b1103e4b885a10ec60112202c6190c1e194c34043f38ad20fca0bfc4871595049e33981ab06e20e8c1cf85e506f20d5c12585db05622c8c0bf81ef01ce049a200c61902520a1a1fcc5a103090fb6132896d0b4203ac1fc804487b712440d2851501aa08842ea8bab0886103c4a143c392da16842e743838daa1a221a4c64f0d32030a078c34901e2056403f41258706049203ac4ff0c9e01d200dc3bf0caa2a545818853186a155400d43218d72235a0bfc5e50bb6054c1bd817f06410ece1bd85be833301f40cc417180fe19440b8433f8a322a7a0f0caa3067e1f1a00dc4ff077e19546ac86010bf2310c00d85dd10520c1c43081e082a7176c0a943a78bb6003219fcaa3160632c43df8dcb078a1e743cf833e86fb176c1be857e871f188433386fb0713357c16f42e386f60b8a1bfc64d0d110de66fa8b2706ae03ac591437381d625b20ccc5a10331060e2f282b106f6060c16c80e103da159a1a9c1a50ce60dac1a2839e86970e7c1ba896c815f124428a80d504420834086810702b6103c05783e10b99090608d8240841b124428a80d5041903662bc876f093e2f8402580d90f5a37dc21642b787160d644ae8081084a116a006c2b700190d0e1b58680863f157c0d58172863b04a434243018f5a32520f7c13d0089057e29b815f03dd0a060cf81610206055c15d8b8c84f725245f141af835e1752133c50f0b3e03b40cc8c6c844f188433b85a1164d01be2bb806f02c1087e32186d915062fc44d242178a6e06540d1896d10d107be1ce839f052625fa0c1c5e506f60b6a0bfc68305b103c62ed837f01e105662ed837d043d03c61a4811b0635038e25686d5000e27d43cc8777103227ac07185870fd603c437786e712fe056456a89e309f2085c0c840f193d630bc4f181cb13de29e414089aa81c7038c07881ab14f103c640c85cf0ba6124439281ee81c727ac25686d5103213b4289851512f2038c37786e712fe05642e887250e461c74078817e81c7278c00389f50eee19241f28795122a23b45698c730c46137407080e303da0d6416b89d882ff001c24289f5091620644f7853f04ce1e641d1877713c61b541ac895d06d209ec3f68389127605fc0c18acf0f2a156c48784ed13d2089c4f54267903204a41d141ef890a278c0f782178cc226aa0f7c00713ea1b54245881903de0d64094895d06d209ec3bb879913b60e243f6832f030624e449d8aa3159e10ac3ca853b144107be40c83a2827f128451b40879356053c043864b0ef204fc4fa8d8d13e61e5448a8ad305e22d0426e87ef13b21b7c37081ef1b110826075837883df161c3bc864b0f2a247c44d8917154625344ef81ab103237d4191842b155214ec21f89950ba2285c4f1846711c104fe043864b0ef204fc47e8af2827f001c30f4087810e13b453c84f709f213cc4f18d8913d2072c4f986d90c961de405382891c122d5c4fa868b102e008a053c9e907a21c4c3b8888d0686079457d8ac3027e2372043c087041229e2043c9ef0bb2099c3258779129a277c6c689f3000e27d46518915122e247c5c088ed15a62c0c551889b09ba1fbc36f86e10b22085c18089e307ca2f0404381ef07861ab424d80a705390c063bc800713ea328c48a8ad309ba1b544f7891716061904242830113ba2064459873100b2265453c42178b26164450b82170d4a10e46d0420984ce27bc3bc84ed09f213cc4f189e90412121414087ef0b0e362418ac1ab1032174a140c00713ea24e45818aa30c8236246ca899506ce14ec24889cd13b5082627989e909f2))) (q (q (ReplayFast.packedGroup 6 0x2bd41dc8d95139220546fa8347199e0aa459b8d01026202dc24989bd0ede31dc5b383f100ca114a0c4c2fd002600e431e80098012272208dc18913e6074408d8a79002600e43538ac513ba089c4968acf0eee026c10b8794844f2aa42228323138a276a10bc09b00262b144ee88190f3200e46ca8df507b626ac19189e918ba13cc27f85d913d60b544f1411b831229e40c481d1028a004c3cc80390d4e1eec4f98777033e26ac04d8d951ab627a406a81ff1622018c19189d70a76056c4ed811b06ca29620ffc4ed09ee369408341d1831227cc56289f514f227740cd8602833b1524354819c8313062417e89c703a2309401c801305fa0ce458a892d159e1ddc6c8881903fe0f6c4de41ff8716019c4ca8e1916cd07460c482ff138e25dc67780130eee00e419c8b15125a2b3c58581db124e2b4c70987990d4e067c4448b670f2a199c0e889bd01aa145c6ca8213020e1e3c07381e18b7a22aa0e8c88900261e643bb80390a96102c5e485f5057a12ba0c4c2fd0311066e1a888151be9062661289c71b1e05540cf89c906a2205467d417990321e3c6fa837906ca0d5a085c2950a66056a078c5f10c2e168c34240b98c4209ea03acb031b260782009c013060626ac17f8013833602e46c88075007203c432b82fd12f2004c08589f31b2a17941b8817913b6176c3ae821682f3154c197879f17d624b4567893513d6093c0d887550ed20acc57089e909fa07fc2748b5513c5042e00986570c4222cc0bd8ccf17d624b456782f1126a27644f58371049e0e8c3b18c7d0c8e0c4a009c657069a042c0cf89f30d32016c6ca80130bca25ac1cd89db04fe0a644b682930f3e03ac00587bf05b624b449782b3159e21b446e89350a0e00944f5851113c5016e0cf834d0a76152c0c489e900d201b406a812902b60e6c4b68179020e040c28b805a82170d34310810a8327033c06b88dc831314ec2a5816101aa27a203ec38107da01f418984210ced03c60788977033602e46c88075007226ac2a9833b032606244e34193808e22241a441898676011c2a9862102f6333c3cf85c9031218f44448d028313064c5b340f1833602e46c8807500720624113862112ee271c34c89ab008e03c43cf832911122dea078c19f138e0d344de89af06d603c41cd89b704fe268a0c4c039033602e46c880750312089c31089c703a226aa0c4c19b0172364401c86390c7a19540a0818903261c9c4f14227869a25dc1ce819f0695085e532884e83470dfc03f419b944e066c05c8d910b8e160c6e7419b8172364430e81958d8a36520c9c63b11660e3a0a5c34d042d042e459839c818b0e6c344824b1b5e2e3c0ad40b98586364403a8039017203140ca8657060636544bc8371021627d40a9833d0aa627cc26b890d122e11bc49a89e313d62d543b4824e82170dc432b81d30c3a2e4c0158313029627cc36a8c7d0d3a14c4480890316062b3c3c286d313aa13b427b837b13c5031605c82c30c32364403a8039018a06540c989db0bb60d141818d9512f236e41588b2302160b8c4a280eb0749064e32b81d313ea1a9c4eb879f18ba1b941788739122e27640c9893513aa13b453c89eb13c6067c05d4195817226aa062c0b91b2226ac181842312f102e617e80c50172011c1618d9100ea00e417f8889032a05041338a26832b1864310863b032a0d5c13d8976818b0bf406241958bb60d0a062c0c51849062631d8621032a068c4a48388818b02e401c81db008e0b0c6c88075111203140a089c70d3a2a24513833916f50316444819f03b6011c310863b018a06241c783a316ce0dc432a8a090d4e064a0c4c621053e365420081358ec625c2062c339139102e621282c31b2200ac5c9861d05fa0cdc0a0803903b6011c161861900ea271c34e88890f2a251c4908917123e24740e7886b1606236c43680c9018a02e451a83950bf60f4c2ee86050336062409a81b7050608f20cdc19b044d10966128d910847067c6ca832186e20c820a9c6210c7609ec0a9835688431d8c30b824f0b550e962d586830de50e761ce83a5034604a2161c2c317f20b0c60d439f868a2e5a18dc5db06d60d141a18685073e0e740bb88b884f709ec1ce8e05073d0b0e18d807500720b0c21081d30846278c4fa85030d4e08c2211c2fd08431de431e89b71356272428181db0d4e0ce40c942c380720c6c03a84210586278c28188bd135510866c8841988320bf44f98d95074f2e4c30e83a6883326ac6c889c71726187417483a713590f1614b83a2874f0fb418943758d4e0cf42a98d1d0c8109ee1ba827b02510c6e6c8807500720c6c16189ab117a13b427e84f71b2a27a44f5837108ba106218dcd9106360f146ca82fd13e618841d3437d8bca18841c08df506fa0d5a20cc24f01de127c6488d0c87db191c1c043c59b220c6c4e386211b2a0e9e2f28df50702191c1be831317260d5a1c0c3710bca31f414d820100fd0c6e6c880750072067c18d82c3135622f427684f71b2a0dee05d89ea86370c6c1e643218c3a0d441cf431b9b22067c3108d950bca0dc41d18949052e0802186c339160904ce099830c85871a740ed82b9911208c2133c6a7067a154c06142318c7a1de45d641938f2a2a245bc411d832604740ad42279502222a0b1c1630b1a1fca0cec3c510a5066e2378ca10d0e1c42092c6cd0641) (ReplayFast.packedGroup 6 0x19bc5b2891712720554179890f08a626fc1f887910426078201ec5c7102e15ac01e81250fc104160b084c702b601b408f83b081f327d42e388170ad600f45ff87e0810b1d5463c8b3f1935018e5628c1b0a2a271c00489b115ce22cc40c83f3135605542ca806192ba02145ec405f80120d340d0820c8047008c60d404b8362336c1ac8c46804726ac4e380091b1e22cc00b854b09fa004c5628039003e050c63e882500e6055431e80ef03fa215200cc96909ce138200bc9ab138e2b1400489c9136220540ca8c248013004c01c80090eee008c03081d305fa006458e8b11122e0cf45818d6f077203e400b810512f21454110401781f212b40098777007201840048019163a2474436804b0046018c0e987050282245c581874b1ade312434e8b9b1b262484432823905120bc402f824507520ab400b886303e90416181806081f3018401180090e0a050400987770072006458e891d10da376403181d3122e2c0c3a5869d1b262c441968ac504720bf43cc89dd13b627a4203811b0606150c17889790812276445782b11bae25c200cc4ed0012008c0308ac50072004c11c82fd13ba25344ef8a790032276c07c89e905e227643c789451c3a2c8c15889eb03f607f4073897109ee23744bf8bbe81f3018417e8a79158a277427e84ff09e60bc44f189eb09022762030c0611b1e004c011879900121c140a0877700721a744d581db17a20ce40c482ed1b2a30943a3852b16f626f468f89bf0a0602dc0778cc680c3306c6c7838b0026008c3cc80090e0a05043bb80390d3a03e403085171356076c7098bd106720bb46ca874716f6347c44480b715ce331c0d4821301ce25c406cc2b31155018601c80090e0a050400980231b1e03e43cc87770d3a01844d589bd067236545968b7a80c3356c4de405f961611bc091891c809700240098705028200e436e8d328047004c56280090eee00e401183f5009627d44ee805f102e26ac0e9830310b225e44f482f1035614542b5876f00c2276202fc00900261ddc01c8b0b08de247443685011355012e17e8c25009600e400480130eee076c42c83f51b1e26f40d585151822272446688170ad61dbc48985cf0baa16bc64d844318e1012e01c800900261ddc0ed8ac50e0a050434e8503161611bc5448915122e247c48e8ad31606236c4368d93072a1a341e9825f077a0bfc2378947107a32840b387c517ea1152011c013158a002401c804b004627d44f189dd102e036411c82f113b2017c4f483030a2615ac3b7897913822acc0bf88dd056625c202fc94d05e2276400482890072074c40b89e300261c140a087770d3a0c0c4bc84811a1627ac1918351068e13cc4ed8b1d122a248448b891d105a2b4c4358b0310da2e2421e805f106e140423b8747115a05a409b40d99356008e17e804b05d203644db89ad1b1e30940048705002626f428a81ab0902272440b856b004605fc2e78adf12ba16bc079c24b0745036602582e9136e00e4004869d05fe304c56289ad136212044e489bf102e13cc68587c906a1012e0048013007204c411c82fd129a277c4fa89e305e2276408289e90ede05ac4f580d9148e127c53e804b0a1203cc2b18c8f124a1f920b5c0390012004c11c81d30e0a05043bb869d0b1613dc5f98a89122a245c48e819117022b4c581886d0dba2bcc0b58836820b0024144803903a6004c38281410eee1a7427e80a5163a24544908917123e2474569886b1606067446d886d062e2e6c624860107b214c41e98501078e219c36e8457107a086c6ea8104826327f46c889ab039e07440988c2483a300e4004869d0026076c15c870502821ddc2c584f717e62a2448a8917123a06445c08ad3160621b436e8af30bf605ae1e9874509aa05ac22c41cf984a00e400487050282076c34e80130eee13f43ca8917160617ec2ee8395078e1a346c9819d122a2e0415c8947014a10243e68893017a0fa40e78ac7064a045c4d6418983b60ce462d40d98a1230e406c411b877e21442ad409b97b231b2004c11b0012026c4f98a790072004c00389f5067a2c544968aed158a27744d58d950c8205e204dcc25023600e4004801301361eec70982fd138e0ba46c881791359026e00482fd138e001c4e44061922623342e785af15b603bc59781de8013046c004806114f200e4009833d162a24b456787770f32154c2e489e30d4e26ac04d8d9506ea356c49a89f1031101860048a79007200240098ac513ba27cc4fa802b0c7a20543bb89ab1b2a074c03083f50a062c2c03283f10462245c4f5868b15b608944f440618072046c00489f500262b144ee89f3102a36546fa8347199e0c8c4d581d3005618f42ec89df129a1ddc4f181d1163a08c448a89170d161aa434a85e1152a2c0c57a83b903ae27a4030876f0a2e14ec26287610fb5075e00980390a9a31340eb85fd0f99074627e84f713d227ac3b7849f15b631ac59e8b87049e09dc1b78391184506264f480a395b627aa004c01302361ddc01c81db066e002435387991c26154c17f82fd0b920ba45628889128e2a6c0518c251b2204c63d189ac81471e64620893111b6154c4938ad3151e2e0424e858b1706022c22c80bf06c6136c42680a30fed002608d82fd138e309417e80131b2200240098777007222246c881890f2a245c58189211576245417e81db0bb2)) (q (ReplayFast.packedGroup 6 0x83c26440178046018c02e8d89002d018e011805d002e002403682fd13e6018c2e388151bea053a036c02300ba005c17e805d004629d400b406380460174538801680bb34dc02e806d13550176036897900da2b144ee809500da018c0048093152e333c4a680130eee00e400084fd0c9e1e5448a8ad317162e2448b805d123e236c2a68465152a2ff42fe8b03014a06dc0e384088153069c0ba409580da180a049c06d004627d2036c0130eee00e400084fd0c9e1e5448f88db00c615342328917152a2ff42fe8b03122a2b4c5628a8d0192294c5378bcb151e0bf4036894710422e244d8811712ed01b601c864f00c60bf400080130eee13f43ca891515a6153448f88db122e2a540648bcb151e29bc546846517fa17f4581894708ae20843f683611359018e0318ac513ba018c4bc8063129a277c00987770072000427e864f0f2a2454569800900c63654382814b0b62067c4b589db17162e243d2834d123a21b448f88db11da20b40118ac5014a0adc1cd827f053225b41498b710906254c10c868b0d3607b44a7826b10fa220c3c781fb12e20d0400582a50eaa1d8c46e87e300da034c29d81570b66043c3f4830880c72b1417e89b105fa25dc004834d1b2a004c17e89470eee00e400084fd0c9e1e5448e886d123e236c48b8a95122a2b4c47687050296067c2d8896b136626bc03180a517122e2c15b839b04fe0a644b682930906254c34581ed10fa1e3c4b881fb00161d543b188ab0fc601b4069853b05022e7402a89b680c7000427e80390c9e004c05287a50eee1e5448b8b03152a245405e80cb05821a34401823f088d008e031802306062fdc011406380462b140318d2e8047004c3cc84ad000200e40118777080d018e000854b00261e6401c877709fa101c32b8b1d1a06245c1918aa300c6024c620838513e5024e004814b1b2d018e00987770072000427e8b1d123e236c48a8ad30f32152c32b8d030646034435286930d16245c3dd80090b6222cc0a18d970406018c197807593d6251466640638002004c27e87770f32152c5478039152a2ff4551840701f62b14004819f07360d644ae8845010201a46d0830704ae216c45681c3031e35cc5ee401b869a09044b640018002006c4d08001137a006e00d8d8900360c0c17e897900360bf40048063069a0bc44ec815f103227cc01c80950d32195c0098777158a02a448b80750a76024c48a40a992e6031c58e40a189e602ba049cad311da006c17e894d13be0024031834d05e227640af881913e600e404a869900261e640d286570eee245c54a8b0315460bec07c8d9d0f1e024a04ac34d02be205c4fa409380c219bc4f180930b7a1f4405b80a102c201b446e4061922e2a5448a8b81034a146424086bf13d613cc0fc8d3512e1006e56289b100c6004c3bb800900720d3403087991b2a057c40c89c71366251c4d5801b184a2d9c1b38481135e26fc19484f316f5006e01c869900261ddc00484ff12e6006c48b406180c600241a68d9500c2057c60988170129018e0008063134202a207cc01300721b6438782051a2102a603180011379018e60e8d9100261ddc004803900c6195c05487990ab2365417e8367199e0cbc6818a5f018f13cc4f180af890227aa054c0631b2200246ca82fd13ea205c362409f87be27d2031cd9103562b1404f8063015226ac004801300720cec00f872700e609fc14c89c71b2a13b42798d1302da26fa054c1ab0012050439389aa80c726ac00480631b21027e6c880090ab202764d58063982201860d589c9102e244202ec0c711ed00f63bb835d0dc21372000c0011b12002402e834d007a06ac248851501aa0034057405f86d209c202ecd9500ba002401e85150356000417e89f3083620641f9806080bb000401c803d00be018c34c82fd013a36544ed8105065e23cc493892d11da2b4c57680a90aba15a451b805d1b7606a402a88dd056603e4485897080bb002401e80390002018c17e805f0026195c34c809d1b2a276c19788f3124e23b4569892d15da02a42ae8569146e14ec5848933107220b43bb894d035603ec1c580b703260acc07c890b17a625c40b480810532015c243807b00ba027a07cc2b30012004c01c81c3040a160443e81fa815300f408280390d32004c3bb8515035600044e088dd056603e448589710f1e07ec24380a881f30acc00987990eee00e434c865703560814105887d17861e3c0fd846701530d6c62385cc80c7002400082fd01f1017e00980010072195c3bb800900be03e43cc8699015214ec3df80d1124e018c5698013001200f407c87990e0a19bc3bb85150072278c27c89eb0f2203bc4c881128153027401c8009007a017c07c869900261e64382866f0eee278c4ed8d95065e23cc5bd892709f22b4c4f5879101de02a4089c5bd0326331a04ec009007a0d9c031cd970001017e17e8000807b30940a780019b1e26ac03180391836193c009877703561454004803d13921a641c589471366017c0aa848112d626bc19482a91c16249c499892f105a2b4c55d886d02d22c2455e86d50db21b5c109878f020a0edc45582b303f625c44a982d90c6e35fc03c829903520d6404e80b7071a21dc0348b3702260002082c0cf01ce331a006c99f001a041202fc0630072306c009877703561454004803d13921e6438289b700be) (ReplayFast.packedGroup 6 0x88c000421d843a00020f3c1e700010bce389800085db10bc00042eb869e000216ac6c9000105360a68000859726e400042c395860002160c497000107960f28000857b166c00042b9884e0002153c331000109ee68b800084ef318c000426b96ba0002134cad90001099e63d800084bf38c4000424b84d20002124c8310001091644680008483137c000423f8012283211ec463000108e6230800084632d84000422f9bba0002115cb4700010896713800084372a4400042198bce000210bccd30001083e6138000841b1994000420b916e0002102c7730001080e331800083eb335400041ef975200020f5ccdf00010106004804083c700246a841e19b6e00020efc83b0001000e001800083b7319c00041d7969e00020e9cd09000107465af8000839f0f5c00041c78972000207fc0ff000106de2f580008343175c00040e581ca00020cecb53000106565a68000831f2a7400041898f7a00020b6c585000105ae004841082cf2d14000415f801230120a7c95100010516495800082832564000413780122ba2098c6af000104b635b8000824b1ad400041238c26000208fc6070001046e3348000822b0f54000411380120f2a087c6cb000103e6363800081c7183400040cf8c2a0002065c6110001031e2f48000817b177c00040af8d76000202dc76d000100e61e8800080471dc4000400f828a00044fa86030f1e29e4007802306e200e44f9805b0a2a19cc02e8127080a0f5c110405b80021a843b889ab0512197403689eb1ba21e3c49a89a3122e278c55188b70a2e320420181bb033e084c46e40398002179c33183cf007209d2011c0010ee201b46e889ab0f1e179c3cc80230a2a06ac082821311ba0acc0fd8e1d05b2276c1ac805b13e619741448def0d42249c5ab8ad30daa38042de405b8002179c33183cf01c6078a011c0010ee201b44f58dd101f626ac3c782c709ee008c1e88e310cca145c2f1868b0596034432e89f2804700044f5858b09ee1e646e885e713c60fbc33089d50322247436a886d0c5a197c33189f2801f00043b8806d13d637444d589f50f1e213c4ed806313e6197400783710046278c27c8795122e247c48e8aa311b621b402d85150356099404cc8cd12d9016e4d5846f17d603540cf834d00b601bc1cd85b3007209fc2c383831905003e0008771135601b403189f30cba213c4ed89eb1ba227d43c785e700ea14540d5800f020a084c1f788dd03ca0acc0fd821d012b160434f863680eb1e7c27b85b102960cbc598406380021e3c2f387710cc60f3c45285df0c1a0fbc5618cdf18d22da406780e715e214d4008405d8ce6185c0f7401380021dc4158875d0bb6013c1d980130ed5013e000877109420a9a01cc6170c1e28da011c0010c3238c445b85170d6e2bec0f286170326166a006c001035614543b880d5069a12440ad8ab3001a0f8404c85cc802f1a8419e8aa880272bec2518ac311b9003e000888d15f638c2004c5f300032b140318017000226f417e8022800334bc6ca8c1d0002004c004804f00ba01d40078a970d8a0bf409d881b137e1e944e384f70b162972007c04f00ea012401c863d0002004c3bb800f012613dc3ca8917154631044aa409385fa114a03ac01709a22b6c1f882fd07ea1e8a02ecc1d1b2a013c16380fb0002004c3bb8039001e002442782fd0276251c02e89c90ede00ac0368141138e26fc27b858b04922fcc1ae835f122a247c48e8b8115a6236c43685b70129017601c800f0012213c09d82a9064e004c3d2800105fa0b1c07d8777002e154c62085c9124e24c44db882d17022b4c46d805d04c22e2c3d184f70116024a027c0090002004c03a89f50b8e2a5c0278ccf13e61e9405780bd13d602fe27b8598817b004c01c849f0f22142c0778adb09ca0f8c2c38ca715a22dda057c00900ea27d42e3804f13e6003c54b8ccf0ede253401c89ab0cae0004009877700da27ac27b8bf3122a247c48e8b8115a6236c43680af0b6e278a03ac94d007226ac32b800100261ddc00787990aa602f403a89eb09ee162c49a806501a213bc34986a5042101d605e89ab0002004c3bb800f09a2127c3c8850b01de2b6c03a84e507e22fac2c3845d18d6249c6868ad312de093a05ec00f0002154c0098799007200244d586570eee213c667832f1662172427b8114815f0004009877717160b1c07d800f07ea25344f989eb161213dc2c5809585d6024e00980010b16116405f84db19521352036c50b148e03bc1798a6d15c1013e40a804e801f01b417c800f1a5d01b60a2800f801e018e4ef82fd1365003e0078303182e003a02ec0010026161c2c5886f137d008e00b89e8801f003c60980170045003e6098d9500120d3400080130296067c4b5805d01aa16c4459839b06da25741b7806902c2055c14a812d000a003c0f5405d801236540cf896b0296004c02e877f069a0e2c00b80010072258452d8a110b6222cc1cd835912ba0204034895b147e140c5858915123e2b4c46d803d171613745fd87c50dbe11a441e405d802e017460980238046094a02ecd9500ba304c004834d0002004c0a5819f01aa213c2d888b307360db44ae836f00d205840ab8295171a04b45368b07045d017600b825280471dbc2bc8009069a067c06a816104b2008c6b3848f099a1d84378402381aa1dbc2bc85170456)))) (q (q (q (ReplayFast.packedGroup 6 0x48a0dbc2410f321ddc106878f138e26fc27980d906721a845548927125a2e0456988350b7a07e445582b512e103661c5878f003e0a4c14c8971001603620d7c19f0716000440c833f090a08f4026412d81161e643bb8c1d1b2a0004089854b025a16c40a5833905fa10ac412892701de1444569821a825b00040a1827d05fa2092089c0011c91022e3bb8c1d1b2a00044f489ab01160904096806113d627cc279865d0f29022e60e8d95135600044f487990eee0074382865d0b62356c350814a803b00044f4854b09fa1e6410683f50f1e08644f9827d13d6162c67188b511aa249c33d8d7903e2022c483843b003a11e46e4811283471e3c10c864d03810676106821913d627c418783350daa23745ca87ea831f0ac41b2834505cd04f63398617027a11ec18e4177827a15842e7416192fe143c10340f9923a21b417540838492016c07c808282b7205c02d8347118236fc2af816682ab205c124805b0ae60d443ef413f902e0532007c001040622cc05e800e809b15842b882ab00ce0132055c1a50ce602ac2e7412f819a2372055c34d034a19cc2d080ab12da04a41d040ed8a1e03b4636412d841a20644ca84850a7a08f42b88a368037019c00f829906d2006a087c819090a22cc05e873480bf206402f810f04e10496294812e823f0f740f481d6823b092402d87e300b6000410c82170892077a085c65f0d42345207ec24900b60d446b6824900b60d4412587df057628da060c20d0c7618841c781e1053e0b7a04cc63b0406188405e88b30e5d01b622c862d082e0a0c38a40638d420c32017c243062d00a6124805b0fba1f8c0008219019e327422483dd037a09a4014839912da03b4081401595f2070c1dc80ca801f053c64e82568003003c60e8d9501fa000406e88171b2100066ca80011b22003c07e801504923074011806d0c3a01142d5817700ee1002000c02f1b2a003c12480fd0f1e018c000819d0a763074011806d079a02644f584f513c5026617e8b6709ea26fa031cd95183a018c15982b50132021646e807585fa22aa031cc1d001e36543c780fd004600540178249010a0fbc031807500560c443bb82670182124c08587db07260b6416d81fb01c22c8411684ed079a047417e8795137e24545c084e2823b1ddc4f589df129a278c27188c71702231443688d5127616da085c249066501d606a83510215018e12480630fb601d435e410b8046063c06081cf0c69021660e80230432142c0428c3a81fb1e3c1248c1d004612842b18df704ce0ad404c842c818309243f1818f01f229a204cc0d70611018e07c81251309014609680dc805f00540078c1d0072145c106820b044a08e439f8aaa802b003c6ca813f19de003c16a825f1b2a00bc3c78249183a008c10c834b00da0ae44ce853b0ac615d400080cf0616005459584f5144500be40d80c0801f047c0aa8063183a0dc4007851500ba19cc0d584050746073c1108127183a03f404c400f801e25540318155021604740078371005e186419c8047004630740368a6705fa1a844d789bf088a0aa427b89330cb62aec5b385170416100c0dd845f115609ec109876900a100be30c82190c76080c198802e823b0dc40118c1d00da186410c82b1009e176c1718b2301ce03ac1d28d3c8217003c4aa815500c6003c60e884f02160ca409d410b86e203f41608311183a213c023802300da186417e8889135e1e7c6818b310a7603540cf834d0216056c03788d71b5e194c307868881fb307428b825f041607940f38247049a2c841cd827b01fa3312085c34d183a067c06a86190c2e0a5408e810b02c201a409481a2825b04f42ae85ce80c7018c08fccef001d043e03b810e80c7018c513410f9032122c14f81ae80c70554007877700463074036878f0f32018c19c82fd137e043c3458aa9124e24b45698acf023e145408281ab042622ac2de8639041a1e5427c8b66823f2b4c0118c1d00da0bf44df87990f1e08644448c590b1624d436a8639170a18b45a883ef0926145c10581d103d1043e0118c1d00da0bf44df83390eee097c1f78b6700ea13e418889c70f2a02563508ce480eb07bc20181ea80c71e640aa800f0eee008c60e806d0f1e086403180750d16043c09682fd036e26fc46b8927125a12845698acf012a1454082855d03a222ac262811f0b79025617e89c70f3216c4444893518b2162c0a5870b15b901d60aa8c1d004601b4031884f001e1ddc10c825f05860fbc18882fd137e26bc03a810511560acc0f28094869f16c4620814a866703e40928a688583008c10c86210c7602f41608332836f1a2c087812d1c16235c02789ae827f0924011834f036e0acc0fd81e50b0204fc6fb434f84320b54161878f1642237415a8266812b1e3c10c80cf076208740fd8094869718740a64349824a10ca0a2c023028a132c491812d1ba5003628a80d5092208140064311943e0c444e3415582aa003a1a1c357060b0c141b142079032080c71285cf0916081a188ca1f11a5000618880008183030400040a7814e00021a0c9e100010c2e185800086671be40004331879e000206ec0dd0001072e0e58000864f147c0004027804e00020dfc1bf00010c5e1ff800086133584000427d84fa0002004c00906650c1e2588000860700241d742ff8e1a000217dcb3900010be61c380008447) (ReplayFast.packedGroup 6 0x2c405980ad05ba238c0ab8625005d018602d878f056a100c133820f095209da029c1e90762074a013c4fd1102210a00eca950ab2353c0c48822801f364460e8d95001e007451380270002014c093815300da392431c879306220bf40d189c718fa1a8405d828f137e125415f40538676011c00080991c9203240298311108619cc0d582650532103c4b640538716019c427820d034631f405d80370ce6099428c83c2806f0bf44df8b6d135d009e00089e913ea26ac2ac802713c6198401b812702a60cf458989f2806f26ac01389e30cc200044f484ff0ab20dc43c78219109e276c3cf832f04761f0c39d8dd1125a054407781b1049e20d405b8cc514da0b5c46e87550ec6040c0fe81c700a6189403f85a70d11009e00089e90ab226ac10680c1034627cc63e865d017637444f584f30f2a08ec48b89db15463734427401d801e30746ca801d006e009c4aa80270eee00043cc806102f2018c4a2804c80c30cec0d5838b000201841888e490ab2007c681896d09da2332030c1ab0406206405e88b3030237d2013c00113d227d44d589e30ab2198427f802700e500de3bb8001006e018419b895515821e642a98e49124e24b449884fd01920fdc4168ad3106a2b3c46d82fd0f2a2a3c5e78a3b1aae2f245b381170e920f041fd81c904c216e40c689d080c325543bb80010676154c620892d106a2b3c72484fd01922be43ca8bc90772070c1888203029d00de3bb800113d227d44d589e309fa1e643308b31004f0cf4197884f13b500760078d95183a000400e8241004e00dc513804d866e39240648559085624b441a8ab7185500de28c81ab041a25541c580011c92038c00f83730049009e1208777000227a44fa89ab13d61564279802702f20cf44f9865d00e5009e00089e9048227ac27989ab041a213c08789db13e6197411d401d801e30746ca801d12aa00043cc833b0aa6392427e80c902a20bf42498b55104900763bb800f1b2a307400089e913ea26ac00e84fd0a961c1432e80730b6208ec19e817b13b5003e6ca8c1d0002067c01b800f009a009c3398353029601845138063808e392417e89b7138e0bbc4d74061800227a44fa89e313e6018c4ed84ff1ba2196a013cc1d1b2a00dc0cf800f009a0c44000802700c2289c036c0470672392427e854b05fa305406140619b2a0dc40cf878f00020d341cd829912da25c44a988cd0ec6146c2d386890c560b42013cd95183a067c007804d006e00043c789e913ea26ac4f189f30a96009c096810b0e6e263a013cd9506e2067c3c78001069a0e6c149829912da25c4005895301d623343b182b311ba146c06985a702061a243128026809b0dc43c78275053604d2007c037183a3654007804d144e0004030833900da392417e8777136e271c04a897280db0ce43cc819f07161e3c0008219040620646fa8e4900ce01b41f7862d0102165453f82cf157224e2040c2030f1e0864319862d04f20a7c38f897100161d540f5406d81de143c0b0807918d901860008e4905fa0182026ca27001e1ddc60e80010f32013419c806d0c72392427e854b1a0501b619c87990eee36541c580fb0002044c27e854b07ee0bf42158117128e2094493892d12620aa4077882d15a620d446d816914da2f7c51d806d06b22574040811880db03bc0cf81b1049e02140698027020501360cf8d950002052c2d887271c91003e3bb8037183a067c6ca80010f1e27a44ef894d13ea26ac4f187990cc2351427f8915122e24745c08aa310da003c02689f31862018c4f5806d051226946f786a108e6094436e89db142e20cc591406d833e018c4f58799000227a43bb89e31356351448b8aa318622454569894d13be213c1a689db161201b41cd835905ca2572036c14b069a067c3c78293053225b44b8800b119a0acc46e85c504b1018e077850f14da00940978106809b1ddc4f1800113d226ac6a2891715462454569879913be1e3c10c8705040620646fa814b06460abc113842b1b021a5c3be868b0a76161c16781010ada16540b087251325003e3bb803713c600044f489f5183a36544d58d45122a13fc33087990a96356c039868b001e27cc2d8810b0295003e1918ad313ea1e6400089e9033e1e3c10c820319c616f44f580ef128a276c19688b3001e0e6c0f3895d06da237403482b5019a129c05a8121012209b453b4037983a36540458a27041a068c0608371033e0e2c000803700c619cc132814b080a0a84026817e80c700dc17e820d0182067c05d80370226152c27e8dd103460dc41fa878f0432271c4df849500c2018c3508927125a24bc4988b81106a21b446d8163179e19ec05b83b9018a26bc3cf80d900aa040c07080eb11ca01fc1f1808100d9036610c80d90eaa0acc0f4830681b31e3c16c82db03f6039c45540c586e21e3c15885db068a0b8c18c8683018901861c58067033e0d3412c80d8806f067c05d8dd1041a068c06083710f1e00044f489ab13e6197401b89eb09e61e5409680608177144405d412d8a9613f44f986a113560dc40cf8917123a2a8c6a7886d120e28ac58280b70a621e5c4ed83230daa25140624037833e1e3c1a6839b053225c400582b311ba045402a80d303ce00da045ca27183a067c6ca808b025a146435f81af02260bf40db40e38716086400f829912e207543aa80e3048e)) (q (ReplayFast.packedGroup 6 0xa644b689af01560ca43cf82e91af626b4345848112ba254c07589bf145e182408384f304aa29740a389ec80ff0e2c0e58941132901ee2f280230a2612440a085cf0baa1da43b085a108fa121c0b88a6880df0b2c17f8131146d01b608d810e808f3074023806f144e000427e84ad0ef2067c07d8d9500ee01b432582fd0f2a25344f58915123e2b4c46d81f30bca01e4096406d800226ac19c882500f2271c321806c80f300041b883810c420f1203bc79101de378c2888057178e0b4a037cd9500020d3460e819f029601bc2d885e506e201c61cd8293040225b2037c34d033e22cc1cd809712b9018600089ab135e1c9c194879f09d2271a029c38b1356006c5ea89ae808f011c5134033833e0d34019404780021de40cf804700c2192c6ca806f0646268401c851701aa014c2f183cd05fa1a840ff80c280df00046ca819f04a6008c01c851701aa248c65d82050dea1afc083810d14ca15dc5c6805700e2055a029c11b00a501ae05c819f128a0d940c785a9073608244a44061833e36544de80230072145c06a8c7719761afc083810d0ed22c840758057008607dc4ae82d880a7008c01c851701aa076c118892319760af2023c19f069a094c019c0230072145c06a82f304f6248c65d806f0dea1da42518a6905da0512016c75f0e9e05b2015c759004900a634586a1045e27ca012c75f0ece031c53440118cf2077a007c96d000b04ac07583f8800336446ca8c1d0002003c124802b000a00b400880290066205c0418025008e0c4c329805d1315011e1c580fb1c9204ec17e80358f4a0aa40648337008e0c444d98947136e271c27f8795122a248448b891d105a2b4c55d8839152a21b40b48b89166e2ec40e481d9046611cc03d82150aae01aa012c001005600b400880290066205c04181ab062209244ed80250626194c02e8a36804b0cac00089e913c613fc1ef89ab05122534041824900b61e3c10c87770f4a156c48a8921122e24744168b8115a621ac54a802110da00d42fe80530fb6157c51b8671004a27ac24a84f109660ee406781c3080612ac13382a5053a0c0c0d981330469014e144894d13be1a2c0b382eb0e32148436b846b01d2071411b4025800203bc2878a6d004a047a01acb89129a277c124805b0a76155c2a287db0d16059c175847302e61b5c22b89eb142e2dbc3f94033862209240198047005e187402285871c9213f42a682fd136e271c2378a57131d00be19b80471c9213f42a680c905fa1e544d98947138e26bc48a8921122e0aa4017882d15a62aec54a816904c20b1414585fd0392076441f4033862209244f489df129a26ac4f989e313b613f42a6828908de00bc30e8313008a1b542c38909190500a60158011062200b402d878f04320b541a5813f05721ddc29d8029022613f406487951242245c55d8a95096a12ec24983b904ce033c15a81c3166e0392014c2b90a760d2c3bb85c705aa047409f802b0f1e00044f489f313c613f44c7846f09ea247c4f588db01de00a42d98a6d03ce161c46e8cdb0c4e0a32008c02b000208340088061006a06ac28c881700a6015c24381a9083a00cc06f40538f1e08644ae83a3054207f4137862e806b0044030820d0492016c3c78001043200d419b807906e218740d1804518fa02ec14380770b5614bc15282b300a604540e981c31c922ad46154079808e083401680010432392427e854d01920bf44d787a500f221cc45a8b370976070c1dc81d280f308343c7821919c601fc4df80ef198900d60088225041a00b4015824900b61e3c000821913d2277c4a689ab13e6276c27e82890cba00bc30e83130346194c02286d518fa28dc05d85270a5e37440dc80f90f2900be2a684fd0eee0294170402d8492016c3c7800104320ac44a28365068e1ba2002c00f0056365460e80fb0002092402d815506a2067c01a8321005a1ddc188800504a613f43ca8915122e247c48e882d15a62a5446d886d005e0bf45b389b3128e271c4d7846f014a0aa43d2832517122e2c15b839b04fe1c5c38c86d70d161a8c3f182ad0a76170c51d87e90c1500be3bb831109fa1e5448e886d123e226c48a8ad30492277c4a689ab13e6278c4ed8289014a11bc5c48b8b0e2e1c6436b86a301ea115406d853b17b6225427a83ea800b365460e800f005a067c190815506a20ae400282bb0af600bc03c81e503ce01d203cc2d500b6000410c8029019e146c1ee8d2319c100be15c853b05aa00ac4f989e3146e13d4176802913d500b60aa819f06420d4401a824900b61e3c0008219041a00bc030825309fa020402382fd135e0aa43d2832500fe21cc45a802d016e034c1628053038637dc2de81a109262122016c20d06a200d410c8079056622ac08a805503a600b41404079833e0d443c7800104ce25c403c8077184612ac63781cc80ff08343c7821915a6338c2de89bf00fe22aa040c155000200ac12984fd041a0d4401a819f0f1e086407e89ab13e6276c30e865d0f4a1ddc3ca891515a6338c4f5819d00ff01546f140358492016c3c7800104320ac44a283650dd100be106835100b6086416a8a97042e083c0df81d503ca00d40348057019a0a02008c225041a016c3c7800104320b5409f82b9042e06fc0928c6904cd00161a882a70af60aec16a811d029a1e3c0008005056a00441ee826703ae) (ReplayFast.packedGroup 6 0x1c53383de8017000460e80090492016c6ca800b0e0a003c30e834b06e20c4c02286d50b0e005c00a8019011e16ac5c78a83086209ac3ed891f123a1bf41a8868b11b621b41d18531030e2a1c4de401981de350413c82d6802b002402d80390a2e38dc00a85aa802f065c07940158492016c24f8047064e2b82007c0010016190c3828c1d1b2a0054007801700320bf401789bd128a13f44df8c19150500660048a97003a023c00c401d8012053416a805b0a2201dc077879111c61d9c0df8d0c802f000400780150c861de4004819f00ee023c5418915123a2e0443683ad003a094c4b28027137e005c2c58b9905920d94206401d811e2a5c00cc2fd002f00044df8599135d003e00080150012277c4a689e91356003c27e80771506061c0cf8915123e15341f38b0c802b00241fa84ad0072145c00b800f002a0bf400087a3017e26ba00ac00104920d1c5bf8a651b7203dc65d8a2f12a61c6a007c00113d613dc4d5894d13be190c0078a83152e245448e886d004d002e0008c1d1b2a002400583a70799002e000800b0ef2002402d801d006200cc19b825309fa0bf44e38815015e046c46089af05521e9400a80190f2a00dc4df40198236002440a80af03ba25740168018806f00042c5849514a62d0c45a861b053900560648921122e2aec54a8015058900ce0a6881514cd00c6004819b14cd0076000800b0ef20024124805b07ea277c4a689f313d226ac11f815f026e20540ee819b0a9a192c1a3895d13b600744f5802d80ee03bc63e839705ae09e4397400b80160f32013c0010db2009a015c009102e020c124805b048a144c2b58349133900a630e8c2501f9009e1f382890e2d006600488150455005e01c824900b6127c07f82fb0f2214242b18575003200942f7876b03ae00c459e400b8072002408d800a801f00044f5859913b5002e124805b102a02bc25b81f5060200aa004ca27183a005c004400583560dc409385e500ba09944b58293053225b400580048013000400481ab00661de4007802700523654093802d04a500a600486730356146401983550be2173c088813d108d009e0008029006d003e0048033048a36540d58371020a049c132896b001d005e60e80010efe00240d58033004e005c6ca848104a600b419e804d0aca26aa016c0010ab2190c4b5802d05fa27ac4ed84f3047500b64df84f300c1005e00080270c861b643cc80090a3200cc01c802d0092005c6dd841501ae119c027833d0d42315a00bc0011b2a0b1c01386430db21e6400481ab00660e2c02a805712ba013c19e86a10aca005c6308947124e09fc145828315a60e6c5bb8ac906ae05bc182404f895a36540828519014e0be403a402d801212046ca4027800200240168027006f01241e680090a3200cc4ca8485023630b418a8527108d009e0048519090226044ca84851032009a016c1cb0799009e2a38059004d00a600486730a1a0d542f88e41025203c40ae87610c1e13842f7847d005a28f42e5402792920b2a00ec00109ee162c3d285990f2a064448b891f0dbe2a5446d82110cf610dc0f840098012289a009c00106e217942ed875d172d0026000801d14c2307401983f51b2a00dc325801300120c8c19d833d065e27ac4ed84f7126a0ac44b5891f030e31f446d8aad0b160562004c0010c96154c03682fd0002154c4ef89eb13d213dc49a80271662030c48b8c0f00121e6c3ce843b13e60df40b540138072145c179801306460cec19e832f13b625ac1588c7d043a23ec0c9892280270004325855300da179402784f71662030c3cf82fd0052004c4ed406d8002192c03984f7009f0bf44f54037800230746ca80330aa600744df89ab09ee0cec02789bd104a298c24a80c90bca245c0a8803715061e5c53289c706fa1d72027c001006630746ca89ab067600744df84f70092298401c851705e601b42f2837100de2cc43cb879f135e0ac45918d39009e039c0758a2f18e901be00082f3006618e43218195138e0df405e406d867613dc2a98c4100e624c431c88db0826119c0f8401d944e307403680010ef214440198d9500ee1e44077845d034e05d43b38d0d022a015408480b70062048c31c825309fa1e5400e891680db144424f81d11b2a01dc3c880ef1a1a02a2023c023036217fc1b783711c6e16b2019ca27008e307403d803305fa000403781a50a3219cc0bb807f00da01ec4f98d9709020d4c4f589db09e6207c6f7407f8ce614644ca84850236066444f406f80da01ec03782fd000227cc178828913b2028410f406f80021e6403d864b0a320e2c4ca84851032046c18a80590ac2019c037872d0b0e252436a81910a8e36b2036c2530a3203542488204806700040238c1d00f6192c28c803300da01fc240814b0ce61e6404082fd0002052c339834d034a27cc4f586d9010e13cc1ac8a8314ba0e6c48e858704fe25b4436871701d6119c083818502921732040c5191c92029a03fcc1d008e01ec6aa8047183a0bc403dc0010a3206941c5807f138e190c04086a11b2a12044d589bf06720214339805d06a6099403d89af04fe094c3cf80671786119c56540858002190c3bc81a50f321b645548c57124e24b42338ad3159e2ddc3ca858709e6173424889bc8103000403f89c70c8614640d2838b069a00cc4d589bd003e006c033827f0526))) (q (q (ReplayFast.packedGroup 6 0x5f2007cbf9001700043bc80030012002c60e800f0db2190c4d589b709f20f94541891511da1914009863e801f271c00389c90002271c4d58819001e06ac3bc8009067229144db84f907ca1e540398917123e14ec551889b15521a2c17489ad0546161c2e785d108ce122c13183fd12ba0a5c39583b902fa1824065400f801e26ac04e80010c861b643bc80090f3226dc27c83e51506363448a88ed0c8a004e31182cd0fe226b2007c13f135627240008009138e26dc1f284f9136629140d584d10ef21e6439389bd0a2a1e5402f8915122e26bc5c088ed15460ca45ea85230081002e00189ab001e30744df80fb0e0a00241c5850f002e002c0098019137a00d420f40198002143c005800907e22b6c5048817063e0372009c1551391002e00081ab0c861b643bc838b0f761e643508339001637b40098b59011a249c033827f05060ba456989bd128e13745bb849106b205bc1a1839a802f027400080190ef200241f8833b136e26cc00b801512e626f200ac0010f321b643bc8915122e2b4c55184dd16ee32e465682f50029006604e8705001a06ac004838b137a007c14c80ed12d9004e00086d90f321a8419c800b1552119c49385cd15a62df2007c9ab0006004c60e89bf0002271c003800907e2003c19b8a45139226dc00b89bd09fe1564039401795b63652007c50f0356271c40c800700120e2c4e4800f137a019c6ca85d501de122c636401582de0bda009c0031356307400081ab01f6271c459800700120fc41c589c9003e13646ca400f8046124437b40038002005400180090ef2190c6ca83710bca004c124861d06961a1418985870daa003c00c80170a0611bc4c7891f123a236c4368ca104e61c5a00cc0010c860fc44f189ab0a0611bc144871711fe240c0158acf13d62b6c09c400f9b2a000c0098015001214140148c130316092430e85e506e21a142c38009184a00044f18ca1001e2362009c0011b2a005432187790006307400e8019002e140c4c78915122e2a8c01089450026060c61e402180021de44c78917154625545f5813a803300042f283710ef2005c281801b0032255417e865b135d006600085e506e2006200dc01b0001007600085e506e21de400489f513c626ac4c78917123a2a8c436865f0026276c5f5801b833e0d340384015800200540018419183900560018c1d1b2a0054533800106e2188403e40198bb60e7a00ac00106e20024522877913ea278c4f9850313aa188403c83ed123e19dc0c3819f11b6339a001c001000600743bf84fd002a1b643218a83122a247c48e88ed15a6226c46d886d0756006400d801700021dfc36c844d08de2d2c01d87170db61a8c348828b0cea115441e81651941006e1c582b90a76005c00084fd15062474436891f11b6226c32186d908de33a401d87170b72163c044801b05fa1c0200dc00104b60974566401980021dfc36c84fd1506245432188ed07562474436894d1a6e25e400c80271355006600086d91506247443686430012278c237871704fe247c46d891515a60ae429d85b9030e180c54b87d3143a276a00ac001003a13f4001805b0efe002400c801b004236541638a450f2a24544908917105a23b45698abb152a299c40a80af1bea066c21a88c10646032400b85fd151a2ff409d8af9096a0bf41548b3704c20eec1e08745128e072401f8014804300740018019184a006e00084fd0492016c256877f00120fc44ef894d13e6278c11f815f102a0d041a88347086a04e44ed8915122e247c3d28ad3152a236c2fe898d12f2180c4d580650bc200844f5860501de1e442e1858709d61d943b48125036a2c6c06740198006092402d85c7006608fa00accf90f99000e00e8003002a289c00086430efe1e643508d5a802b00043bf80030db2190c00e84fd1506245447683ab123a21b448f88db122e2a8c569801512aa000400e800309fa2a0c48a8ad3122e2a8c48f88db123a21b43bf86d90c8623b41d580150e0a30741c5854b069e31045ea819f0036332c029401580021dfc36c844d0c8613f4004838b129a27d44f187990a9630c426e868f08de2a3c1568717164a21c412e828501120a42001cc1d003a000c00a895500020024016864916cd0056000801d183a000c27e877f001236545228795122e2a8c4aa80010012291427e854b069e050c0394003800213f43bf800913ea27cc4f1854b0c92275403989171546000c515833d13b600646ca400380021dfc4fa87990a9600244f1864913aa247c46d84fd122a2b4c5478917154603443458073064627cc4a680fb07e20e2c4598d95002a012c4a280ef0f22276c558803d033e28b41cd858712ba0db41b784eb00d2000c1da822314ed00b627e854b067201ca015c001170223b41bb8745079100761298d95183a000400483f115b6005400b800100120fc4032809280330d14035401780122d9a00ac00113c601944f5400f959e153a005c6a10672315a004c00b005630740d585190012205c09f8d950902342c1a3800f002e006472482fd000226fc4d784f30f4a00546788d8c803327a44f589ab13b613cc1448014802f000460e800b090201240d585190056002440b8155027e001c12483710bca0c4c132801704de2a941508043035223e408a80de802b000432187a50db229745418587123a174c43685f6801f) (ReplayFast.packedGroup 3 0x59c012899d0cda077a005c0030016003c00682fd0002004c36c864b00120fc44f189f50c06056c12489db0f4a005447f891505d6267409c401580022b4c1148b7713d6161c721401385fa027a006c001001e002c001800907e21e64009800d05fa0a2435089e30c06087c56b84ed09f2161c52589ea801b0bf400080130f321de400483f113be278c301836713b60034197801512e62a0c4f484f901450056000891504520052006c0010c0600244f187050ef200344f484ff1a8a363448a835904522cd400d401385fa1e644f980010012278c6ca8013103206ac004850f01de06b404d401393d6021c2da835903da)) (q (ReplayFast.packedGroup 2 0x1e402e85e50ce6002402d824901060034189802500221bf2002c00106e219cc0d5800907e2003c03c85e50f7600140a5831b0026018c28a80d50922367a009c0010ef2278c4f989eb13b613e432d400f86aa17c428784e10ec20572006c51500a1001e000800300ba1794339800913ea078c12480070106) (ReplayFast.packedGroup 1 0x158a34bc00080030012002c60e81ab1b2a01e43368005000e255400081ab04ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h28 h58 h60 h64 h84 h90
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3261,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z966 u84 84),Z4041,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1843,(R Z2567 u58 58)⟩,⟨⟨Z334,Z3591,Z334,Z334⟩,Z1183,Z2051,(R u101 Z2738 101)⟩,⟨⟨Z576,Z3827,Z576,Z576⟩,(R u60 (R u28 Z1412 28) 60),(R u60 Z2239 60),Z2857⟩,⟨⟨(R u71 Z749 71),Z3946,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1597,Z2378,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z61,Z3318,Z61,Z61⟩,⟨Z1054,Z4073,Z1054,Z1054⟩,(R u37 (R Z1888 u5 5) 37),Z2618⟩,⟨⟨Z387,Z3663,Z387,Z387⟩,(R Z1231 u84 84),(R u121 Z2096 121),Z2768⟩,⟨⟨Z632,Z3864,Z632,Z632⟩,Z1499,Z2276,Z2890⟩,⟨⟨Z797,Z3968,Z797,Z797⟩,Z1656,Z2418,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4107,Z1105,Z1105⟩,Z1931,Z2651⟩,⟨⟨Z453,Z3716,Z453,Z453⟩,(R u28 Z1302 28),Z2158,Z2793⟩,⟨⟨Z679,Z3895,Z679,Z679⟩,Z1526,Z2333,(R u57 Z2924 57)⟩,⟨⟨Z859,(R Z3992 u84 84),Z859,Z859⟩,Z1727,Z2465,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z264,Z3488,Z264,Z264⟩,⟨(R u7 Z1145 7),Z4142,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 (R u71 Z1997 71) 101),(R u60 Z2667 60)⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,Z1393,Z2217,Z2824⟩,⟨⟨Z704,Z3921,Z704,Z704⟩,Z1571,Z2359,(R u121 Z2940 121)⟩,⟨⟨Z885,(R Z4021 u90 90),Z885,Z885⟩,Z1763,(R u57 Z2503 57),Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z975 28),Z4048,(R u28 Z975 28),(R u28 Z975 28)⟩,Z1852,Z2580⟩,⟨⟨(R u7 Z342 7),Z3620,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1195,Z2056,Z2748⟩,⟨⟨(R Z596 u92 92),Z3831,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1470,Z2251,Z2863⟩,⟨⟨Z762,Z3951,Z762,Z762⟩,Z1605,Z2385,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u69 69),Z4078,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1892 101),Z2637⟩,⟨⟨(R u65 Z415 65),Z3670,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z2772⟩,⟨⟨(R Z649 u69 69),Z3874,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1507,(R u101 Z2307 101),Z2901⟩,⟨⟨Z802,(R Z3980 u84 84),Z802,Z802⟩,(R u37 (R u1 Z1666 1) 37),Z2429,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3397,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1117,Z4115,Z1117,Z1117⟩,(R u101 Z1936 101),(R u60 Z2655 60)⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,(R u28 Z1346 28),Z2166,Z2797⟩,⟨⟨Z685,(R Z3900 u84 84),Z685,Z685⟩,Z1534,Z2340,(R u57 Z2928 57)⟩,⟨⟨Z869,(R Z3997 u84 84),Z869,Z869⟩,Z1734,Z2479,Z3187⟩⟩,⟨⟨⟨Z287,Z3531,Z287,Z287⟩,⟨(R u71 Z1158 71),Z4151,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2022,Z2685⟩,⟨⟨Z523,Z3782,Z523,Z523⟩,(R u60 (R u28 Z1398 28) 60),Z2221,Z2834⟩,⟨⟨(R u7 Z720 7),Z3925,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1582,Z2366,(R u121 Z2944 121)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4025 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1788,(R u121 Z2519 121),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z4056,Z1025,Z1025⟩,Z1861,Z2590⟩,⟨⟨(R u71 Z361 71),Z3642,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1203,Z2061,Z2757⟩,⟨⟨Z602,Z3840,Z602,Z602⟩,Z1475,Z2258,(R Z2880 u64 64)⟩,⟨⟨Z783,Z3956,Z783,Z783⟩,Z1635,Z2394,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3330,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z4088,Z1076,Z1076⟩,(R u101 Z1901 101),Z2643⟩,⟨⟨(R u65 Z428 65),Z3691,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1274 121),Z2135,Z2781⟩,⟨⟨Z653,Z3878,Z653,Z653⟩,Z1511,(R u101 Z2316 101),Z2909⟩,⟨⟨(R u1 Z817 1),(R Z3984 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1692 65) 101),Z2435,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z1123,Z4129,Z1123,Z1123⟩,(R u101 Z1940 101),Z2659⟩,⟨⟨Z473,Z3756,Z473,Z473⟩,Z1381,Z2170,Z2802⟩,⟨⟨Z696,Z3906,Z696,Z696⟩,Z1542,Z2344,(R u121 Z2932 121)⟩,⟨⟨Z876,Z4004,Z876,Z876⟩,Z1752,Z2485,Z3194⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3546,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1167 71),Z4156,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2029,Z2700⟩,⟨⟨Z531,Z3787,Z531,Z531⟩,(R u60 (R u28 Z1403 28) 60),Z2225,Z2841⟩,⟨⟨(R u71 Z733 71),Z3936,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1586,Z2370,(R u121 Z2980 121)⟩,⟨⟨Z924,(R Z4029 u90 90),Z924,Z924⟩,Z1814,(R u121 Z2532 121),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u5 5),Z4066,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1868,Z2594⟩,⟨⟨(R u71 Z367 71),Z3652,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R u57 Z2074 57),Z2764⟩,⟨⟨(R Z621 u5 5),Z3860,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1495,Z2267,(R Z2885 u64 64)⟩,⟨⟨Z791,Z3963,Z791,Z791⟩,Z1652,Z2411,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z1099,Z4096,Z1099,Z1099⟩,(R u37 Z1910 37),Z2647⟩,⟨⟨Z446,Z3710,Z446,Z446⟩,(R u121 Z1280 121),(R Z2142 u58 58),Z2788⟩,⟨⟨Z670,Z3882,Z670,Z670⟩,Z1518,Z2325,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z843 65),(R Z3988 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1712,(R Z2461 u64 64),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3472,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1129,Z4136,Z1129,Z1129⟩,(R u37 (R u7 Z1971 7) 37),Z2663⟩,⟨⟨Z484,Z3760,Z484,Z484⟩,(R Z1389 u92 92),Z2194,Z2811⟩,⟨⟨Z700,Z3913,Z700,Z700⟩,Z1553,Z2348,(R u121 Z2936 121)⟩,⟨⟨Z881,(R Z4017 u90 90),Z881,Z881⟩,Z1757,(R u57 Z2490 57),Z3204⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3568,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z4161,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2034,(R u101 Z2729 101)⟩,⟨⟨Z541,Z3820,Z541,Z541⟩,(R u60 (R u28 Z1407 28) 60),(R u60 Z2231 60),Z2850⟩,⟨⟨(R u71 Z742 71),(R Z3942 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,Z2374,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z956,Z4034,Z956,Z956⟩,Z1821,(R Z2562 u58 58),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4044,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1844,Z2573⟩,⟨⟨(R u7 Z338 7),Z3604,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1186,Z2052,(R u101 Z2742 101)⟩,⟨⟨(R Z593 u92 92),Z3828,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u60 (R u28 Z1414 28) 60),(R u60 Z2240 60),Z2858⟩,⟨⟨(R u71 Z751 71),Z3947,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,Z2380,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z4074,Z1056,Z1056⟩,(R u101 Z1889 101),Z2619⟩,⟨⟨(R u1 Z389 1),Z3665,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1233 u84 84),(R u121 Z2100 121),Z2769⟩,⟨⟨Z635,Z3866,Z635,Z635⟩,Z1500,(R u37 Z2278 37),Z2891⟩,⟨⟨Z798,Z3970,Z798,Z798⟩,(R Z1657 u92 92),Z2420,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z4108,Z1108,Z1108⟩,(R u101 Z1932 101),(R u60 Z2652 60)⟩,⟨⟨Z456,Z3718,Z456,Z456⟩,Z1305,Z2161,Z2794⟩,⟨⟨Z680,Z3896,Z680,Z680⟩,Z1528,Z2335,(R u57 Z2925 57)⟩,⟨⟨Z864,(R Z3993 u84 84),Z864,Z864⟩,Z1728,Z2472,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z267,Z3500,Z267,Z267⟩,⟨(R u7 Z1148 7),Z4145,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 (R u71 Z1999 71) 101),Z2674⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,(R u28 Z1395 28),Z2218,Z2829⟩,⟨⟨(R u7 Z710 7),Z3922,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1574,Z2361,(R u121 Z2941 121)⟩,⟨⟨Z887,(R Z4022 u90 90),Z887,Z887⟩,Z1765,(R u57 Z2506 57),Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z981 28),Z4049,(R u28 Z981 28),(R u28 Z981 28)⟩,Z1853,Z2583⟩,⟨⟨(R u7 Z343 7),Z3632,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,Z2057,Z2753⟩,⟨⟨(R Z597 u92 92),Z3833,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1471,Z2253,Z2865⟩,⟨⟨Z771,Z3952,Z771,Z771⟩,Z1606,Z2388,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u69 69),Z4080,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1895 101),Z2639⟩,⟨⟨(R u65 Z418 65),Z3675,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),Z2112,Z2773⟩,⟨⟨(R Z650 u69 69),Z3875,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1508,(R u101 Z2310 101),Z2904⟩,⟨⟨Z803,(R (R Z3981 u84 84) u90 90),Z803,Z803⟩,(R u37 (R u1 Z1672 1) 37),Z2430,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨Z1119,Z4118,Z1119,Z1119⟩,(R u101 Z1937 101),(R u60 Z2656 60)⟩,⟨⟨Z460,Z3733,Z460,Z460⟩,(R u28 Z1349 28),Z2167,Z2798⟩,⟨⟨Z688,Z3902,Z688,Z688⟩,Z1535,Z2341,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z871,(R Z3998 u84 84),Z871,Z871⟩,Z1735,Z2482,Z3188⟩⟩,⟨⟨⟨Z288,Z3534,Z288,Z288⟩,⟨(R u71 Z1161 71),Z4152,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2023,(R (R Z2697 u84 84) u124 124)⟩,⟨⟨Z525,Z3783,Z525,Z525⟩,(R u28 Z1399 28),Z2222,Z2836⟩,⟨⟨(R u7 Z722 7),Z3926,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1583,Z2367,(R u121 Z2945 121)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4026 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1791,(R u121 Z2523 121),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1028,Z4057,Z1028,Z1028⟩,Z1865,Z2591⟩,⟨⟨(R u71 Z363 71),Z3644,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,Z2064,Z2758⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,Z1487,Z2260,(R Z2881 u64 64)⟩,⟨⟨Z785,Z3959,Z785,Z785⟩,Z1636,Z2401,(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3331,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,Z4090,Z1083,Z1083⟩,(R u101 (R Z1904 u69 69) 101),Z2644⟩,⟨⟨(R u65 Z431 65),Z3696,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1276 121),(R Z2138 u58 58),Z2783⟩,⟨⟨Z657,Z3879,Z657,Z657⟩,Z1512,(R u101 Z2317 101),Z2910⟩,⟨⟨(R u1 Z830 1),(R Z3985 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2456 u64 64),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z178,Z3449,Z178,Z178⟩,⟨Z1126,Z4131,Z1126,Z1126⟩,(R u101 Z1941 101),Z2660⟩,⟨⟨Z477,Z3757,Z477,Z477⟩,Z1384,Z2175,Z2803⟩,⟨⟨Z697,Z3908,Z697,Z697⟩,Z1546,Z2345,(R u121 Z2933 121)⟩,⟨⟨Z877,Z4007,Z877,Z877⟩,Z1753,Z2486,Z3200⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3563,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1169 71),Z4157,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2030,(R u37 Z2703 37)⟩,⟨⟨Z535,Z3789,Z535,Z535⟩,(R u60 (R u28 Z1404 28) 60),(R u60 Z2226 60),Z2843⟩,⟨⟨(R u71 Z736 71),Z3938,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,Z2371,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z938,(R Z4030 u90 90),Z938,Z938⟩,Z1817,Z2541,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3311 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u5 5),Z4067,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1869,Z2597⟩,⟨⟨(R u71 Z368 71),Z3656,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,(R u57 Z2076 57),Z2765⟩,⟨⟨Z628,Z3861,Z628,Z628⟩,Z1496,(R Z2270 u124 124),Z2887⟩,⟨⟨Z794,Z3964,Z794,Z794⟩,(R Z1653 u92 92),Z2412,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,Z4100,Z1101,Z1101⟩,(R u37 Z1911 37),Z2648⟩,⟨⟨Z447,Z3712,Z447,Z447⟩,(R Z1282 u90 90),(R Z2143 u58 58),Z2790⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,Z1519,Z2329,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z845 65),(R Z3989 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1723,Z2462,Z3158⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3475,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),Z4138,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 (R u7 Z1973 7) 37),(R u60 Z2664 60)⟩,⟨⟨(R Z487 u90 90),Z3762,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1390 u92 92),Z2195,Z2813⟩,⟨⟨Z701,Z3914,Z701,Z701⟩,Z1566,Z2349,(R u121 Z2937 121)⟩,⟨⟨Z882,(R Z4018 u90 90),Z882,Z882⟩,Z1758,(R u57 Z2493 57),Z3205⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3569,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z4163,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2035,(R u101 Z2732 101)⟩,⟨⟨Z546,Z3823,Z546,Z546⟩,(R u28 Z1408 28),Z2234,Z2853⟩,⟨⟨(R u71 Z745 71),Z3943,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,Z2375,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z958,Z4035,Z958,Z958⟩,Z1830,(R Z2563 u58 58),Z3258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z972 28),Z4045,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1848,Z2578⟩,⟨⟨(R u7 Z339 7),Z3610,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,Z2054,(R u101 Z2745 101)⟩,⟨⟨Z594,Z3829,Z594,Z594⟩,Z1447,(R u60 Z2242 60),Z2859⟩,⟨⟨Z754,Z3948,Z754,Z754⟩,Z1600,Z2381,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,Z4075,Z1058,Z1058⟩,(R u101 Z1890 101),Z2627⟩,⟨⟨(R u1 Z392 1),Z3666,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1235,(R u121 Z2102 121),Z2770⟩,⟨⟨Z637,Z3868,Z637,Z637⟩,Z1505,Z2299,Z2895⟩,⟨⟨Z800,Z3971,Z800,Z800⟩,(R Z1658 u92 92),Z2421,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z4109,Z1113,Z1113⟩,(R u101 Z1933 101),Z2653⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,(R Z1313 u58 58),Z2164,Z2795⟩,⟨⟨Z682,Z3898,Z682,Z682⟩,Z1529,Z2336,(R u57 Z2926 57)⟩,⟨⟨Z865,(R Z3994 u84 84),Z865,Z865⟩,Z1729,Z2473,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3515,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1149 7),Z4146,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 (R u71 Z2000 71) 101),Z2676⟩,⟨⟨Z514,Z3778,Z514,Z514⟩,(R u28 Z1396 28),Z2219,Z2830⟩,⟨⟨(R u7 Z713 7),Z3923,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1580,Z2362,(R u121 Z2942 121)⟩,⟨⟨Z897,(R Z4023 u90 90),Z897,Z897⟩,Z1773,Z2511,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z4052,Z993,Z993⟩,Z1854,Z2588⟩,⟨⟨(R u7 Z344 7),Z3633,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,Z2059,Z2754⟩,⟨⟨(R Z598 u92 92),Z3835,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1472,Z2254,Z2869⟩,⟨⟨Z773,Z3953,Z773,Z773⟩,Z1609,Z2389,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),Z4086,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u101 Z1898 101),Z2641⟩,⟨⟨(R u65 Z422 65),Z3689,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1253 57),Z2117,Z2776⟩,⟨⟨(R Z651 u69 69),Z3876,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1509,(R u101 Z2311 101),Z2906⟩,⟨⟨Z804,(R Z3982 u84 84),Z804,Z804⟩,(R u37 (R u1 Z1677 1) 37),Z2432,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z157,Z3425,Z157,Z157⟩,⟨Z1120,Z4121,Z1120,Z1120⟩,(R u101 Z1938 101),Z2657⟩,⟨⟨Z467,Z3738,Z467,Z467⟩,Z1358,Z2168,Z2799⟩,⟨⟨Z691,(R Z3903 u90 90),Z691,Z691⟩,Z1540,Z2342,(R u121 Z2930 121)⟩,⟨⟨Z873,(R Z3999 u90 90),Z873,Z873⟩,Z1749,Z2483,Z3192⟩⟩,⟨⟨⟨Z290,Z3543,Z290,Z290⟩,⟨(R u71 Z1163 71),Z4153,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2025,(R (R Z2698 u84 84) u124 124)⟩,⟨⟨Z526,Z3784,Z526,Z526⟩,(R u28 Z1400 28),Z2223,Z2837⟩,⟨⟨(R u7 Z723 7),Z3928,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1584,Z2368,(R u121 Z2977 121)⟩,⟨⟨Z917,(R Z4027 u90 90),Z917,Z917⟩,Z1799,(R u121 Z2525 121),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3305,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4059,Z1032,Z1032⟩,Z1866,Z2592⟩,⟨⟨(R u71 Z365 71),Z3645,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,(R u57 Z2067 57),Z2760⟩,⟨⟨Z609,Z3858,Z609,Z609⟩,Z1489,Z2262,(R Z2883 u64 64)⟩,⟨⟨Z787,(R Z3960 u84 84),Z787,Z787⟩,Z1642,Z2404,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1097,Z4091,Z1097,Z1097⟩,Z1905,Z2645⟩,⟨⟨Z436,Z3707,Z436,Z436⟩,(R u121 Z1277 121),(R Z2140 u58 58),Z2784⟩,⟨⟨Z663,Z3880,Z663,Z663⟩,Z1513,(R u101 Z2320 101),Z2911⟩,⟨⟨Z833,(R Z3986 u84 84),Z833,Z833⟩,(R u101 (R u65 Z1703 65) 101),(R Z2458 u64 64),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z182,Z3458,Z182,Z182⟩,⟨Z1127,Z4132,Z1127,Z1127⟩,Z1957,(R u60 Z2661 60)⟩,⟨⟨Z479,Z3758,Z479,Z479⟩,Z1386,Z2191,Z2806⟩,⟨⟨Z698,Z3910,Z698,Z698⟩,(R Z1547 u90 90),Z2346,(R u121 Z2934 121)⟩,⟨⟨Z879,Z4011,Z879,Z879⟩,Z1754,Z2487,Z3202⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3564,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1171 71),Z4158,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2031,(R u37 Z2710 37)⟩,⟨⟨Z538,Z3791,Z538,Z538⟩,(R u28 Z1405 28),Z2228,Z2845⟩,⟨⟨(R u71 Z739 71),Z3939,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,Z2372,Z2999⟩,⟨⟨Z943,(R Z4032 u90 90),Z943,Z943⟩,Z1818,Z2544,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3315 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1050,Z4069,Z1050,Z1050⟩,Z1870,Z2615⟩,⟨⟨(R u71 Z370 71),Z3658,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,(R u57 Z2080 57),Z2766⟩,⟨⟨Z629,Z3862,Z629,Z629⟩,Z1497,(R Z2272 u124 124),Z2888⟩,⟨⟨Z795,Z3965,Z795,Z795⟩,(R Z1654 u92 92),Z2414,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,Z4102,Z1102,Z1102⟩,(R u37 Z1912 37),(R u60 Z2649 60)⟩,⟨⟨Z450,Z3713,Z450,Z450⟩,(R u28 Z1291 28),Z2148,Z2791⟩,⟨⟨Z675,Z3884,Z675,Z675⟩,Z1520,Z2330,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z849 65),(R Z3990 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1724,Z2463,Z3178⟩⟩,⟨⟨⟨Z247,Z3477,Z247,Z247⟩,⟨(R u7 Z1137 7),Z4140,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 (R u7 Z1974 7) 37),(R u60 Z2665 60)⟩,⟨⟨(R Z490 u90 90),Z3763,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1391 u92 92),Z2211,Z2815⟩,⟨⟨Z702,Z3916,Z702,Z702⟩,Z1568,Z2356,(R u121 Z2938 121)⟩,⟨⟨Z883,(R Z4019 u90 90),Z883,Z883⟩,Z1760,(R u57 Z2497 57),Z3206⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3570,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,Z2048,(R u101 Z2734 101)⟩,⟨⟨Z573,Z3824,Z573,Z573⟩,(R u60 (R u28 Z1409 28) 60),(R u60 Z2235 60),Z2855⟩,⟨⟨(R u71 Z746 71),Z3944,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,Z2376,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z961,Z4037,Z961,Z961⟩,Z1839,(R Z2565 u58 58),Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z4046,Z973,Z973⟩,Z1850,Z2579⟩,⟨⟨(R u7 Z341 7),Z3613,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,Z2055,(R u101 Z2746 101)⟩,⟨⟨(R Z595 u92 92),Z3830,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1469,Z2250,Z2862⟩,⟨⟨Z758,Z3950,Z758,Z758⟩,Z1604,Z2382,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u69 69),Z4077,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1891 101),Z2630⟩,⟨⟨(R u1 Z401 1),Z3668,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1239 57),(R u121 Z2106 121),Z2771⟩,⟨⟨(R Z647 u69 69),Z3873,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1506,(R u101 Z2304 101),Z2899⟩,⟨⟨Z801,Z3978,Z801,Z801⟩,Z1659,Z2427,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z4110,Z1115,Z1115⟩,(R u101 Z1934 101),Z2654⟩,⟨⟨Z458,Z3721,Z458,Z458⟩,Z1341,Z2165,Z2796⟩,⟨⟨Z683,(R Z3899 u84 84),Z683,Z683⟩,Z1530,Z2339,(R u57 Z2927 57)⟩,⟨⟨Z868,(R Z3995 u84 84),Z868,Z868⟩,Z1732,Z2475,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z285,Z3524,Z285,Z285⟩,⟨Z1151,Z4148,Z1151,Z1151⟩,Z2011,Z2679⟩,⟨⟨Z522,Z3780,Z522,Z522⟩,(R u28 Z1397 28),Z2220,Z2833⟩,⟨⟨(R u7 Z714 7),Z3924,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,Z2365,(R u121 Z2943 121)⟩,⟨⟨Z909,(R Z4024 u90 90),Z909,Z909⟩,Z1787,(R u121 Z2516 121),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3299,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z4055,Z1023,Z1023⟩,Z1857,Z2589⟩,⟨⟨Z360,Z3635,Z360,Z360⟩,Z1201,Z2060,Z2755⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,Z1473,Z2256,Z2875⟩,⟨⟨Z779,Z3954,Z779,Z779⟩,Z1634,Z2392,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u69 69),Z4087,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1899 101),Z2642⟩,⟨⟨(R u65 Z424 65),Z3690,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1254 57),Z2126,Z2780⟩,⟨⟨Z652,Z3877,Z652,Z652⟩,Z1510,(R u101 Z2313 101),Z2907⟩,⟨⟨Z811,(R Z3983 u84 84),Z811,Z811⟩,(R u37 (R u1 Z1678 1) 37),Z2434,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z160,Z3443,Z160,Z160⟩,⟨Z1121,Z4125,Z1121,Z1121⟩,(R u101 Z1939 101),(R u60 Z2658 60)⟩,⟨⟨Z470,Z3754,Z470,Z470⟩,Z1379,Z2169,Z2800⟩,⟨⟨Z695,(R Z3904 u90 90),Z695,Z695⟩,Z1541,Z2343,(R u121 Z2931 121)⟩,⟨⟨Z875,Z4001,Z875,Z875⟩,Z1750,Z2484,Z3193⟩⟩,⟨⟨⟨Z293,Z3545,Z293,Z293⟩,⟨(R u71 Z1165 71),Z4154,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2028,(R (R Z2699 u84 84) u124 124)⟩,⟨⟨Z529,Z3786,Z529,Z529⟩,(R u60 (R u28 Z1401 28) 60),Z2224,Z2839⟩,⟨⟨(R u7 Z725 7),Z3932,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1585,Z2369,(R u121 Z2978 121)⟩,⟨⟨Z921,(R Z4028 u90 90),Z921,Z921⟩,Z1813,(R u121 Z2529 121),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,Z4064,Z1041,Z1041⟩,Z1867,Z2593⟩,⟨⟨(R u71 Z366 71),Z3651,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1217,(R u57 Z2070 57),Z2762⟩,⟨⟨(R Z620 u5 5),Z3859,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1494,Z2264,(R Z2884 u64 64)⟩,⟨⟨Z790,(R Z3962 u90 90),Z790,Z790⟩,Z1646,Z2409,Z3105⟩⟩,⟨⟨⟨Z87,Z3337,Z87,Z87⟩,⟨Z1098,Z4092,Z1098,Z1098⟩,(R u37 Z1906 37),Z2646⟩,⟨⟨Z440,Z3708,Z440,Z440⟩,(R u121 Z1279 121),(R Z2141 u58 58),Z2786⟩,⟨⟨Z664,Z3881,Z664,Z664⟩,Z1517,(R u101 Z2322 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z840 65),(R Z3987 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2460 u64 64),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z185,Z3469,Z185,Z185⟩,⟨Z1128,Z4133,Z1128,Z1128⟩,(R u37 (R u7 Z1962 7) 37),(R u60 Z2662 60)⟩,⟨⟨Z481,Z3759,Z481,Z481⟩,(R Z1388 u92 92),Z2193,Z2808⟩,⟨⟨Z699,Z3912,Z699,Z699⟩,(R Z1551 u90 90),Z2347,(R u121 Z2935 121)⟩,⟨⟨Z880,Z4015,Z880,Z880⟩,Z1755,Z2488,Z3203⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3566,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z4160,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2033,(R u37 Z2712 37)⟩,⟨⟨Z540,Z3816,Z540,Z540⟩,(R u28 Z1406 28),(R u60 Z2229 60),Z2847⟩,⟨⟨(R u71 Z740 71),(R Z3940 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2373,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z954,(R Z4033 u90 90),Z954,Z954⟩,Z1819,Z2557,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,Z4072,Z1051,Z1051⟩,(R u37 Z1875 37),Z2616⟩,⟨⟨Z386,Z3661,Z386,Z386⟩,Z1228,(R u121 Z2093 121),Z2767⟩,⟨⟨Z631,Z3863,Z631,Z631⟩,Z1498,(R Z2274 u124 124),Z2889⟩,⟨⟨Z796,Z3967,Z796,Z796⟩,(R Z1655 u92 92),Z2415,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z4105,Z1104,Z1104⟩,(R u37 Z1913 37),Z2650⟩,⟨⟨Z452,Z3715,Z452,Z452⟩,(R u28 Z1299 28),Z2150,Z2792⟩,⟨⟨Z678,Z3885,Z678,Z678⟩,Z1521,Z2332,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z854 65),(R Z3991 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1726,Z2464,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z261,Z3486,Z261,Z261⟩,⟨(R u7 Z1139 7),Z4141,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 (R u71 Z1988 71) 101),Z2666⟩,⟨⟨(R Z491 u90 90),Z3774,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1392 u92 92),Z2214,Z2817⟩,⟨⟨Z703,Z3920,Z703,Z703⟩,Z1569,Z2358,(R u121 Z2939 121)⟩,⟨⟨Z884,(R Z4020 u90 90),Z884,Z884⟩,Z1761,(R u57 Z2499 57),Z3207⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3589,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2049,(R u101 Z2736 101)⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,(R u60 (R u28 Z1410 28) 60),(R u60 Z2237 60),Z2856⟩,⟨⟨(R u71 Z748 71),Z3945,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1595,Z2377,(R u57 Z3010 57)⟩,⟨⟨(R Z964 u84 84),Z4040,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1842,(R Z2566 u58 58),Z3260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
