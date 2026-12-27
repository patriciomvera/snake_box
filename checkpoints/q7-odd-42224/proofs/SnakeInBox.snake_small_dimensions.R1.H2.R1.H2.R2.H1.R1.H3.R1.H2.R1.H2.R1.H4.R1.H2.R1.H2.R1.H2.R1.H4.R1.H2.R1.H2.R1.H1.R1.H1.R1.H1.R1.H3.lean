import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (lf 56627600613411) (lf 909391) (lf 141303419347153)) (node (node (lf 112711552966797) (lf 13892812828) (lf 112711552966797) (lf 112711552966797)) (lf 11216124835161333678096) (lf 136904298930377) (lf 2105473)) (node (node (lf 48930482233367) (lf 138550948364346) (lf 48930482233367) (lf 48930482233367)) (lf 12953559213) (lf 106390194929471083827036192) (lf 3490073)) (node (node (lf 35736342749213) (lf 125359358771296) (lf 35736342749213) (lf 35736342749213)) (lf 55531042054213) (lf 8855486620552901755048) (lf 3293515))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (lf 89462576903014139050622984) (lf 132506252353737) (lf 811091)) (node (node (lf 10805715081) (lf 116559507521576) (lf 10805715081) (lf 10805715081)) (lf 3691405347) (lf 53332555816989) (lf 141304224751841)) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (lf 69823350956079) (lf 7181459491) (lf 3309863)) (node (node (lf 106113677910173) (lf 139654083887216) (lf 106113677910173) (lf 106113677910173)) (lf 8486430125394151096454) (lf 68727060930661) (lf 3277151))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 102762974726248130400632900) (lf 17249018073)) (node (node (lf 46730922074131) (lf 1753260) (lf 46730922074131) (lf 46730922074131)) (lf 104465886920854) (lf 121510733455517) (lf 3285391)) (node (node (lf 51129237069845) (lf 17047249022) (lf 51129237069845) (lf 51129237069845)) (lf 9371810785588483047582) (lf 1062977070777794724) (lf 3473719)) (node (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 116558433779736) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 48933972287513) (lf 114852675792886373586534460)) (node (node (lf 10537312389) (lf 123157516910646) (lf 10537312389) (lf 10537312389)) (lf 68723839311931) (lf 9298154428528259072156) (lf 3244303)) (node (node (lf 4228128799) (lf 2031823) (lf 4228128799) (lf 4228128799)) (lf 141300197728433) (lf 132506789404901) (lf 3522881)) (node (lf 95119098552483) (lf 7315529805) (lf 140203907735727) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 1958095) (lf 9445818464107210014896)) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 8265118743802991411352) (lf 70927023743073)) (node (node (lf 84628054144109948558278664) (lf 109964048269376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12684992669) (lf 141302345474209) (lf 3277083)) (node (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 97926681079912863791333380) (lf 7315742819) (lf 3244369))) (node (node (node (lf 4630618117) (lf 13422362631) (lf 4630618117) (lf 4630618117)) (lf 89464347826477860678565896) (lf 8265082710607389065360) (lf 8389566565)) (node (node (lf 14027071633) (lf 126455112319016) (lf 14027071633) (lf 14027071633)) (lf 12684927125) (lf 68725987057749) (lf 141304224555201)) (node (node (lf 32437673615379) (lf 1753155) (lf 32437673615379) (lf 32437673615379)) (lf 69823216705591) (lf 59930162274341) (lf 3424553)) (node (lf 88521223381137) (lf 44535120437257) (lf 13429734148749317144652) (lf 3408225))) (node (node (node (lf 319495) (lf 16912539772) (lf 319495) (lf 319495)) (lf 130304007577765) (lf 102762974726246480931749908) (lf 8389615707)) (node (node (lf 46730922074117) (lf 16107536496) (lf 46730922074117) (lf 46730922074117)) (lf 35737953443865) (lf 123709890928797) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260913) (lf 13208337187768711561254) (lf 3391803)) (node (lf 2885984291) (lf 876635) (lf 1957999) (lf 3391851))) (node (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 12819226795) (lf 119311441764553) (lf 139104060407996)) (node (node (lf 1237015) (lf 16644489270) (lf 1237015) (lf 1237015)) (lf 1423205656265465914) (lf 69825498701855) (lf 3457297)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 9445602264933595480224) (lf 136904835915977) (lf 3211591)) (node (lf 15369281699) (lf 5167947789) (lf 62129856913489) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 5435957261) (lf 138548935098396) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 6376087579) (lf 70926889525313)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 3490077)) (node (node (lf 53330676293661) (lf 16644866148) (lf 53330676293661) (lf 53330676293661)) (lf 125908377182341) (lf 109412288176133265261609002) (lf 3424597))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 5704933395) (lf 2040039)) (node (node (lf 1812111379) (lf 12215222326) (lf 1812111379) (lf 1812111379)) (lf 12617810068) (lf 68725718556749) (lf 141303419248833)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672799) (lf 107598678058756990325784612) (lf 3244331)) (node (lf 123705863938193) (lf 99135754527527676485861384) (lf 130307900350637) (lf 3539297))) (node (node (node (lf 1368199) (lf 11543969816) (lf 1368199) (lf 1368199)) (lf 8707709976289488486540) (lf 121510330671253) (lf 8523833403)) (node (node (lf 10268876947) (lf 102266795671606) (lf 10268876947) (lf 10268876947)) (lf 94905178124558541550600218) (lf 139103053717709) (lf 3178761)) (node (node (lf 121508719763613) (lf 14227767375) (lf 121508719763613) (lf 121508719763613)) (lf 35738222010417) (lf 57731273498697) (lf 3277117)) (node (lf 11208532131) (lf 1925325) (lf 69826572574767) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 139648178307096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 10256524826167014998022) (lf 13087752250) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115557187757) (lf 9371954918370892693662) (lf 3211543)) (node (node (lf 12819112095) (lf 139652204838996) (lf 12819112095) (lf 12819112095)) (lf 565315) (lf 132506789388457) (lf 3408201)) (node (lf 125905424130181) (lf 15906480325) (lf 111225898279995991999184976) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 1409159) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 62128917192721) (lf 958515)) (node (node (lf 5436088337) (lf 11274838056) (lf 5436088337) (lf 5436088337)) (lf 132503030800529) (lf 122060556427418) (lf 141304359002305)) (node (node (lf 972865490711134356) (lf 16644571200) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823350956091) (lf 6913040483) (lf 3391779)) (node (node (lf 53330676293649) (lf 16644882534) (lf 53330676293649) (lf 53330676293649)) (lf 1630279) (lf 1941613) (lf 3227993))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (lf 1342104577880973346) (lf 46734814781461) (lf 2089143)) (node (node (lf 10403111059) (lf 1597612) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947542) (lf 123709890978005) (lf 3187075)) (node (node (lf 981871590655615122) (lf 16107724912) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372703) (lf 129757943210180) (lf 3309873)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 999917878962077846) (lf 114852675792889672658419772)) (node (node (lf 10537345173) (lf 109963377180726) (lf 10537345173) (lf 10537345173)) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3195149)) (node (node (lf 8117414155484147122316) (lf 15435874383) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96718788228421268288241696) (lf 62129454227529) (lf 3408193)) (node (lf 1351717) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 102265050841116) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446953) (lf 136904298930389) (lf 14093889002892771967038)) (node (node (lf 118208171548823) (lf 123157785346106) (lf 118208171548823) (lf 118208171548823)) (lf 16980091067) (lf 53332690018385) (lf 3375385)) (node (node (lf 12819095703) (lf 16107880560) (lf 12819095703) (lf 12819095703)) (lf 1614019) (lf 136905372803273) (lf 3162443)) (node (lf 15369281669) (lf 15906480269) (lf 111225898279994892218925104) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 1712335) (lf 141303419347121)) (node (node (lf 918820095555379332) (lf 116558702215196) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318524526761) (lf 123709622395033) (lf 70927023841393)) (node (node (lf 18143619751945) (lf 139650460008506) (lf 18143619751945) (lf 18143619751945)) (lf 12953559197) (lf 106390194929469984315408416) (lf 3522841)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 55531042086981) (lf 9150634525732254580904) (lf 3342667))) (node (node (node (lf 872488965) (lf 1597447) (lf 872488965) (lf 872488965)) (lf 89464347826477860678582308) (lf 123709085524113) (lf 811059)) (node (node (lf 11879456905) (lf 14362673192) (lf 11879456905) (lf 11879456905)) (lf 3691405331) (lf 68725718605909) (lf 141304224751809)) (node (node (lf 32437673631771) (lf 1597519) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956063) (lf 1876069) (lf 3326247)) (node (node (lf 123705863954589) (lf 16913465468) (lf 123705863954589) (lf 123705863954589)) (lf 8486466157489704943750) (lf 62129722662989) (lf 3318163))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 102762089264516544363790356) (lf 140754200363224)) (node (node (lf 46731190509587) (lf 15033794656) (lf 46731190509587) (lf 46731190509587)) (lf 35737953558569) (lf 139103053766813) (lf 3293443)) (node (node (lf 51129237020685) (lf 13422420040) (lf 51129237020685) (lf 51129237020685)) (lf 9371806279240076607646) (lf 1892455) (lf 3506487)) (node (lf 8265006124671624741008) (lf 630851) (lf 130307497500845) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 14362542104) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 53332287234073) (lf 140754468831452)) (node (node (lf 14295474325) (lf 125356540198966) (lf 14295474325) (lf 14295474325)) (lf 68723570860061) (lf 9298167940976408625308) (lf 3260687)) (node (node (lf 6375612447) (lf 14363033684) (lf 6375612447) (lf 6375612447)) (lf 869299194305052832) (lf 136904835916005) (lf 3547567)) (node (lf 11342749859) (lf 5436448781) (lf 9372022478413690945710) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 10200743943) (lf 548883) (lf 548883)) (lf 88859811084653856798556166) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 9150562459341049888920) (lf 70927023743041)) (node (node (lf 84628054252200188107210772) (lf 12885549120) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091053) (lf 123709622460577) (lf 3326235)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 117111747322053) (lf 7315742763) (lf 3342673))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 8855378520966094717072) (lf 8389566549)) (node (node (lf 14027202705) (lf 131952670539816) (lf 14027202705) (lf 14027202705)) (lf 1540260) (lf 53332555767837) (lf 141303956250849)) (node (node (lf 10404224882845128286226) (lf 1753283) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705583) (lf 107598678076773038304280644) (lf 3457321)) (node (lf 106113677893785) (lf 48933703852041) (lf 139104396091627) (lf 3440993))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (lf 130304812916909) (lf 102762974726248130400518164) (lf 8389615675)) (node (node (lf 46731190509573) (lf 2031788) (lf 46731190509573) (lf 46731190509573)) (lf 1531963) (lf 139103322218701) (lf 3514795)) (node (node (lf 88521223397525) (lf 131954818023496) (lf 88521223397525) (lf 88521223397525)) (lf 35738356260897) (lf 13208364209366475784230) (lf 3440955)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 69826572574827) (lf 3506539))) (node (node (node (lf 110512261111941) (lf 131951596797976) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 136903762043093) (lf 1153060608667254972)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 1423205656064114716) (lf 12913153249393756454942) (lf 3490065)) (node (node (lf 6375596055) (lf 131955623329876) (lf 6375596055) (lf 6375596055)) (lf 1153027620231053472) (lf 128108608430249) (lf 3227975)) (node (lf 11611218085) (lf 14027432133) (lf 62129856913457) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 11274616839) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 53331750395921) (lf 1007733)) (node (node (lf 2214731785) (lf 139648446742556) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 104576584825608357357961242) (lf 70926889394241)) (node (node (lf 84122774184073) (lf 125357211287616) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 9445746397716005126304) (lf 3522845)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 7822338331541218279556) (lf 16040960235) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1753095) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 1744981) (lf 2040023)) (node (node (lf 1812127763) (lf 12483657786) (lf 1812127763) (lf 1812127763)) (lf 12617810068) (lf 68725718556701) (lf 9482770506747171569856)) (node (node (lf 102814874558611) (lf 15435874371) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405487) (lf 107598678076771388835266596) (lf 3309867)) (node (lf 123708011454621) (lf 119311039013001) (lf 139104127639725) (lf 3375461))) (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 8707709974640019669132) (lf 120960776315076) (lf 8255266875)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 94905178124557991190806554) (lf 121510330736797) (lf 3227913)) (node (node (lf 6936696433977169445004) (lf 1753167) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222010401) (lf 57731273498665) (lf 3326269)) (node (lf 11476967587) (lf 1794243) (lf 69826438324327) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 92369446043676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622121) (lf 136903762043081) (lf 14093889002893577404510)) (node (node (lf 10256632915856606773254) (lf 109963645616186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 139101174472891) (lf 9371950412022486253726) (lf 3227927)) (node (node (lf 14966595743) (lf 15034138720) (lf 14966595743) (lf 14966595743)) (lf 581699) (lf 136904835899593) (lf 3424585)) (node (lf 11611185285) (lf 13758931085) (lf 111225898279995991999184944) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 101553310987325458780586000) (lf 1007715)) (node (node (lf 5436219409) (lf 13087604776) (lf 5436219409) (lf 5436219409)) (lf 132504104607889) (lf 1810525) (lf 141304358969537)) (node (node (lf 972861642219094152) (lf 138551351017536) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356211759) (lf 7181475939) (lf 3506467)) (node (node (lf 87046200935750735069642768) (lf 138553901154406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12027628456416746422278) (lf 62129722712165) (lf 3359067))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (lf 1342130966160039970) (lf 51133264076869) (lf 1892567)) (node (node (lf 84672462880915) (lf 13423181896) (lf 84672462880915) (lf 84672462880915)) (lf 11437233557518980268054) (lf 139103322218715) (lf 3195139)) (node (node (lf 981886983952621714) (lf 2031683) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117039) (lf 129757943210148) (lf 3359031)) (node (lf 7084274890716363292816) (lf 8560226109437932765320) (lf 139104396091565) (lf 3506533))) (node (node (node (lf 40134925950981) (lf 13087473688) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 1777753) (lf 114852675792889672658288700)) (node (node (lf 117108525703317) (lf 13893025846) (lf 117108525703317) (lf 117108525703317)) (lf 103366643761306) (lf 8265136760400524181660) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 16107044943) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96718788228421268288176160) (lf 62129454227497) (lf 3440961)) (node (lf 55528088969251) (lf 1679437) (lf 132507192090855) (lf 3441009))) (node (node (node (lf 1207006482650996740) (lf 10469531676) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 62125695639569) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 7895918115861830975622) (lf 126456320278586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399599773) (lf 53332690018337) (lf 3408153)) (node (node (lf 14966841503) (lf 2031830) (lf 14966841503) (lf 14966841503)) (lf 1630403) (lf 136905372803241) (lf 3195211)) (node (lf 8412490009117514285188) (lf 663631) (lf 132507192107241) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 1695943) (lf 141303419314353)) (node (node (lf 9961593105864873607174) (lf 14362574876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 136904298930329) (lf 70927023841377)) (node (node (lf 31337759285257) (lf 12885450816) (lf 31337759285257) (lf 31337759285257)) (lf 16980123837) (lf 123709890961569) (lf 3195163)) (node (node (lf 53328528793625) (lf 131956428636256) (lf 53328528793625) (lf 53328528793625)) (lf 55531042021381) (lf 1925227) (lf 3178833))) (node (node (node (lf 2483101701) (lf 1105987) (lf 2483101701) (lf 2483101701)) (lf 89464347826474012186542088) (lf 132505178546321) (lf 679987)) (node (node (lf 14026940553) (lf 123156577386536) (lf 14026940553) (lf 14026940553)) (lf 3959840803) (lf 68725718605853) (lf 141304224686305)) (node (node (lf 32437539397651) (lf 14227767363) (lf 32437539397651) (lf 32437539397651)) (lf 34638576148527) (lf 59930430971973) (lf 3375401)) (node (node (lf 106113677910169) (lf 17047683198) (lf 106113677910169) (lf 106113677910169)) (lf 1646665) (lf 68727060930637) (lf 3342687))) (node (node (node (lf 73735) (lf 2031623) (lf 73735) (lf 73735)) (lf 130303739125925) (lf 102762974726248130400632852) (lf 8523849851)) (node (node (lf 15944596496389) (lf 15302230116) (lf 15944596496389) (lf 15944596496389)) (lf 35737953558553) (lf 123709890928845) (lf 3326211)) (node (node (lf 85837127537679366701088780) (lf 14362935368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1581121) (lf 13208364209916567371846) (lf 3522871)) (node (lf 8265006124671490523280) (lf 745549) (lf 139104127393965) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 1549291054346960968) (lf 140754468831420)) (node (node (lf 14295408773) (lf 126456051843126) (lf 14295408773) (lf 14295408773)) (lf 68723839311901) (lf 1826911) (lf 3293455)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 1153027620231151792) (lf 132506789404873) (lf 3178821)) (node (lf 11611185315) (lf 6241755205) (lf 1974385) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (lf 88859811120685952352403462) (lf 53331750395977) (lf 9445818464107209818288)) (node (node (lf 927837191354318982) (lf 131951865233436) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390276241) (lf 9150593986187708924056) (lf 70927023611969)) (node (node (lf 84628054252196339615170568) (lf 116561118134336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16980091037) (lf 141302345375905) (lf 3375389)) (node (node (lf 53328528777241) (lf 126459138850916) (lf 53328528777241) (lf 53328528777241)) (lf 125908377215173) (lf 7449960547) (lf 3375445))) (node (node (node (lf 4630683653) (lf 1105999) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 8855446076609906966672) (lf 7852564565)) (node (node (lf 1204243) (lf 16644374568) (lf 1204243) (lf 1204243)) (lf 1540244) (lf 53332555702301) (lf 141303956250817)) (node (node (lf 10404368998033204142098) (lf 15033172035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705567) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 123705863938201) (lf 99135754527523827993837576) (lf 132507057873069) (lf 3490145))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (lf 6936768500368374268044) (lf 121510599237781) (lf 8523833451)) (node (node (lf 10182728842672787832836) (lf 16912842876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 94905178124558541550665770) (lf 123709890863261) (lf 3522821)) (node (node (lf 121506572230797) (lf 16644636744) (lf 121506572230797) (lf 121506572230797)) (lf 35738356228145) (lf 1908841) (lf 3522875)) (node (lf 6644097059) (lf 1679555) (lf 62129856929839) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 16644243480) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 119311441764505) (lf 2089087)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 1423205656265465884) (lf 123710025195735) (lf 3391763)) (node (node (lf 86441664369572614550798358) (lf 16644735060) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1153027620096835744) (lf 136905372803301) (lf 3342663)) (node (lf 11342749829) (lf 15906513101) (lf 62129856716849) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 11275395112) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 62128917192777) (lf 958563)) (node (node (lf 3288473609) (lf 11544100904) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 14967087323) (lf 70926084087873)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 35738356244535) (lf 9445746397715736690848) (lf 3522847)) (node (node (lf 53328528744465) (lf 139653278580836) (lf 53328528744465) (lf 53328528744465)) (lf 8412634141899923931268) (lf 15906726059) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1753223) (lf 13221568645) (lf 13221568645)) (lf 1400875) (lf 51133264076883) (lf 2039991)) (node (node (lf 82814444134824463330082835) (lf 12886310976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 68725718491165) (lf 9482770506746634698944)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405471) (lf 107598678076773038304034852) (lf 3326251)) (node (lf 106113677861009) (lf 128107132035209) (lf 139104396091621) (lf 3391845))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 120960776315028) (lf 2072701)) (node (node (lf 10537312403) (lf 12214362166) (lf 10537312403) (lf 10537312403)) (lf 104466222637226) (lf 139103053717661) (lf 3326217)) (node (node (lf 8117414157133615939732) (lf 1753295) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 96716463925156082222497824) (lf 62129454243881) (lf 3350935)) (node (lf 11476983971) (lf 1925315) (lf 69826438324271) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 11544002588) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 136903762043033) (lf 14093889002893577404478)) (node (node (lf 87421443301523) (lf 116560715481146) (lf 87421443301523) (lf 87421443301523)) (lf 12685107373) (lf 1843297) (lf 3277079)) (node (node (lf 10671579287) (lf 15302574180) (lf 10671579287) (lf 10671579287)) (lf 680003) (lf 136904835899561) (lf 3457353)) (node (lf 15369347237) (lf 15906611405) (lf 111225898279995991998988336) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 101553901283135817486237712) (lf 1007699)) (node (node (lf 82209907429036952849055752) (lf 109962437656616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497320592) (lf 53332555817045) (lf 141304358904033)) (node (node (lf 972865490711134344) (lf 139650862661696) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356211743) (lf 6778806307) (lf 3309861)) (node (node (lf 87046201075363972919820304) (lf 16644964464) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12027736546106338197510) (lf 68727060930667) (lf 3277149))) (node (node (node (lf 11074183301) (lf 15435874311) (lf 11074183301) (lf 11074183301)) (lf 1342130966965370923) (lf 51133264076821) (lf 1892535)) (node (node (lf 1220629) (lf 1695916) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 123709890977949) (lf 3227907)) (node (node (lf 1286173) (lf 2031811) (lf 1286173) (lf 1286173)) (lf 140200686117023) (lf 127558718357668) (lf 3408183)) (node (lf 8264866511433774596240) (lf 8560262138234951729288) (lf 132507057627309) (lf 3539301))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 7449468971) (lf 53332287332425) (lf 114852675792889672121417788)) (node (node (lf 10268876933) (lf 116560447045686) (lf 10268876933) (lf 10268876933)) (lf 1548349) (lf 9298167940976811344028) (lf 3162383)) (node (node (lf 2214846491) (lf 16107823216) (lf 2214846491) (lf 2214846491)) (lf 96718788228421268019740704) (lf 57731139051561) (lf 3473729)) (node (lf 55528088969221) (lf 5436448837) (lf 132507192090799) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 136903762026697) (lf 17114718399)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 139100906021037) (lf 106390194929471084095537184) (lf 3424537)) (node (node (lf 1318945) (lf 16913186940) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 132506789159081) (lf 3244363)) (node (lf 1368103) (lf 647239) (lf 132507192107217) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (lf 56628540153895) (lf 1827023) (lf 9445818464107210014928)) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (lf 132503030849709) (lf 136903761928345) (lf 70927023841345)) (node (node (lf 48930482233353) (lf 13087801408) (lf 48930482233353) (lf 48930482233353)) (lf 139101174472877) (lf 123709890896033) (lf 3244315)) (node (node (lf 53330676293663) (lf 16644833376) (lf 53330676293663) (lf 53330676293663)) (lf 97926090784102505085681668) (lf 7449976939) (lf 3211601))) (node (node (node (lf 4630585349) (lf 1597575) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678582280) (lf 132506252353681) (lf 13651140117477859147826)) (node (node (lf 11879587985) (lf 125355600674856) (lf 11879587985) (lf 11879587985)) (lf 3959840787) (lf 53332555767885) (lf 141304224686273)) (node (node (lf 50031738724379) (lf 14228676692) (lf 50031738724379) (lf 50031738724379)) (lf 34638576148511) (lf 64328745918501) (lf 3408169)) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (lf 44535120453641) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 188423) (lf 2031751) (lf 188423) (lf 188423)) (lf 97318390243469) (lf 102762974708232082422267924) (lf 8389615723)) (node (node (lf 46731190542357) (lf 15436447846) (lf 46731190542357) (lf 46731190542357)) (lf 31339772715033) (lf 139103322218709) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 125357748158536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356260921) (lf 13208364209916567371814) (lf 3359035)) (node (lf 2617548835) (lf 876621) (lf 8855504637150434525356) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 123709622509781) (lf 140754468700348)) (node (node (lf 7822122132367603810436) (lf 131953610063926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1423172670715281436) (lf 69825498701915) (lf 3326223)) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (lf 1153027620231151776) (lf 132506789404841) (lf 3227973)) (node (lf 125905692565667) (lf 7315497029) (lf 62129856946257) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469212167) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 1140957193) (lf 16644276252) (lf 1140957193) (lf 1140957193)) (lf 132503030833321) (lf 6376104027) (lf 70926889525345)) (node (node (lf 84628054252200188107210760) (lf 14362869824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100905906333) (lf 9445746397716005191888) (lf 3391773)) (node (node (lf 35736342732817) (lf 131956697071716) (lf 35736342732817) (lf 35736342732817)) (lf 117111478853765) (lf 7449960491) (lf 3391829))) (node (node (node (lf 78582687194285503361908741) (lf 1695879) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044928033423917192) (lf 6107603027) (lf 2089209)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 1343636) (lf 68725987057693) (lf 141303956119745)) (node (node (lf 10404369013426501148690) (lf 15033983072) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216672815) (lf 107598382910851810972958756) (lf 3195179)) (node (lf 106113677893777) (lf 99135754527527676485877768) (lf 139104127639781) (lf 3514795))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 119311307415701) (lf 8523833435)) (node (node (lf 86321931657363) (lf 17047060606) (lf 86321931657363) (lf 86321931657363)) (lf 94905178124558541550665754) (lf 139103322218653) (lf 3547567)) (node (node (lf 121506840682645) (lf 138551887888456) (lf 121506840682645) (lf 121506840682645)) (lf 35738356228129) (lf 62129454243941) (lf 3195197)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 69826572574823) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 123709622509769) (lf 69827243663455)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 12953559227) (lf 123710025162911) (lf 3195157)) (node (node (lf 10805829783) (lf 138552693194836) (lf 10805829783) (lf 10805829783)) (lf 1597507) (lf 132506789388489) (lf 3375433)) (node (lf 15369314469) (lf 14832738501) (lf 62129722499121) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 1409031) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 62127843385361) (lf 958547)) (node (node (lf 5435957257) (lf 100066832859176) (lf 5435957257) (lf 5435957257)) (lf 132504104607913) (lf 14832853147) (lf 141304359002361)) (node (node (lf 720660063086346376) (lf 131954281152576) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356244511) (lf 9445746396616225063072) (lf 3178785)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 8412670172895966150788) (lf 130857723322538) (lf 3539285))) (node (node (node (lf 10000375941) (lf 15033171975) (lf 10000375941) (lf 10000375941)) (lf 58827831861283) (lf 51132995624981) (lf 2089175)) (node (node (lf 10403094675) (lf 1409091) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947558) (lf 105180088500219139439820828) (lf 9482770504547611443392)) (node (node (lf 102815008776339) (lf 16107044931) (lf 102815008776339) (lf 102815008776339)) (lf 106115691372719) (lf 130307766132901) (lf 3178801)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 132507057823917) (lf 3424613))) (node (node (node (lf 22541129293829) (lf 105563317338136) (lf 22541129293829) (lf 22541129293829)) (lf 3288719403) (lf 118761551593620) (lf 114852675792889672658419804)) (node (node (lf 14295408787) (lf 13087719478) (lf 14295408787) (lf 14295408787)) (lf 104466222637210) (lf 139103053652125) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 15033172047) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 96718788228421268288241712) (lf 57731273269289) (lf 3375425)) (node (lf 93469629776035) (lf 1925339) (lf 69826438291503) (lf 3375473))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 123709622493385) (lf 14093889002893577273406)) (node (node (lf 118207768879251) (lf 14362820666) (lf 118207768879251) (lf 118207768879251)) (lf 12685107357) (lf 53332690051153) (lf 3326231)) (node (node (lf 12819095707) (lf 15436791910) (lf 12819095707) (lf 12819095707)) (lf 811075) (lf 128108474212521) (lf 3539273)) (node (lf 125905692565637) (lf 14832738445) (lf 111225898279995991730552880) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128457) (lf 132506252353741) (lf 1007667)) (node (node (lf 10805715085) (lf 11274936360) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 68725987057755) (lf 141304224751857)) (node (node (lf 972865490711117960) (lf 13422362691) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956087) (lf 6913024035) (lf 3227943)) (node (node (lf 88521357631641) (lf 138554572243056) (lf 88521357631641) (lf 88521357631641)) (lf 127008023060679) (lf 68726792478821) (lf 3211615))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 51132995510293) (lf 1761463)) (node (node (lf 15944596496403) (lf 14228488276) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579116744491030) (lf 139103053766869) (lf 3252619)) (node (node (lf 51129505521691) (lf 16913031292) (lf 51129505521691) (lf 51129505521691)) (lf 105015911309487) (lf 129757741613220) (lf 3424567)) (node (lf 8265006124671624773784) (lf 8560262142083443769480) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 40133852274697) (lf 10201194520) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 53332287332377) (lf 114852565098911132447113276)) (node (node (lf 14295441557) (lf 14362787894) (lf 14295441557) (lf 14295441557)) (lf 35738222026781) (lf 9298167940976811278492) (lf 3211535)) (node (node (lf 2214846487) (lf 2031695) (lf 2214846487) (lf 2214846487)) (lf 96718788228420168508112928) (lf 62129453998121) (lf 3506497)) (node (lf 1315073083908046852) (lf 6241787981) (lf 132507192058031) (lf 3482023))) (node (node (node (lf 95118293049477) (lf 109961632350236) (lf 95118293049477) (lf 95118293049477)) (lf 11216124826914795094032) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 18143619768341) (lf 16644522042) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021021) (lf 106390194929471084095471648) (lf 3473689)) (node (node (lf 18144022470681) (lf 17047404670) (lf 18144022470681) (lf 18144022470681)) (lf 46734412161093) (lf 136904835670185) (lf 3260747)) (node (lf 30239321546787) (lf 778319) (lf 132507192107185) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1762215c3ff09d50e1e1b8838680cf01140334065808a01921cec04b07390e6e025839a88370fec20d40f3808e03ca078c04701e10e4e3558aac80eb0de41c9404d809a01d2038c04d00e101ce02680728807100c2154429880610a2133c403085903ee02780fa83ab099c0ea421380a2084a1cac3790729101e20384f289e3101c27843a386f60e8a204c4090bc50e861bd83a0957b013455e4115809a045256cc5cf15af14642a346e38dc60212531c0f1001e298c37849fb89d60f2c4fd879e8d771aec0074ad5840e0892513c5f10bf2172c13d89fc8e9b1d8c3a647478ffe1d1a053c0a7144d0a1e14a828701191f3e12082d48ef70f2c2ec877b0fda1f3a363c23b07961b1c39a4ad3825a002411d43f787ea0fdc1284ad194b6196a567c2fb159b090c16a45418b6e1502565c6750cae17242cc860c959310e42204717810a1b743f58716958f022404383428fa3191432d46e38fa21b8a562c6450ced2b0e5618ac4872f0de41cb44398c4210e42984ac58c1e18441fa859307b106ae0d581b7079d0cde19c833701192b0e1bc837b076d138e20484030c1d137630e8440879f138c1e784dc94d301ac53441d78482075a14cc29900da08c2560c7f50cad06a632286850ced01f603e81a902b51d9e3f38766957f03b408646d38fce1b4a08ac0a1006204540384abd814200c408a807295770fdc0414a158af6285255cc4af0cb51e0e3c183ca94ab186452a4ab785ea0ac255ac10f07220d7a559c7ab0a052ac6243857f00de0ef2557c62b09521112556c579155712043214aa98c3a1112553c0ef01da1afa552c2dd05552a061c08a8095470c241554aa18c4a111252dca5b08892a7e1008548953b0a44142808c8e6f1cdc0424a2d831a140a3dcca2d0f71233e4678a9b86020aaa3cec4630f392a6631487038b42196237ec7e90df91b3e36787028dbf1b7c0424a9781c60ab2395c75b0e7e29c2364c6c90e552a5604287850fd61b72394c7e90e512a4e0f782aa952307d41584a8f818e1e724f9c9f30a052a3614f8315040e29c45018226951708a41ae89bd937a1ca2544c4150a052a1e16f8a868efb1df41e54a8783160d62542c19704f20b24031822902221cac3ef86fe95071ed43934a818a3214aa53fc3810ab214d253ec45f032e042a53dc4ab14ed29e62988621088d29de22e838108851e760c6879c94eb11843cec06302211dfe3ce86c187961b043bf4a7381020952192c203064a0ada380c7af0e010e464de86fc83e30e440f8822f0a7614f41f88035072529c610382b694df0224148834306d527a630f89e894db081c2ab822494d70c7c345835694d307c41174a67860a199a1c8c1f1072214f2532c31f06ad1de64df87ee85130a6c144808c8d731ae43bc83ca94c71fb435d49ab8c8a19620e2c31f0b9e15544d541bf837e021c0e24093812a024c1ae4a618ca20b3252fc61f0ced297613682650461296e3fa87918fd21e420e0c16f0381296619482b894af1a945104a558c3e196a529c77b07951c4617a82d68d971b2c3884a5183fa075a527c3291239293606d84d508a9292e37b83cb0d8f1b1c3c1433586660cd2524c2ff0ccd28fe2bf8a3e948f27943f74a4586760cf404641d1846207441194a438d1e12a42814a418482093a51fc4870c851436029850c947b0c2c0f282b0947707d42e0853a94730794519470f8fe61c3a0ddc5990c1505ce287851702e606ea51bc1eb051e08ca51ac3f107de198a519c30b055528c62428a12945f187432d450d8c6218cc1d141c18a1a0702516c7df0fed28ae1c6853c94530de41bd83bc866b0cd40464a2784c605c404647138d9e1c4a512c7d90f6b1fcc3da4a2383c60aaa510c5bb0cc9287e1df83bd07d60e5a382c7ed0e09287618282ac93e30344156478f93e21e3a50dc28b03d608aa50cc5c10cc9285e378872f8fda1cba50ac69f0c85249e493801e94271a8432148f18d46190a3dbc7e90f6d2076478881d003d28464c88a0f8c6625d2506c57703de08ba505c2970c1d27a64f48356941315d43214a078ffa0d6a502c9e50f4d280e4df87249403037c15649ff865219da39dc73b0ffe1be24fec08507961b7c4fdc7ed0ef51326264845493f311e44fa49f789aa199a4fac4c708a927ce3af87ad8f5e1eb23f8c4fd0fe227c63f987a893df271c3ec49ed93ca1f5a4f5c0d7055927a63fe867493b70d743fec9db0ff91f0e3f487c28e8b1b3c3a249e78956064427e49e58ffe1ff24f1c2c906b927863e187e91005277e0c5835e93bb200c39fc7e90e7d276e3ff87568fc7189c32d87e30ffe1fba4ecc4b30cb51b4604280670dba1fac36849d781c60ac24eac07d04a9274e3b686e7810a1b1c37341d583aa084a4e8c5b703ea14ea4e7c0bd05591e5636587949397065c4e549cd93920d624e5c3590cb627263ac89c78fe61fc24dcc9b90cc927163d987bf8ffe1efa4e1c30b117527063ab89bf8ffe1cea4dec7e90eb51afe00780850d761fb436f46bd801e1afc35e49bb8fbe1ee24dcc5bb11751d863678760936f1fcc3c749b5817a0ac24d9c00f07961af43f3877c9363109c14c860e935f04d416d47378dba1fac39b49ad860206c60f582aa834706c40d1808c87ab0f5400f49ab840e0b0c2a3844b8c460ada221c4430c2e112a256c411095a140a4d4c38d08a5) (ReplayFast.packedGroup 6 0x21e447a88550316031c18586670d421a5c34f88f9120623f4255845f063e09e41ae87570eb21d6c3af89bf136e1bf43d689210c322a82010c83110720a7c18a882f10b2202c426830b015a0b7c01086670d2e1a7c438886b0ca209e45358757137e1d1c4f284f3056e0b3c33b816b016607fc531482f905e24d24a0c0ad061624ae0f982aa905f1a7c3508315053e20e4417892a927f003c399823a926b241c418c935106124f600d801d0ee524d64288839124a1a8434f8935116524e631888c6926b0c5449a8757137e20aa49ac8c3119224c60cb827906b920ae18a829f105524961868666921307644da48f393ca19d2418c2b51061220e351845b058e210c239890e880b29c45018222824b0ca414f82c7121213ca056c839024a24c422d840510de215443088591016217c426829f062a0c2c16f86670d421a5c34f8a3910ca21c443587df09560644328827914d602b43ab87590ebe0ab44df87470e1e26dc3d680bd056e0b3c0a484430a06080c0ff8123012200a435f440588b6220c20288911202031c16f818b062a0d643ad86fd14ea25f4239894e880b249443c80c70616199c350869f11f223f451981d9080a23cc23988f6924b116c18a89070d421a7c4928887111a0c2c0cb827906ba1d6c15686fd017a29d4442847310fd249618a829f03162a1c3ab87590eb61d7c4df89b70dfa1eb449049078616199a441c8f5124a25444b78883053e0c5418582df03162a1c33387570ebe1a8434b869f137e1d1c4f287ad12ca25c44b584ad0ca2298415b82cf0cea09742c781ff024e1b1a092c839120e0494498c86d11fe223c14f8315150e1d5c497c9bf125b29c4416c97b0f3b18ec4cc412590721e744378855109a0a7c18a830b05be199c34b869f10e221ac328827914d61d5c4df874713ca13cc15b82cf059a19d410181ff024a048c2c7823b142e03c23cec839105a21e448080c703160c2c33386a10d2e1a7c47c890311fa117c255831f04f20d743ab87590eb61d7c4df87bf136e1bf43d681c508861e74088850311f60df44798055081623dc1cf83b8905b20e414f8315105a224418586670d421a7c495c887111a065c13c835d0eae26fc53886311115249e00e801b0f3520b618a829f107220b2491c97d0c76266a490c0c70222042c02c805d124212ac281844307f60dc44844921925a255c484c85b056d241e47a886112da220c14f8315150e1d5c4df88ef94e2235e318896890b7080c42d489b91de206448048319062226a45cc01d00361f7244fc6a30d42244244dc8cb119a206445a487d8f1a1e9c221850306fa102c1e0485b83fe28a2425c329053e044437c89bf109329c431889149087031c35186a10d3e24244888917095606343ce8415107f1bf4559439d87fa274c1ce4831916220e4418483b8c66230241cc2c3058a213a40dc81b10e920c643a889510a2232c459882f853e0c54416ca870eae26fc415ca71104f18c4412c63312ed208e06384ab0a06110c1fd83711451208629e853b07e30fc403a481b85be22ca40cc305102b1a8c3334811913e226435f480d85f627523aac36f0eaa1afa3ffc13305ad1fce22c863b07411fb645385a1115503d607a813701751fae24b82da8fd300ec041440588c6296214cc4050531007e421801e8fcf20e43f347e590921f923efc80d0fbd1f7642387dc8f97206c3e547c990421f223e2c831124d1ebe41a87c48f4720fc3d7479b90221e8a3ccc83b0f351e0642587988eeb20543c0477390321dd23b5c82b0ee50f6641783d88eab20b43b5404380861d521bdc05306f50dbe412836e83ab01440ea43a3880a0e8a1d0c40507410e761fe839c87370ff41cd439d86e60e721cdc37307350f6641383d8803b00741ec4015802a0f6200dc01b07b1007e49c801e8fcf24bc00f47e5927e007a3efc85b003d1f7649e801e8f97235c00f47c9920e007a3e2c92b003d1ebe49a801e8f4721f400f479b9262007a3ccc941003d1e0644d801e8eeb22e400f47739242007a3b5c923003d1d56411801e87a70f4c00f437b86f6007a1b7c36f003d0f361e6801e86f30de400f46c58eaa1b123a9c7550ea51cd63aa87348e471d54391470b8eaa1c2a37bc7550ded1b6e3aa86da8dab1d5436a43cb8f460f2a042c7a30109003e3d1800e8ec71f9c3cc471f8fce1c7a379c7e70de51d3e3f3876a8e931fb452946bb8fda1aea396c7ed0e9d1bbe3f686ee8db31fb436c46cd8fd61b320b6c76302d900be3b1802e8e371d8c39647198fd21dca313c7f30c4d1b963f986e48dc31fcc37040b58fe602d238ac7f30e911b763d786dc813b1f7c04e46ed8fbe1f72375c7df0f891ba63ef877489271ffc24946278fca189a2c8c7cb0b211b963e4859089271e6c24943cb8f020f2a0e7c71b039d1b8638c81ce82db1c540b640b58dda02d204ec6e901391b76375809c810b1b9404246cd8dba0212361c6e1010900be366802e801f1b0c00746c58d8a003a271c4e3158529662af8a849453011c55341f1802a07c250fc08714dd28363168a788ef710043bd46d188ba2a3a30bc2c31519178e5148a1e8bb3011436844398c2e10e2286c62d14fd0a661bd850c838315f414c40a981520702279c29f14b113ae0378a0c841b0124106420980920822105c049041510761fd841c87130dc41c4442d8802)) (q (ReplayFast.packedGroup 6 0x2c1e181830110e92c160b282ce9607221c06a80e10fcd169625885a50cad026613d80990bf12c061ba837108812bae28e8aea95ff25c455689fc86730db419c836695fb0adc42d82b895f70e6c2a44af98ade01d257bc05903ba08a257ac05d041a089a193c32705712a165278a850b461d222cdc5a30b3614a43c186c5086203042234af3854e1af254aca9508352bc60cb83588cc716d4331418980ba0624088495d8b7617144ae45bf8b6a16fc4aec95d003a005400d801e95a716ec5694aef919216d44624aed86620cbc36f4aeb83b614b240ec0d501c22072574c1d904452b9e16f819106b100961118025044d2b9606a80e10fbd173635d86bd0dbe17343be4ae3893a13f2570c047008a043a56fc3fb080217da56ec3df07ba110a56dc30b061a21d2569c5c1131d2b0e1fd83ff0a012ace538882e955b0dd41b88446954f060c18b83588f3f1aec3cf842a8ecb1944550832d0215124e0c1816b02150f96217849d09ce124a196c65102d60cb21c4c6cd0dbe1d9435d8431088a111c1f28388954305840b18676833b1c5c0ce4a8f88020ffc3394a8d8ca213a4196432b8ca20cac2e88674950b293c29a83830e91000e0018a7f915a29e631988a28e7713cc39d8a7c94df0384531c1f30565296616e82df05560ab444a8873007a035451c877489e30c6448b4003800613c4475863513450ce619c828894a7224418488cc92470b7416f82ab055a233444881f303ca03543f244f18006248c2784a4f8b36146c2964a27885e127422248318b96166c2f9432d865a19da278c69909e2199a34cc30b119513c647488311232232c3548699060a0ab4155803d14721f7405b89610cd216cc2e28249113e0d8c24c83390c7e13c2418c831133a232c18585bb0cd120c647488cb04f221b416488ff1062223c16f8a2693db27b42f94a278c7218f44d289051331289631a88dc942f0c6454349db86da0d9c19c8a9c93ab18d4458474388c21d0a493c015124d26d631789a18c6a23b24b8c047008a04324abc75713ca19e249ec32106461b0a35cc41d0d721e12368c0c709561b4437d89b714ed248e49180030c6a24f24a8c8bb10fe28e406a876a9283065c0c58886927b199c18588b091b7236c00e801500361f2a491c0030d3e248c31a88e69247000c491863511a124d64db844292471a8c00189230c6a234a498ca250be524be22f80c709561112491c6970d42240c13c82c90c6218d447288e111da065c18c89db122d158e2b1853a92430b7415649178ca223f2485c1f51465241e24e84a70f05241632883190ffb0d5c3fe88fc920718d442949019466214247ec5cf0ce9000e0018021134520de1038553106d23d638c87da9137081c41bc5190a911d0e2ae8381141902c6318899a8007000c058889b11fd02c600180b112321d0c19489a50d3220da3a1c9190e8620da45cc5bb0cd520de41b88ca913f005445c4883810a1b8c3998709047604b4169474392da1d0c436487d89ce13a44fe484b80ba0654088482380c6157c114474392320c1433488cb12321a644d286a7133a1aa44c382c712be211449d829f0b3217044c8884b125e0634063829f058e194447d845f0df21e343d387430222042c0ed81dd00ba208a425c8cb1062223a424c2c70222042c02e8a288e871f5c3d9878d0e4a156c316829f058e194447d845f0e8614d4296873f0706188440184450cee127427484f7144d02c600180b111e9210e45e88c90b72207e00a893c8e870b1c2ad853506e20e14092805d04f608a2176c431088902c640c88b5120e02c43518697149d02c648386a3121a0b1c351889f0d2e1a7c482890b08be247448b865105da212c421829f058e194447d890b120a207c424865108be0a7c39e87430e7e240438a870110061c24167867702d21244058484b853e0b1c32888fb1216207c0c68185032a1b8c04287090e662124328873d0e7e1c5440182cf14c219dc33a84910b1e2b4a176c29f058e1a8c34b891d0d3e245c32888fb113e117c4858905103e23f448182ed1087210c06388830956212c02a805900ba04944df873f10fa200c2b486750b9e2452481c29f058e194447d845f1216241440f8751109224063a1873f0f5a200c33b867509d2139c2e586e30d821064253850291fb06340c2819505da1cb436f48fb8406174415b89dd0ce923d640c8856906f0c1c33340038006232c00189a3128220c651c830b055a0f1607080d50fb9000e0018901078a2332417c6510cea0b4c12e882b8b1e02143e9842c878b0c5414f886f10720f144488a870eae26fc5388922878b0c241e28309055a03543f2830f83ca0aaa010c63312f9000e41c883100420c3c00188550cce1a8434b869f11f2240c47e8197063e09e41ae8757137e1efc0e2863111f5000e1878003078a0c3c51c82210fbd000e18788390006199a1e2c07f01c2056a110c0d50559000e34f86970d4220ac18a873d0e8226fc39f8715136e1b243ab8803105e000c4c589311341000e18a86510cea19dc001819706ba09e40e4c63312f102c609680b101da042a001c4010ca20c5441b898504f217442e5835d0306064c36680850dc61d9439987a108560a7c1e2848f09220b4c11d800303fe0724110822300c6041c081855b0712110a417c965126225aa056c41113f9008641888390042) (q (ReplayFast.packedGroup 6 0x2e9e18488c0972b0bdc15647f18f32035444443b385f20b5a0e0c1ed0565022e5d68bd30c660724487857f0c5e190c24086310c6a0a5c3f881e3174e08c40e083b30c1e18442c98409011609bc5ca4ba79786084c212808b04d62e561b58365060606f23f8c2970afe190c240847d0c6218d45ca8ba7046601ac5df434f869e1fc2568c62b15a12f4e3198bad17752f462d08bcd0f761edc3ca87f517351ee62d087b91799247622a845301ae0de2467c8cf03d620ea476c91d058a23b25e7c30304412f3631485a117912f2e57686df09d219da5e4c5190a9e14b25e3c231178b07441094a3390a228cc43748cf919e2ef63198862977318ac58c49b586120aca467c62f177226d416288cf12392ee65d686330afe09c4119806b045a2e9c5de8bc1177218c431a864308fa12045df4bc38c22183c136859308112f06319890e977b18cc48786310c6a15fc138823300d608b40fe8ba7177a11f42408641177f0aac157830301ce0064109808b04d606f41b54bbd8c6615fc32184e311e21a045da853d0a7628ac1be859912e625f44b182af0c8a02f41fe4bb58c861a044788a110c662ed25ddc90f17731ab44bc4bb5976a1fbc3df8ad9104d0afe14f8329057d2ede478890e976b25f415586290b420b744d54bb388b62ecc271890e9767218c4b1845f12e52ec631988de975f1b644584bad8c6a18cc46f82c510c52eae38589aa975315fc0378232974f15fc03682328ca71b8c38489fd025a194c1674ba58c7e25ea0bac19705922e7a07dc17501f52e8e14f82e114e21de432d48f3809a0472018c119006204721a6c6450b9e26ac45987ef069a23ca051c22d014608ba55cc4af0fe1249e3228ab89103220449349058d1624125d0c2c514d516e64b085b90b56227a5cfc06308c604425cec1e905550e3e1c7845697372aa432b4b998612275a5bec6470b3e1962589c4470c4214aa250c4a109ce13f228dc51b162512962528b7c972f096c12c8546972715844e841af835e2e4a5cac29704592e4e0d0808c972329c410386230a8d2e3e30e865e971b05f40884265948e19d203ac07507a209920eac1d504992cd60cb869306bd29963438a649657153c5c04a2f806601ca3dcc7b913551afe4e389b709521a4c5178b2a89c71abc32140a1840607fc35f403589021aac21083b7077e00d403880a101462cd428a849509c5281633b8a0509f92e2e2cf81db136527b64f686749713030406486ba970f128c4fe48f58bf223d41d84b8581c6132218ec31d06360b1c3a2871b044a089c0ee81db04ee28a436f8b8396820aea5c0c8fd0b9e27b25bfc9e511f92df6324865a96f709dc0cc835e96f31aac2b686428ce30c7c16186710b9e09e44f4483f907e04425bbc52b0c36195a5bac321064627f22cec59d0c8e19625b9c5d116e3172c4fe47f18fe2196a0d4c9e503512dbe1ac8391021d04161d4810508851ba637483b096db271c4d54ad98a9e2b625b5c0df03ea0aba5b4c9ab063e27325b3c5ed015a193433a4b6583d628ca2fac35d169217d23c7c78f08812d863268b6096c70c8413a835c96c3193c4fe4b5f81b20ab2056c41901590fae310853284cb15b429c83eb0c22181c132840896bb15b42da85390a7628d4020807496b70b745acc1d90555278e0cb89e296af18c42c04b5584f229aa395c1ef0a7519c613c831f0e5629aa280c2c9032e09e403184150abe044437f86fd0dda1d6c3d585f706ba19c428045458d1615125a9c305152515162aa82790b9e15125a8c1ef055d23fe26386a10ccd208e1648279104507de5a688fe83cf079c0fb83d4969f03a427287f2969b18cc47b4b4b863a061c1ac481d85c220725a4c6ed0eb9296e31580c70966296c58c4af183de14f24e9c68d15e11b660f582f505551516103831f06ba151c375875c82cf051c0a4816700f61b6436f42058a8e151410289d2968f18d447549d393a60e6a5a2c03f0729031602c80c502212d0e30f867496830a8415186ba93df037c55b48b3935627bc2f948798dfa1eaa40ec2dd05ca22cc43c82ab03ca20741564b3f8d5a2cda59ec9bb0fee196259dc65913de17c259cc62b018e12cc5928b18966f0a4c180836c8a8307d42a04b358d561084240851696670b3c059870b859a0b3c2c5812d0e161e0a53ac2c9018e062c53a4b238c5610bc2518b230cb52aae2b98aaa963f0c0458f4b3183ea07e40f48b2f90ea08843b94b21911603845904b2d90ee03843e54adf8612035415843fd8c56117c2548b250cad0ebe1fd83fd15be23d41d746e98dd21e4a4efc27913bd290e22f8419032a290a091c12302fe051a595c45f155d272e31584a913952ca614f832914e2277448b4b27938e196a592c7f50f22110a591c7f50f221102590c88b01aa1e8a58fc36706da0a44522431782be05ac27e415d862e05741ac4b1d81c203543e242a7854e10c43134b1b84be096c1114b198c960b8c4ec415d82ba0b3a58bc25b0ef52c5628d852a864b0a7c1924327853e03bc1934b138efa147435e4b1184e60c841ab4b0f8efa1d3c1cd472f8e5e1b7a54dc1f5153528363da89b7070a07745064af395e60b323e6c29f14e10a0639c82808b5316a41e587cc961b10bc22045d58baa19d2585c27703260d7a584c88d061223223bfc8870612230a0c2c18501de043a25bc77f096d) (ReplayFast.packedGroup 6 0x255419b40a792aa029a522c95514890a1e4aa828685132554144433592aa0cd2046c9550119068e4aa81a28277054c0ad8497027512de2d384b693ef0bfc4fb403f88a600fc22a4b45897e134407a4a3588a6115451a8b44846302940558230935311a44d44bed8af2190a5f5c55b0a592a0e541853097d311844a64be78d3e22325f2c96d111e13544d145f78bee0d725f0c6a305e619922ecc0270bb11c7638f893c83bf07b45f0400f801e1c740ef448386122d7a026c48300992f8e138825487bf0f7c4fe42c1840e2b6207dc0fb0581281e503891697c303741594b49848a0ac22fbcb490bed2f7e17c82ac97bb07d455b4bdb83321b9a5ecc20705792f5e0f582b2972b0a7c5ca496184ee0d6a4aac9610c6625525eaca6517a727244d54b7f8d422dfa498c93117912f462ad862903ba0e145d14bc780c611841c082270e4e26dc3da8a5897870bec18742118f0e106a0ebc21103ad15a64c8899d0b42268a1dcc3c1077215a40294bbf8bca2eb42ac88a6976f17142d9801c976b07945cc4bb397662ed44c68555131d2ed62a9855b132d2ece45388ab0a9e22a25d6cbad0ab6157c4a34bad931e15744a54ba38b4214d25cdc66507ea199a34ec9a5130e1a744ce4b9586520ada506c0c914190bb606082ec96e30aac15680e116e222c2498c5cf12612dfe267866696fb12a42214b73810a1f4a4e5c9b7138e272a214c57d08512be629f853b07de2be25b8c0d503ca1f2a5b4c13505ad2d9e2ca82d496c71b8c37a80f2932b265418f88e28353274c0d4875696a7191456989ab0cb6169c24f89fc8e2f03645ca419b8e2e066a595ca830a191f0e28c82070aa615243e387c30e8a200c591ca5f14e1075e0f081d6863b081c031831d1213081c03187450e3629c415e8a6d044e0a840ee827704e628a2223c62d0f2e1ef422389090a61165e12185ad0bb6165a587c4850af5166e1fd859a955b0dcc587454585861512280c4630a0122ce1b988b28b371a245b345278a4e166a1c4caad07112c3e1ff8b0e8b9b10042e64afd858e2bf2589c62d17a10d36341834c950b18b4542431585860c5252cc62d1625272e3158b9a936310045b940ad87f602b24d3c68716d1028602480a08a031a5428046938d26272a39dc2c50e751d56021875490fb0ffc43e48b387fe26c21d5c683116504161d581048d7f18ac35f492394b2248a408c813102107c64d381f08f731a0c3dc43618d060d82338c68b0ce12c2e3458b62806b15e401a4aef8c922c8a2d2c62b0b492b961648b0a95a718a45be49158aa224521f2c64f07c913c634584f092470b84491439d80960e72421c89f1085257631a8ba4917b0364572489f8b6625722dfc5af0b7d207e5698aee8fd322f440f40f592c2227a069c0d301e90e8e1f987e880a7014c1d143a180a60e8258ec69f144101d60fc80750a712c662f18a8181ba07b41574a2b8ae628aa534c24305b5299e1c68456815301bc08f83bf0152046a52ec5b30cc90c5632583151745296e1c8810a948707ec158457b8af61aac3214a2f8eb60d724efc2c913bd287628c85510a59284e31e899881f718fc07d49b189ce2c3a4d3c57714d11ba63e18803122d028e0518073045d17f63748440889f0c4c5bf43f18aea28240f78b510bfa14f429d844f07e1262e15785fd807e14f22c9c63111c9142e31a821287db271c32f43d185f604cc0ac436b8c6221a2109c633131500ce01986350c66262c43140338af618bc04586ad052e190c31886350066084c304860f07da10a4044850a84270dac30883d1011209b410943d188120f44214850b814a2f1a1b5c5930bfa10245e1808904272974517822c80670a5c109822d046200cc03980891362109c20485930c21084e14b8bc30a16109c1b5826b0426004c03981d09317243c16288de923723841628910922b18b45404913826602ea486c45708aa0fbc1ca48f181aa0aba476c6d9119119860ec82ae8cbb1984309865c8777102c02a83ba81f702e407d48cf8642175c33a464196ca2142271c48114250d8632285a11655022e0458bbc860b0c24428408b8c6a022c319857f06c21a04321847d090218bc182868912e50c1634085e5131623b434789a714ce0c145b28a1d16a61994155803d07ea078c5e9878086c30d84256c6330c5e25fa1b0c63311be19045d6808b0c66233c2bf84ad09c623c44b1847d0c8628ac1558361045a07f45da48f183d607b40f188f1117e27ac3b948f18c660b740f781d9104e1ee44ba44e38afe2434318891509c607640f181ed03de1f2448989eb05ba1ee2271c5cf14560aac48982dd0a9e22ca256c641175a18cc487857f175a18cc2198bb30116138c2568972916b1b6446144ad925220cc4a988b5110a12b45a686d9118112b60c684a90c5619141948b1914b628143f787f9085e13a44f287ad065619d452184ad16e122d618182210382288c3d741c181c20702320c08b175a17942bf8641123622d44788481163922d648d8b6511692c762bf86a314ce0c144788a1d16a60aac332847d03c607ac1fa8b1d177e171a48dc91b135a2332320c6330c8225f2271c48109c519062bf8bad0c66022c5db84330bca18cc2408641121e299c1828a1d16a60aac332803d03c607ac1fa87af17a7171c1108bbf87ae136a459c6290b4222ca3dcc6290f71)))) (q (q (ReplayFast.packedGroup 6 0x2b9c61b835d06b207dc465827104f20b744ce85bb0732300431d899900b6067a1ccc1e51481067e28c855316461f0c3d387b3073613fc3a78789083a0e0c1f0852a80f325ec35d896d063e211449d80790eae1d7c4df87ad13ce027627284e907321e7203cc97b0d7625b418f8191108a24ec4af8c3706ba01e427284e918161e743a782070aa614641cc873d0e8229ec3758afa80f309e413984ab063e06444f38a050f4e1ea430e864d0c9e279459189b70cf211041c1877a80af1aec0c3895d1872311418f896d0956064462789a30a8e1d5c4f289bf0eba211449d895f01fa25ec0cf863b13322c8c5388bd909ce13a427c861f054619d446780f10ba61bc437a86f70f062d04371807904ee015c04e419f8d76061c4ae8c39188a0c7c4b684ab0322313c4d185470eb226dc465830b03ea2a4405e819f0885151e0c88ae706ba0d640fb88cb04f20b745ee81f50b82267460b80dd15f1067e1be8c14830f223c4bd88ad01b2311418f86bb08ea257407e8c3912da2ff40c389a30c8a12a43158769033e1cb4562428785c207dc4658ab71786151a0cfc9a3108e036440089c70cb6195c46582e10b3215a40fb80cf17861f740f9807f04aa067c143476981b231440fb82e1062a1f444cc87fb0ec22d54465418792ba30e46228bfd01b211d407e8c4d030e1cb631d805a8baf28f42a3c1f30fb9016e27484e709ca07e44c8896d108a24ec18f8999040e154c28c805b07321cf43a087b50dd6151c2a485d318a614b429883e715590e6628c8553040e29c45ec82a301d203c422c86f107322d042a489c51839061e0fc899112ba30e44b68bfd108a24ec4af80d90d761e7432a831f040e154c28c8b230f861d5c3d98c5507361da43b6872d183a2d0453887410e7e1bac40185470cee175c328818705d60d6260ec1dd1839315618f805b80b6314e0ec82b098a3036406781e9056131365fe80d9186530d60f987a297b7025c28140cf819e30d20b7c4bf02dd11d623a847f08da25ea23acbdb189a11d44b949c193822e52626cbdb130d30de13b818f06b92f6e5ed891908ea243a5edcbdb115a11d44514bdb986e2574626847517b6221446f831f0586258c0c8868d095625f4627c62b139b0b944e64bdb88ea2f6c16188de97b7121c23a845b17b6307c18f88de983f307c46f496b83220d741ac827905ba22fc58e896a983f064407e8c1f0eae1d6c3af89bf12521ca43d68c47128a1a34561863112ee155c0124c1f83221a341ac82dd055a034406e8c1e97b711d44424187830e2f6a626c68d186e257461c8c4b12da23a44d1888f09560c7c31582e5032227364e687d09897232c18582ad14723002624c1f50555137626e8674988f011c02482bc988b25744744c4386122a5a5aacbdd172607dc4ce82e116a90e561868a96807700ec1ca477f81b21dfc1564c418c62260a61bcc3708ea30fe06c8ba7055930f62da869f0cc930ee4568c3992320b0c4744c3781b22ff41564c3581ee244a35dc68d123114de32285a513610a864cc8557129905ae29b8664804b1efc4df831f040e29c45918bd917220a84151816b0bae03c437886f5004a1aea3b5c5b3003600543b54c238b6622c260ec3850a612c8e4df89e5164523461858a9080c30c7c18c88d080b7155c346895f127621144b6899111d207e41c085190a621ecc3de89bf0f7e279438d8a71172229b415082a314be175c02d8061183907e6611896c804b1b8c13b802483d307e40f487dc98672a444654ae9840e0d743ad872915d20ac2020c90d0082115a618c771075930be037806901be0abc0f7890c809f037c08d82af1502013c0f1837908ad07860fe81e0985b25dc482897898571e54403490584f224123f3c1e50fcd24f617a88cc833f04c40cf435f9622303c1ac893d06bd2b8e1c6856f076d0a3606c888e85070be4155422b89ce2b8a0f0c1e104560a0c146808c98530abc0f588ca984f1a3433a88cf0ba621f2337c61b0cde151a612c30b11812ffe1728bff111d308e3168990984328e44654c1f8f5e28e44604c1d8d7613a436f4c1b86ae0d6413b819a98330d2c27e419f833e054a60bc6690cce16d435b4c158b8214fa09dc13b02ee054a55cc19105ca2ae2609c7af03e62302608c6750c8a25f2397c72f047524f613b893c981f06040c786c294f712ac4db8a7b180e030c0658c0d83b61af2605c6c3127a09cc1ae4c098cce19a42dd86b6980f0e043da89b7159229da602c18709f9300e17a88ca9803034406e87dc97ff03644904bfd8612232a599c1e303da1f72582cb0516652fee15781ed121916f651182ad0b7a0aaa5fcc015003a2fe22dec03d0fb90fa646585bd0b5a03d20b3c0f7023500a61f4802902cd2fe600d87de86370c6c13a835697ef005400d801d0f312fd617e86648b87131407a45b18a7e170c2d880f50972114a5f8c96308ba251206dc49b095e115406d888e8d231a444ce44d78986135c07a41c38b5e14fa0b7c4d117e105660aa815902de027c0e14bf3802a006c00e87ae97e3006c00a801d0fcd2a26205860c8d2b1a545444bef9372253a5dbc58b0b5129465288226913b2edc44e855111512ede2ae8553129125564aa8bb6835f25540d749db92aa276a58fc955163d0ce64aa8338802b255400a401b92aa006a54ec955153900764aa801c866f) (q (ReplayFast.packedGroup 6 0x121c51f829915020efc2f186010e5500b602b8167015e0b7433780fd069e0c7c3198bf1004212a4315802d068e06445d3888483231a34322862b05ba12a43e887ef13ca19d43fc87ad0ff61d8427484e712a624a4419821503220a32016c62b063e034c0164167815e19bc02b895d12321aec16e81df08b6117447489a312f6253418f84a90c5601bc3e881670fde1fec46589e50ec20c24562888f09f6034c1ad8271046615342b585770afa26644ce85690699077e35d8215134612a431582dd0fa21fe43d685d70fea1e4458086450fde279454787fb0ec223a418f8ac50cea139c46581df03220d6c281825b108a016a0efc309111d075611787f4815f077c0ea402d8d1a12a431587d10ff21eb42eb87f50f222c0418f86450fde279433a811b0ff61d844df8c4714ca066412d80af0dbe18945a08aaf005a1102117c7b70f220fac22041d58cde015c4ae891911d21aec18f826709560644377845d12f6268c4a686450c560b94037892711961fbc3fd81eb13ca1d8438982b306b602f460082710292074411780770ad60752377c31f032212ac10a895f127621144d186450c560b9455c892709ce13a426ec7ef0ff61fe44f287610f5a19d4146c4dd06b5099e465823183d60a3415940ab84ce02240558bc5046119be33784750cf318cc612466f88ea077e02b8a2313e2077c30ec6330f5d059e59982a902cd08be31d822f133215f447e899c815f0adc05782b88baf13a4602453586ba1376281825b00b506660cc835d0136140a23ac0570803232c18580f19446033660082ac815f046c05784450c3a17a433a86f504be1b8a057c11b015e03c437886f50dde1b8c066825f005a137208dc40107fe19e207bc0d101ee046c03787f280af257423a805711c2229429a80df0bae261c318898311862dac4c089890c52244434382ad08aa0bd424d831511f118563148687058609e42d08bd48a6b015c48888a512ba23844b285350bae31044c4862b0d0e230c30a84b3062a23e417a82ad0556034406e87e68c2b1dfc44345d78a6a015c48886150d16175c461461580ae14d448888a512ba238446185d7038a31022ebc30b163a26120e2c2c3063e19bc0e2453580ae261a067c71b0049015e02b80cf121d010602082ae8a5f14bc30a8534819f18cc02b891880cb2d3c33b405780ae29e4032405780ca257402b82c31761015e2eb80650d1a257402b8bb1063e18cc06787570eb226fc4e3897d110a12bc1728a5514e218c44bb40cf863e1a344be80cf11092346156834185ea22c202bc0570682310c46042658c8a0c7c18a865b085a09923b4c62916a517de1858b1c8baf0d0402b88c101be0c2c51e82b313d615160f987ae82730b5409c82da88272c7447343418c660192067c19105ca0d62032c06512f502b6056842d0ef61f5420986e680cb22b403280570d1a11d44ae8c39019e1864474831f108e268c31480df1322115c1c680db0eae232c0fa8bdd173207dc573888e81b726fc4f282b9169e2b12067c68d11d2268c18f80d3111e036c06781f7062a1e72067cbfd0ed2264406f88451276257c07e80cf050e1f443f787fb0c761c6c4cc85530049034e0c8868d095e2732032c8ad00ae11d44ae8a4d01be115403289910f3a12fc447819101be23a418f8c390d1a081c2a985190a8a232c185889f15d209c406985f703ed034e1858b4501be27bc12185d703e60b5412880d3157602241a0406581be2344465405780ae2f040328a7900ad1e3e4d88b610ce91bde33c86770c9e26c22f4c43101e10d4e50284fd0c3a1e3a032c68d00ae11d44ae8a4103220d4c18f82c300ca17a44b782e5095e0d643ab8759137e271c52a88ee8bd31a340c8831f058612ac627802080cb01942f486f7104d1a5622e86948def0b0c18f868d0cde07222fbc9c115cd17a618f82c30d3e190c319857917e2307a032c2c3063e1a34032896b0eae2c8c46b40658d1a17dc37b806509ff18c44cb406589560b0c18f81910d1a03f413c835d0eae1d643ad875f13ca26dc39487ad0cf219dc27e84ff0802172c2f486130c3a1944327845d083210445a682f917be0aac05e81d9089208a41b880270f061b5403246f785860c7c10381c50e722d344648bdf1472034406e801e8bef0b0c18f868d0c6218cc2fb8b2312ed17de0c8868d0eae0d6416e86f6827305dc09c44158b9e09e4274868d06ba17dc3ab8415083210443df89e5040a186c61341d383a61f2a4abc2790b9e255c1ae47c381ba298a337c66f0f86187c5384a4194822ab402b479b855a0aac06880dd03ca1e6a556c633110929ee31989629483015c3198c3e938b0a8c07847c38b9e155447e866f13c22e4239cc651172a277433b466f8e7e200c3a086eb040e155433788fc8e5b02cc49f46f7963a23022e0c8c7163a265a2cdc98f163a23120e2c31f0b9e19e440488050e8a1bac0e24547826629a400d435380ae0d3e4ae8bb0868f19143468353068e0d3a1a9c6450d1a2b14502880106a62c9a02bc057123113e628180910289067e1038ad6830f081c5ca405780ae22b204ec25904b601e65a182b680b7026c042859b0e7209fa02bc05703f2264435d818712ba30e423a8c45063e25b4422893b01fa25ec03c845d00b61d5c4df809d16461e7202dc97b03f226444b684ab063e064462789a301fa) (ReplayFast.packedGroup 6 0x7dc4658acd07663024090849709ae136c44783db1736031c35b85e516ca22b4014814503121bec37e870f0f5613e20a2c6e70d9a1e2c36b841d028a0faa014c0c712be065c22f868d02ea0a841a48028828b1b3c38980c500f60512150c3a5018e018c0ba86d10dfe26443648b93054208a210fc6e70f1609fc031841c815b19bc05682c9038722b45b288ca825f0ea41f785d4815b02b444784ab0cde031c4af819708be1a34097899d0386202440088070ec21b3c4db87ad06ba2c2c08884430bae066434a82790bb1070e097899d119602b444784ab0cde031c422893b032e117c34681c30eb21d6c3af89b70dfa1eb40f381110456175c28184110cea025c4d841c3832e1a341ae827906a504be056888f095619bc063884512be065c22f868d0bca04bc4048801100e1d8436789b70f5a0d7408884430bae140c0cc802715ba0ea420e84fb0f0a09cc366412f8bca02b444784ab0cde031c422893b12be065c22f868d025e1d643ad875f136e1bf43d68443022208ac2eb8503012e2b740e1412f8bca232c056888f095619bc063884512be065c22f868d06ba04bc3d887a90d9e26dc3da81110886024c1be81e7140a19d4274825b04fe018c10f83c7129a0e0c4c8856f0a810f1e273868d0cea1794422893b184e266458b8b930b0e16340fc852d1321079e3098aa8825f223c3468a17032e0d7425580c7108a257c22f822b0bae140c0cc897b03ce10341f18add0f1a1e5c3df86cf0e26042c0a280b3025e18ec383870913321d3c37188cf0736096c12c861b0a95079e22f819709561a34281840b0332175c4f3822b06ba232c2dd85e5108a24ec4af85d503ce0d4e5b288ac83cf09c4422893b12be09cc3688b610ac226420e1c3a90ba902b605686b71196199c52e84d6815b02b411085bc815b02b445641858d1a175c29a84370ce902b633781970d1a0b2405687a70f621ea44f28761136e1ed44e9835d04e609dc46581850386126c60441c3919616ec346811b0cde065c42285e5027a117c32a848d078e070c27486e3010a1cac3a887d303f2264417583830ca2110c22086750872154c21641c387b6211c33b86130ca20d4c33481f706fa0e0c26b84c30a8e26440f381c2891b232c2dd893b0d1a046c09e8655086e281443e86690b0a135a21bc6510c9a193c17587530f050616346866f032e0b2405687b10ec20d7413b827313a61e9c4f2811b0d9e1ea409e845f002e0e940318175091a043c05e80e918661bd40fc8991030a157460340ad8de219bc05687610eae27943ad86fd086e24ec0cb868d08be08ac56188450bca175c281873704ee1cac2ea81f9045e264239bc66f059202b43ad845f0d1a065c4bd85030bae1d843ab89e50dfa1ca421b893b04562b0c42285e50e6e07e44c8822f0baa017411485530f3908be1ee83e1045d1cde33780ad0eb61d843ab89e50dfa10dc39545d5883a1e1c3c287490d9a19342ea472b929a1bde2b789d1119510de0cb868d08be0b2400b83a500c605d4246810f01d21bd427e8677093610dc21f861b182e26442ae84468deb0e9442384e50fe625ea056c66f015a1bc624d86ef9812232a0c2c68d0caa061433b865105d50616031868d0592211422f87510ea61b8c377867710121b3c0c28c448ddf126c3268c09116e241a056c68d032e0b241ae827704e6274c22f822b158621142f2813d0caa175c27e85030d861b8c36686df08161d3c3a8878505d61944378841d07360f0c1e383dd07c21bbc37a80ad0cea200c0fc822f13211bd622f89910aa6146429787b30f761efc3ca8549088608045c446ef84e21a342da894d0ade182c2e48675100226dc37784428de319443468197059221141ae827704e61b0c379840b08be018c20686f10dea202436787450222043c06480c101e624ec09246f59276194434686750b921034031884504ee09cc205827108be309c1ce88cb0b76182c2a681f913220e046038c308de31a340cb82c906ba09dc13885b50ac20b240cb845f10121b3c08886ef817a30ca2b0c68d108a19d42e4860b0ac224ec61389988053031c16486fb0dfa1c3c4db875b0292110c1ac8b1115ca00a220ac68d08291b5645e81e510a11aee18f89028cdf16442f1c0171779164600b886c8ad70c4c18c885505f20ecc33286671736125c5b38bf8805f016401744fb88be110c2818111012e2b741d4841d00ce1b543c543ef8cea0fbc33b44f78d0e221c4a083898966313a004c45f07120024079448780b2044220ac9570aaa105223ac5b30486093a236c49b09562f9c333427f8e6e09fa22ec3830885104625384110a05116e34689b10f1e1bdc13a84f70be90fbe27489b087d71ec428142ff85fe30221c5c7010b210a3629a867484cf193c273867683231a3432784e7183219da00bc01702cf12b44d2415181b226d2055c0d101ba1e0200bc0170153261c016c63312e5005e01680570156037c00b897b08fe18c4029804f855a064422a8a3f00de15fc0548151023d005e06f846d08ae11540b383ef055a054426f8495002e013a055c02d00ae257423a847f0c62285414c80ab03bf037c0c8404f985e013a00bc01701ed064615781ef17f5059e06f8c2f023d02ae23f806f0afe2ac41df838b015500b601680af94f625b2016c1671782015c0b3866f005a28fc35a857f00de))) (q (ReplayFast.packedGroup 6 0x220a5c68d032e211422f832106460c644d184a90c56257c49d888f119607dc17b8bc3078a2a444c8814b0fa21fec3fc87610f5a2cd45bd82790259052e18c81f7111e0bdc5e183c506261ffc143412b8c5612a4322845f0dbe1c1409687a70f5226dc4e382ed0cae04ac2d3859f07ca27f2096c6e70f1618ac25486450456140c02189fd083a167c1c081d50cad010e31585a7045e2b02016c01700061acc436868d032e22b401684ab189e268a016c02d0d1a065c422845f00861d5c3ac875b0ebe27944db89c70e521eb408d822b1276268c4ce8645095218ac33a865705da140c2e485870b32102c1f0860d0c0e0f2c3c185a904e215343e98af71636088c21682010d89010e44789d30086232c5e183c51241010e40e89a2805b22b43468197108a117c13c893b1346278c32284a90eae1d64502802f13ca271c27385a507dd009e34685d70519000e001802d004d00a652d835c804f261c001c66f00060be40138b4d15b6142c006c4ab018e0c640cb845f0d1a003454340278d32000e33780290a16000a006c04300171d7c3d6819708be1a3410f83a8800700a400b800306260c7c18c8b4d0766002c09e8bdf016e18d4073892b1161002e1d982ad016e18d445887cf1659000e014866f08be1a3401380030016003415680bd00ce05d4511849b0cce11b434f809581aa0612033c197109609dc02fc6fd145d003632884ab032e117c346827d06ba1d5c3ad89e50dfa13c433b84e5139e0444085884b00be03a40e088a90c76228a005c49b169a199c34f866900ce126c3348599032e1a3413e84190bea173c41340038cde00a4013849d094e12ac24d845f139e04b400582ad046e1944165868d0caa005c00181bf029602543ab89e5001902560ba8651032e1a341ae8635028a003440486cf0e8a044410d8b94801b1a3433b84e5107619a424c889e801719440cb845f0d1a06643ab87590eb61d1c4f289b70dfa046c546867506562b842e589b115fe002c00680948333065c34689d306ba09e40cc42a190f60354070836e833308dc491412d89362d34333869f0cd204b4033c46d1192019c5e182b115be0616070801e825b126c5a686690b3212ac0cb845f0d1a18d4096835d0eae1d6c4f286fd15c2042c15680970d1a046c24e84a7032e061407781c508b624cc31d8928830b1a3408d819711aa1054413412d969a12ac1568279012f024c51186d9030a0aaa049c873112a2f0c06a80e10ee9019e23688c9048a26bc44f4027832e117c3468027139e010c04982ff0331010e3ad875f0dfa1eb45ed8110805f09f420c89f306b9009e0178b4d032e1a3404b8a17004e205c40782ad147208840708042804f00bc5a6868d032e025c1ae845f0ca2281427484e707fe273c09687a70f621ea44df89e50d9e26dc33a81110886096c01383710d861b4c31a806704fe04941a4406786e2009c13c89b106fe019a096c02f169a1a340cb8097142e08dc09641c1855a288c55681c104420dec4a887af08e6116211bc2ad14460aac5b28185807a2cba096c45f032e1a34281802f139e2d3404b835d0ca2281427483ff0caa18d40c2812d112e09fc12d82590cea27745ca412d8d1a065c04b845f0ca2281427483ff0d1a065c1ae82730dc61c2450b84e708be0d4c14f873b01da04b4150805902221be44df874713ca2aca0c2c68d142e065c1ae89d308be194450284e707fe09e420888971132061439d8809100203b436789b7046e04440138442854305d4169868d032e0d741a98271142e13a427383ff04e6302c37186df0e1204b415042d3916e2c7449b42a18e9e0a7c27483ff0ca21a3415080a10d7a1cf43a0873f0e2a1bac401882f05a6309c28f8235081a0e6c2a485530b36207c61e83c7049e232211bc68d0a060d743288a0509d2139c1ff827504f210442f685ef0dce204444c81850f06148440082370dc9025e22f8651140a13a43af87ad139e0ea204ac619110500be0cb845f0d1a025c4e7821f05d600bc04d8095107d0bfe43c811085d7205c36c8b1d102609e4420421f8d1a13a42eb8a050f5226dc0f3402f812e273c1658635005e016e36c883a805f065c22f868d06a600bc3d387b10f5226fc4f286cf136e046c088844303ce0dc417f402f832e117c3468ac30456140c1d489d3005e225444c8b1d115609d434a805b1012200436789b702221764221402f86a6065c22f865504e609e41ed86e30dbe1d44175821f07862b741ee83e30f1a1e5c01789bf0159087e373878b08be087c20e81110da21bfc2cd881f0d92158c53685c085ff009c502867509ce096c17f86c30dbe0dfc36980ad00cd0f6e22f865504e609e437386e30dbe1e2c3a882eb078e166c368841d07862b741ee83e30f1a1e5c01789bf05410f1e61e81f511910ea622f850304561d5c3ac875b13ca26dc37e812e86a7225c1a4c2790289025e0cb845f0d1a0d743ab87590eb61d7c4f289b70dfa1eb42eb85030692025c4e781108693117c281822b139e04ba17fc11b0dbe1e3c150412f88be2b8408d81110886079c56e8371025d0a860a280ad02eb225458e88aa828b104c45840ad96822bf2014c66f015a0c4c18c8029059207dc45683b317be02dc2de4029815a0c64014849b095607dc46582ff111d00a6337868d032e2114056832106460c64189845f12be) (q (ReplayFast.packedGroup 6 0x10cc4bb8a81046e0bae0f78575104108de4ba862d046e0b4e5b288c085972ef443642c392ba0d1461d82a18c660a82152c8e7058622aa150c8df0586228a146c83910a508de4be8975030a25e2118c8cb045f07cc0f287dc845718d4509421f8c560e042d08b3d174508763338665097616e20dfc87f037e22ea0f6c88f11960c2411841e3831e25820c8c9c7037606420c2c54f0b4206120e0c889118a06fe0f58150837718ac17289d88323232c241888e830b19141a68351170100a62e7854f0755000e18f800300520d040304029863207dc17a86351195000e18f80030052033606682aa81d703ac0f581e303da1dca075c89503e607943ba40cd919607940664029863e21b4001c2ad055600f448189f10c6a1f2c0f288b0800300041a2866d002e2194001802911860bd4075831911f100a643283450052246a033c1fd1729000e0008003114a06c446140038cda0d14000801710ca0b240338003118603ae185830909ee2622001cb59000219b41a284330006262400b88650592019c27b813d030a03aa084c2c90fde04244df81ff17290616000830f118505663ab89bf0e8e2c142794109853e0b84322868705921fbc3fd89bf0e8e27943b084f3064a0c9c53082cf158a19d457280b30b1e124444140bb8266056405d40eb96060ab2033c001063e2384014c635130d003606080eb0051001e14f81f68003001c00680010017070c4d14001801a001c4d186990cda0d140008007030a00340e080170376268c0ec82b3017a1bc4346845f00ce065c4228109043e002c08889d313c61be437d86fd04f227944db87ab023606440f384430a0613f41b88add0baa232c4ce8c27070226645c98990829724d437d400d80020764155800702962d340df83450cda005c5de8021001a2b6a10dc89111e20acc511802e837f06fc0eac3450a1506fe0df8007068a19b400b886f0c82213a0dfc14b169a001c0df81c1001a075456d8a5283ab2d64000402f805e22420e0c3450cda005c003886f0002076448041bf800e00040ec83450cda005c1648a328297001c0a58000830b00040038185063207dc0ec8283134506ee164886c830b0c645a6814b83b20aac079c2f9127900261e2888e800f0004004800701e504ae465814b111d042622f868d00ce087400589e2800f07643228006801300240798105858a3112079c009068a19b42c840098c8a00040ec80f30012001e0038aa50d25001e22f8197095219143468319063e0c8419181f7000e0abc1558ac30a0602f416e86bf15a21d6437d8431166a29f404d804681e712a4322862b0002076434683450cda005c004819708be0b14164834707fe13a409582af012e02f43e886bf15a21fd43ac86fb0f522004218879106b6140c33a825b013617b402380f3020a0422004c3450cda178a000c66d068a10cc001800900020082097c1eb1545000633683450866002400b8001177904b617a8c488003000425486450c5619b41a2843300121a3400b82c50592065c22f834707fe13a4273812b012e196c3f787fb0fea1fe43a389e50ec21b3c3c887ad0cea0d6c58082ed0a06096c04d85ed01e604142068047021204bc05e80c701922d341578185006607bc420812d131d06164098811054a194a023c04716c5025e16e82e51242025c40e412b85920c6409581f6825f03cc0828109017a031c15682f710e600cc44640f394f2022c019894a800319b41a28433001203cc000412b90761b6453c40f38c6a0012003c45f09521914315868d0f4e1ec43d489e50d9e26dc4e38a8f16020bb43e8865705ba0b9449082ab017a00f45988a2714fa110c0dd80f307ce167c5254005863e2ec2000c66d068a10cc0c2862b01a612a4322868d032e117c3498a0505ba0b841ff84e903ee248415580bd007a2cc40dd81bf000a024c033800100161ec44f186cf04e609e44b8812a800b1b645118b2e80031a3422f84a9032e140c31580d30c8a1a4c49081bf007a02f450284e709d20ffc16e8067025e278c1398279025a00040028007102e203c0f282210ea906fe45b81e5054106ee44488c517861fc20ccc0c9090d04be3ad86fd0eb226dc3ab89e5032e117c3468067025d061600480170d760612016c2e5005a21320c2c017000621bc31580d3109a0c1431580d3030a2132016c81d124200b4428418585561b5415640278c8a1d5c3ac89e5138e19d432b85c9037500260018009004e0c7c62240278d1a164422f81970592257c49d884513461914254862b140a139c2748175004e07da0bac8cb0db222b20a5cbc30789009e17084dd0fa1002600b80030d66002401383190087232c36c81f6805f03843f2402d978622f2013c68d10da117c0cb884513461914254862b0d26313c16e82e1119607dc44781eb17860f145ee8991004e1e9c3d887a913ca1d844e3867506ba195c2e482710b3215a4539860d0c1220342144027919624ec34684a90c8a281427383ff0c560854281840b008600b44ce828f005e009c40089c70cae1664306824f0c22090c11f8567081100be32287570eb227944e38aca805b1a343228a0509ce00bc2d083ef148e195a004c017000600b443688ad0d1a065c422845f06420c8c18f814b018e268c31582e5124e1afc3fa895f12761d6437d87a90f220d7c5bd89df018a29d453e86f3025a) (ReplayFast.packedGroup 6 0x400280b30c620dea1bfc4cf14910dee2c08a3086431a2c0e240b3975a0004350886b1016216442f885d10a6219c345856b0642215405982dd05be2dfc42643218d420be43328667173612ec5fc85b310a10016002802083371d5c190400594f218c400240cf830627f2002c0cf01fa00040cd8005006b0a6401a4005833600141b8c56d0c660dbe4e888c0800b033c31a80050c660dba1afc34106bd0dbe4ba8003113a0dbc4a282dd0702018c230862b12ee254c46f88331252146448487770f7a111c1d88915183a14c4217843107c22e2a1b7c68712ee254c46f8833125203fa1afc0630d0e1d5c3b787ef15ca2a9c58883b10fa22b4c1ef40cf8c62033a191cb5f0645033e0cd863500021aac001863310c61214321854d1182237c24186450d0e25dc4a98885106624a40dd87ef019e1fea1adc48516f100be44880d5005d0d4e13c800306ae1d6c394855b15ee1c643ab89bf08c2018c1c083b10bce105c4f48afc865b156c31687590f6a1d5c4df8381082e14ac3118afc81670a7c328827900060d5c3ab87590eba26fc3a389e50f6a1bb44188b95064a13cc16682cf0cea19dc0ff832d092202cc1a985a30d8d0d4e28685f903ba105c20785cc86a30c7c322862b000619644d38bd50fde1fd40c1819304e626fc4f287b70dce1b7c05686750faa0e140ee842d0b1a14ca1a3c7ef0ff627943b0832115890d0614f8645137e1d1c4f28325059e19d456284910ef5083616681cb0415024e44a8093156d01164f6835d0ba2060c0c980450a6e128c32b400d84f2156c3ae86ed0bf218ac3ac87b515d62f443ad87290c8a27b42e880450cae128c2d285cb0006000427a800d0f061d243be87230f0e0d1c57a841a808b156c13c8003000213d43fd87f50fee1d8438d87910f6e1bb41ae8aeb0bf2060c0c98045044e01240428721041a0d041a4c37106ee14aa1a3c55b0c561d5c3ac89bf0f6a2f4457586bd01da0a8c15c43418fde1fec4df87610e360d7457b8183032602b436f400d8c8a09e42ad89ed0ba2172c315800308c2018c1c081e111ea076c20784170682195c251877d13fa1af40c1800c86831fec3fa87610e320d741d68183073907865958822820f2314444830905560ab40f981e50fe10116022810702062b741a0419b8c6207820b1c6450fde1fec4f287610cea2b141ab83590ba2058c13e819a86471e6c43a431b82660c8c0aa41018c8a169418f862b14d60c6c1ac865b0b3a09f40c18b8681ff081c18f86450c56000c00084f5068e2c441ac8ae503061b9c3b687a501fe04043f789ab0cb612c44fe85870b1219d440488050e8a1bac5c8854b0aae0e6a080c42b164503fe31584a3085e196c3f789bf17b2040407f8ad0868f191431587570eb226fc4f28b23138e2f6433a865b01de174c25884a313f50d0602e8063152908662958657043210ec21f8110864712f4266854683c303dc31a81e1115e267c4cd81c511d5078631a80f70c8a078444b88ab11520c7c47e8801138e06ec4398221912a0c2411082c381d60aaa0f0c63501ee18ac00181e112b624dc4cb88e7063e081c19182eb111a0d0429182c3169a2e5418a829f0e7a12c42518715138e207432282cd176e26aa161c2f705560ab41108b9d05850d06001831f132e0c8c175888d040e24dc4ad88410c8a18ac4c7851911922c241a08b4d172a0c5414f81090e7a26fc25884a30e2a0a9c3ab881d0c8a26ac0ae870a868308845e182ab05860ab2191c207063e256c420862b0006000427a886b046e2d3439c8b95062a26fc2598757103a0c8211bc23711910c86588835902c6306a11bc2f5055a0aac4f880dd046d00963ab875b0e5200920f0c6450c56000c0f088e5064221a41508323131a0cae463888b03ea0c241598b9d16410c8e4458615118e20744908bc316410c8613c8645060a1854535898d0eb2271c46381bb03ea0544445430585ca207438b888a83c309e40e2855511620c1447181f5154a0782182c5a100522d6c49842eb83160e22161c03d003d0afe53a839113bd0a8617289df139206ea146c4cd02b5082638e8208846f079400f421f84f21ff20f0c905025a2d3207cc68b06320b7c503400380060b1407c8c44830b07ac15741138db2232a07cc3450a16000a07bc6870d16267a019c62b0b420e0432c87f50f221edc52c4003800600cc34389a3189621b2019c0030d1618d401980010d1618cc1508b0f12f100ce146803310d5000e00180f70c7625ea007c5590b420e040dd84b305ca1fd410f87910f6e14ac310851d001d03de3188002801f112401580c3001d000e4ae800305860b2c11b899901ee25340378185133a15f451b88ca81ef0e941d082eb108e000432288e9119607ac0a8888f03761fbc4df89e50cee1394182897b08b203dc07480f90db22a0415781f70fba044c0f082be860b11c44bd4185830a07bc175864511fa20044e381bb111e05444654185830a0bae20089a2846f0b2c161800300022c3c2428433068a08dc130829d12920c144a5429d8afe01bc14c8b1884c32c3c24281ef0aea0bac5d4853b053201bc275826115260efc125842305390c1611b8001030a18cc4a2897d0afe28c211bc0010c6608da175c1ef0aea262c17541858c8a061217fc7f50f6e24520c2c8fd1002271c31581850376070211bc3a5161e))))) (q (q (q (ReplayFast.packedGroup 6 0xbac19540a388660004002800f006a0d14130836a806b00140078001006a016e355839307e100d6002800f000200d4025c6a100660fc201ac633000200140078635000600d431a8433068a012c18f80f70aea10cc1a281ef04c221bc435862b0c8a00b447e853b100216645b6404b84c2214a024c57503de07c4051403581ee25f4419897912a624a446f81ef0c8a0c7c55288fd101220043b089c70201003e007863305a60012019c57f09c5003e010800f0c6a18cc0198687000a000c01a82eb118204bc4424035863e2ebc0304033800a00045878bbc8053153c2e785a10c8a26ac3dc802916761fbc13e827507f61efc4f28ad90cea01240e3831f0411003e07b80050006003c019899f006a2d3418c82eb111a2c245118095055900d647680048067003c00280f70006016c5a6803313260c6417581068067001407b80030c5a012c058862d169a0c6432880050006207401a87ef0ff61fd44df89e50ec21c6433a835706b217ac2f68271127207ac01980ad0afe18c4116863503fa2e5447240ad8c622522019c461070200cc08183b080972d3432884f1101220043b089c7142e00d4466889103d60c2410d40358b42207432c400f800a03dc10a8003000200d45a686510632003c4cf884112b621ac40e8631132e23240f58151111a2ee425987ef0ff6313c4f28761031e0604467827f06ad003e025800f012318c44c6400f80960c643288005042a000c00084f5086618b41b58485053a18c44a4899b12b220f449983050b4226ac0078162809719440028001086613c440089c7015a18b4048804b09020a72056c99310ce2ee40e0409189e220044e38651000a18b40258091129e2ee40df409189e220043da89150b420082025c86f005a1c0a01ac4330db200d4240829d10a100d636c80f710a21c5c31888c9118e22ec43a88c5119a19140dd85a105fd001653c8001000a1a84001804b0c62024407e8035015a15cc31a8a3b021a1a840a282f902962d320a2c6670cca2e6c25d85af0b7e236c00e801b002a19c43d140ad800a0004350804b0c62024407e8035176610cc0568b4d028a18c4001816b0c6a072418c86510d1609e44828357107a24cc47287570eb61d7414f89bf0e8e1ca437688fb14c20b3c5ca84f315ee20c40e5872c82d72634482898e815b1a841bf82f90cce19945cd84bb002216cc00d80150272039c5a44091800a0004350804b155600040258393000a00040018091169a1a840a28b4d0c6202b40a5816b120a21ac1558a3913e207cc00f416b90d20aac51c89f11869052e4648905118d02b65a6830b1192241449c40918d420dfc17c86670cca2e6c25d80110b66006c09c8245050500462e3859505b604e40088019016e290a025c04b0002001400180910cda10cc1d480750c6202b44a4894b0ce218d446c40758d4201d2086c2dd074102b63508631029605ac5a68a19015a2dfc086416b86fe19943338b9b0b5e12ec2df88810d160afa0a5c30d05f20c2c5a680ad021b2234482888a815b0d4c34588c88123012c0008005012202b44e186a1137102b60008005000603f43508433015a2d34086814585be0b745bf816a821b10cc35080fd015a2d34086837506aa2b6c5bf8a5710e904362f286790c6a0512056c2f906fe295c3338665173612ec2d5801b002a00740fd80e70561024600080050d42043404882dd0cce19945cd84bb117625543b54091929609e434589471052247c5d6804b00020014350800309ea18d446c831f17421d5c3ac875b0eba26fc3a389e50e1e1ca43768af701222d34328829f064e2e542798677059e07fc07684910f3d024613c8829123e250c27a82f906fe199c332887f093616640c580c70bf2052404883e3015a0842086cbad00960014000837b00020014350810d131e052c16e86670cca2e6c25d8bf70b6623120a5c68b00020afc0598888821b000400286a107020cb416e810d02962d3416f8b7f1119043616e8001000a1a84001868b021905ae16e881b03c2199c0b5866483c3132c2e2866a821b11840318279075e0e0431686670cca126c2cc81e111ea07640ee81db082e0ac405e8bc70886080c3cb87930d9e26ec086834914510cb61c080010d42000c196814b169a0d54059888c86ab0c7c0c580c714ea1be437d86fd137e26dc3da875b172a1d0c10b83548297118417c837f0cce223424d80c7029629d21a9ca750722285a196c381063e018c23080030d1609e41ab83af0eb21d6c506871907620eb41b9835306590dee350863511ce1a2c1bd82dd0cce19945cd84bb1846236a1bdc2bf10ee02ce1868b7e809702cc00080050d4210cc5ae80050c62179402588c706161702025c0010d4219541a7804b13862fba025c00106f6012c16e8a5710750dee350837586ea0c2c46243758cca199c5cd85ab09762fda025c557040e0c7c00086a1000618b41c08519107616ec5fa8b4d0ca20a7c5ca873d0e821c543da8627054e1bac16689150a6230741ba889b033e09742c581db009624fa03ac56d0b6a18c403a853a82d716cc25d8880816700040028635016618c41bd816b07531a8416e8a19074319943338b9b0b5e12ec3f4416b8002000c0b583a10d1607221d0c1c9038a242c463416b890a1a8447388e5120a2d34321828305f205aa1bdc86b10a60c8443440b38c6a) (q (ReplayFast.packedGroup 6 0x81c4d383590ff6169c2cf8757094a26fc3be82b705461af209fc18b00c60b2434388df023f0c7c53689bd06b1037e0c582c90c5219143438b6f156a043c13b86fb138e037c32c41199182310c442411788c625ca06fcad3094a169c5ba40bb800a29ea037c4b90b8501a626386a10cc500ce35084c7006628d202bc2770e5d013611782b0808302ec26984c102890096343880910021d844e38b7b16962c440f04017809a19b41a282cb008225b406f801708f600944fa89a2804b0b2c026804112da009406f8c2911590096165804d008225b4012899116d6232a012c04112ba0d1461c82cb009a25b406f89210cda23a400b847b12be211449d86150c52232c0128999133a1914343831f12be211422a84c9093612e4262888f0cb603d43f787fb0b0a165c3a3876103ee2c440f1829f04ca05745b940258c521914343831f0aa600945888a6506b209dc0be811901d22f6439e873f138e200c56986590cb62b14550804f8b4e123c4fe4041859619b41a2811700ae010400b80df13f2013c45740418cda0d1400b8345008201a4455804f88fe037c14c804e80d3037c0348b5116d62252034c13f08fe037c22a8069023e142451f81de80d301bc034890c827f04fc0a8c631115104fe06f89210052229c0c288c480af0b2c08b895d0cda0d1410a813f00ae037c02089f911d6267c19080b0827f0854165866d068a015c165811712ba13d4020813f02a218c45b588c682a301040a884fe830318a4343835703961d5c2d3859f0681054606f89210b261854048404188fe037c1ad8393008104fe165811701be24844ae8151027e06045b588c8830319c45b588b0827f150c3228687042a0b2c4ae8bb302d2256c49b8841054a239c4c78237004a081c31481f706b22e5418a829f03361cf409f8715059d05a6338827906c2238a0a8c0df00c20c7c4684117809a29ea014c6290d0e00a206cc0e501ae1f7a026c04d000a1a1c4d180cd800200b405c899c809b0014016899d000201344d180b98d32064203ec29f137e1d1c4f28b9514c219d412f858f02d210b439187d4809b07ec0fb800503a623a44af884510da03340f8818103da0004002886d108a257c0c0888f035a036417086450c5613d40018215068e196c24d88cb02a20c2403e822f03e6055405c8119009a045a0c0c2e1053e1914001802d03ae06ec0c0818f0fde1fec4df874713ca1d845ca8a610cea299412c882a83e307ec0fb82e1000a074c474895f108a21b400084f5000603340f8819b03db07b4456419b853e081c53881c1137e066a0fdc1d3019a0014474800512be211443680010412150c0fd8645000213d4001802d05ca075c0dd8181031e1fbc3fd89e50ec219d433b8a6504b61b8c04287a10fa610b41e4842a841300144368001133207c40fdc88f01b20bdc0d682b31196067e0cf822e83e31914002895f108a00b400182e503ae06ec0c0818f0fde1fec4df89e50ec2233c5328c0f0de609fc53889c517b1074e0028ba48387169c29540cd863207dc002886d11960bd4066402d800a00b40f881c2816f0c4c18f806107660be41418bdf05aa00f405b81d283e3257400288e9064220b2016c5e50059057e0af8aa10c3e0ae20b4c29f0ca208345ca407993ca26fc2e8820300f105964f289bf02d2059452f82b883c31a143b441cd858e07320ebc687071107362ae831c83971a1c5ea41c7865e23ea0e2c68705d507061948738837f0ddc28d419f85f60c6a0c8c6a5043905be3168c1c82d7154c0cf416385fa11d20a5c2f50731051617d8546825f0c0c5b8410d898e05ba078c30117ad028e1d28bbe80770fcc01d40438c421122016c00513460036002899d000600b407b804305d6003400288cb025e223a022cbc3108e2da416a87ff047e090c3ee81a3008a03d2021c0430019011603f828c80870c640028042806b223c17b88cb02562f5a016c00d000a03dc016803503da21b201ac6450c560854002800305ca12cc0dd8c4f0fde063c0c089bf13ca2a3c47e86750ba22664422886d11961b0c379871f045623a401a81f709e62e5414f85e9041607343f1403583d60bd40eb8c01056500b60068319000a21b40fb8c0301e1003600289a3000a267400288ad014600b407b800d0c8a0a84002888f119607d418482b3173a0f12006c2790c8a18ac07b8005000624ec422895f132215a42ad8035001a011201ac0351331028e00288ad005a03dc13c80a3000a21b44cc8035021a040e17082e502050436002864500060d5c0c88758806b0c7c01a40a3805a00144c8886d13322ffc30a80358c7a23a2016c0f7000a00d401689a3000a267400280a31159024e0fa80928147191400280030542028c08141078c562b945c387d08207232c0fb812b17b9028e1708904805b00144d18035000a267400288ad000a000c465812d005a24140fb403581ee028c01a8005134500d600280351339040631584b10b4e195a01ac543176600d40028991000a22b42d085190b9e1914315800304f20d842f9893106961f5c3f087d90f7e1b3c3da89c704322b62056c8a3038a237a051c0051346028c016c2e505ba0c8c01640a38a862ecc07b8005133a00d631580051322003e2e783ab04f200a2002c001000a003c02d8005001e000402580a3006a003c00186350b260c7c07b86311336) (ReplayFast.packedGroup 6 0x279437e87290f5a046c0888635044e00ac494897911be216c20b86dd12e622140a18502815b09e44bc40a380921a8426380a30d1625e4460830b1171028e0598635027e228c3188885142e1d5c4bb89bf0f9a237a04bc68d0d162612008c04905f20044049c5e50d3e199433385ab097e210a008c94505f2012431a813f012e27dc5cd86650cce12fc00885b3113e04343458092812f0be402488ff0c6a04fc340897312f2024e05188a3032e018c13c8501151602f40ec8ab711810206451807d864225da024c00512c500d60068635016d003602488cb00fa024c04b88e9063e005c16289a3006a040c3228687001a25b4040875713ca18ec4cc88fd015a2672006c9a3001a02b62b889d08103005c4e98359130e062c056407d806a012404b88e9115a232c040896d0126005c18f82c51346040c343812d03ee0a7c03e875713a62a1c4c380ad911e119c5c24081802e268c081868712be211449d80ff001a2e4c4cc407d8092025c474831f137e024c00b82c514e21e72032c0e501ae1f72026c8fd119e09fa01dc8cb17ba0bd407280d70f9e1f7201ac0491346257c49d8017132218a401d8987032e013404b88e9058a0c7c06980011196223c4b681eb01c600d456f81f7050e03a427381a8809b012401d8987134626443148017115a0b24465809711d20c7c0698001111e25b418480e313d6013201dc0491322268c3438847002e13d401d81f70632020403e896d01be025c474897b08ce0194056410585c20c6431486450d0e1cf44df873f0e2a271c3ab8803059e2b4c4d587d1142e2b1424884b681bf0124082801681b727ac2de407d842a01244d182e1063218a43228687129a257c422893b002e00b4230838116722bbc06d88e9058a03a40c1819301be072c53285a70b3e1d5c4fe89e5119e01f206fc02d05c20c64322868701be01f43f7810115a609fc36082590f4210ac0e040e9853e0b8418c86290c8a1a1c4d383590b4e056206dc0490006268c343894d002e11841c08b39111e0b8457782150632257c42280db154e0d641ab81931426037e01686450d0e14642a8827f119e27845cb40db8c8a1a1c4af893b002e1d5c3ac875b13ca271c37e8ac502022b4c46586c103d60c243d082b3085602f42494081807607dc18c80491322268c343894d108e257c422893b002e22b4164809711d20a7c040896d0126119c06d80ad970a1d5c50b888e81030b8430a855d05920c64314868708c20e0407f835115de169c2cf835e80b723a418f8017058a268c0e28034807700ec0248112807701244d188cb05ea020402488ad1322268c00b82c9012e23a418f88cb012618a44a6884700b625b423380510075016e00b82c911960bd40318461038a016c447812b01d20acc489822e80770bd434383590eb2271c4d587d10b32126c229803f0076054204bc63f0125013e447804f159e232a049c04912f50206172806782560ab202dc0170592232c17a868712be211449d80df16de223c095817d033e0aca022c8cb05ea211c1728045111e04ac19f89d700ab068c0cf404f9196223c095804e808b0b7417288cb111e04ac0224051919605f40c5888f0256067c5cc404f85f62da407a8ab7099a02041e8822e8093008402780170176014402d805503ee207431a8633068a084c18c80fd12e6274c3ab89bf11be019c02440558c660d1431a82130aea0854343866d00e622d40cb83f103de025c35a82af017a14ec2cc86030466015408886fb0dfa271c3ad865d13a612bc0c2405b809e18cc31a863100b501ce08b894480b71a1c4bb80ad12f215b41b7405181761a1c0278017068a024c02d81f708f215d431a821301fa01240f781fd00a20abc31980e501ae038c29d853d055611441bc83110496074455e8073014a144427281c111bd016e1a285750c6a084c07e804900b607bc36c81fd0c622a94319853b0b3225e446386450d0e22c418f88fd101220043a289c7056e18644d54093809e005c04981f70c6a29e4318837105c204fc3198c2c812702ec02780170c6a024c17284790c660462049c3710c6204fc322868702ba22ac45488970b9e0c7c33a88090ec20d640c58093112905760e4813f0c8a1a1c13c815d1292231c47280630abe07d45ee8a6501ca035c3ad87a30e520904528415d8642087c458831305ea2f7407280d70f9e1f2a09fc3450425043e33888d6809f18cc027406593ca26fc328806509e5013e027897c80bf017c087404f941e013c17081f70176005c319813e807f00fc48e415183ca0904129413f85ca03f409f804185ba0d14460888517862e640718041182504fe172847902332e14442404f8c6618d402780bb002e04fc08c8151068a084c23c86290af618c44cb88e50b42269c0c58b85111504fe09f8119802e057408c4185863e018443b82f7152d05761a282130c52237c4b98145863e034a09fc4790052228c2bd8978809f013c413411f8c521a1c2d08bd313bd013e05d86350c66251400b80630d0e19142a9862912a624a409f88c111be20cc442804f039a038c1848bb503b21fec56f8ab70cb21ebc0fb859900fe2f8c30b404f9252254c03182c90c52191434388df10660c7c53681cd023e1c943de87fb1012060c0c98b23143a2b4c32d88cf009d04fe09f81db03ba062c16486290d0e237c419831f039a))) (q (ReplayFast.packedGroup 6 0x1a1c4af884512760e9400b818b142e1d5c3ac875b0e8e27943da89c70dfa1f442528ad3096a1df41e587670ec61ccc50985190aa6233c00884650189003e001800d119600ac01389a30c52001423b8687002e03f41a2804505ea003c02880db027a0d644568759023e271c4ce87d11356108424d85990052052c00981e504820a54129807102e60e8c30283c08057001423b800d06260c640fb82f5159a01bc3e78029908e00fa013c003001a268c0028017058a0b2402c88e9115a0b7446581eb0c7a26640148025933a15f414782af045a039406b820f0fb9000e006896d000600b44ce86f70009000e006896d000200344b6802d133a00142108991134600ac020800311d20094456805b03ee1e7414f82e1001a22b4016899d11960a3c002857d002e0b140e2862b0c8a1a1c4af893b0a32011c3ab8759004e26fc3a389c7054e128c25883271755011e14f82e1002e0b143228687001a257c4228a6506b22a9c0c9804d04fe202412b874d0599009600b800d11d20b140e2862b005a1914343895f108a24ec01281f705c2042407f81010fa22b4c0c084a304e609dc06780e8804b223c465830900cd000e0208005001a25b4016899d1322005c31e8999000607144478025115a15f446581eb051e0c2411682b3041e0f12012c0170006071428c84f5001a18ac322868712be211449d8005074a154c00781f705c200943ab87590f7e1ed44e382a702de04043e88ad309461df43a786bd07362a7a012c2e10aa6000c28c8687002e2b945888357154e011c3f78ad30049011e00283a5001a21144af86e70eda0e6c3d282e10c8a1a1c3a387bf13ca08142a48ac50ba60804215805709220b42020c00d063e00ce31f88e8805700344bd40258c8a1a1c006895f108a24ec00b8101020d003e44788cb0612211c027812b067e0154158400d8c6601240078215001a27ac161400f8c66228c31880bb001e0034049863511be01f44bc400f8c6618c4002804908fa003c31a801703aa03f4029897d005600cc012402b802e03f417082e5008207da012c97d114625d446f831f0c521a1c00283a5002e254c494883312e625dc01281970352274c60889a70eae174c2d387bf116620da007c631002e03f400286350726012423e80530056003c019c573071a0ef41db80a514ce0394038402b80560b9408c400f976600ac00788a7115200a4455402b808e267a007c979001e05a44728615131900363198c250c66001405d847d001a15cc015897900960a64019404b88fa15cc3214033871a2b8c3008538801b0084006801703aa18d431982dd002e25cc0cb89750c5200cc0fb80610352034c4a9892911be139c074403385ee0bd431488b1028a21d2015c0050cda00341a285e50d6a00ac3198033005a282423e896280670014336800d068a179435a802b0ae60b74025802d114218d408788dc80570014015857f0cda00341a285e50d6a0b74019804b88fa190a019c215005a25bc4b38631005225a2015c00d002e0b7431881d5005607dc02583090065012e18c868b05ba250431a8359006a011a015c2f70bca2ecc34582dd12820bd431a800f06b21d644e3804700562312023c8af13360c84475402b8c8a2a62007c66d0d160c7c4ca88eb11ca18a4007400d81760014006863105ba005c015863505f20c2c1c9813f03ee2324019c8c7120a2252006c0bb000a1204006838d14560aa422b400d800a0e4c00681c880230e1c29881db04762bca006c00d03ee0b7400b80050726004407b8033119a0c244488a170eae279427880b08067001424082dd002e00cc10a8631170a00d450b88890052222a01ac6510eae1d644f289c709e22a644c640338ca20c6416e8033006a09e41ab8759138e2a644628309111100d64398309112900ce3288017142e1d5c3ac89e5138e13c454c8090801b003417a82dd002e00141c98011031603cc46288c90c5216844d389d48023001400b80fd0592022c31888a7115e1fb445588a9176618a41a6400d85ee0bd443a40058022012c0028035002200344f581e9055500360088005001a26440198395111d00ce1a2866d002e00340028033006a00444c381970d1a01a4456894d00c61574465807303ee0c64231895f12760b7c50b8b6f0eae1d6c4df89e50dfa1ca45cf80c5017a02fc15981d9044a2a2c12c8277024a2a340234073981212fc5a284d5048627ac09c4069802e0164001896c8067001401a800d03222674016896d0066119c263805f908e308401f40598592036c456404b800a036c01ac0050d320032019c00512f50046002800d019a25b2002c633001a004400288c1061607ac51c89eb056603943d7402b809611e40194005802200340028b65117d00463198035001a005c008805f03ee228c164806900e600ac2b6869f0b6a30f431a82dd06160c34461868d13a601d43ab806300ba01644df89291286049446c4075928219441ac87570eb61d7c3a389e50dfa1eb433a88df0222172414f8607059e25cc442840b0282140a015c979128a01a402480730abe00aa034c66d010201a403a4081816618c44bc888504f2062c07c897680bf0be461e86350c62237c0408978802300d40068017002207dc4a2805f0bee230202fc8a3014601cc0248bad00570e5403182c9012e25040568a8b06ba017c3ab875b0ebe) (q (ReplayFast.packedGroup 6 0x66c0508b82840b15742308381136e1ed450682048413018c2ae8461070217f41d88771136e1ed450681c2840b070c22042018526073201ac063006907ee17881cc828b19143fa87db1006195c2f88673093605120dfc6db031d014625489b70f6a271c1768051037d07c63568bec83df1a14322878d0f2227943fa87ab0cea195c28185c90b322a220bcc36706da2b1c0bc8263011907b618381cc83d3072c47441e3944e069a0f0c4af14590316062818481ff03fc49241df8056195c2d3818e8387188421881c30005075e07c836706ca04fc04940f781b603da0eac0e50559074e072838e83a32c1c15641b980aa2f841fa81b8839b20ec46541cb839622b44d688ca839724640008639134907162548b12802b029c05680a502d200520e0c0f9133905be4bc897f122e23da09bc9a50d06268a097c32f0ce9032e097887680cf019c09b808c8087032c1c2804302dd06fe0158aeb0cae186c295816f0706069a0dec2f102a204fc0a080b10122023411f83f705b2125c27041bb81f22cda0a2c4e5081605120dcc5c707ae058a04bc13f028202c404b8364835b2ca4413409f84aa093c04f8171035906ce18087c3036506de08b8144836b12840b041b393e21f120d7c13f02820232030c207053e0b1c0308a03056d06b6134808c83530bc402b83650282024203dc14105360da2011c02307c601ea0b0c1610d71000e0b08002834f05844d941a582c206fa0d1c161179502860b080a083430584293419d82c206720cfc16115f9066e0b08aec832f05844fe419582c22a120c9c161079506460b086c0831f05843c1408582c202120c5c16110b506160b08848824b0584092418382c228a2051c1410145060614f8329040e0b1c202416192be18cc4a940f781ee199a001c6290005057e0b0815e80c3155c030402b8c5200aa0bfc4f50d6905ce27a81bc82d313d426f416389ea136a0aec4f509b1056627a848882a313d41e740a98a2a02a20a5c5130151051628780a88287145c0544141837202a209fc1a7015104ee27680a8827312f40544121897602a208fc4b90151046e28280a8823306dc054411788de02a2089c5070151043e21380a8821b1084054410989de02a2083c41f0151041626280a8820713340544101899602a207fc4cf015103e635880a881ef131c05440f3890a02a2077c6a5015103a635780a881cf11e405440df836602a206dc6a90151035e24080a880830bc402040d586020ab205dc2f100ae068405d80b106660d92069c28b06020d92067c62b0702157429787bb0f6e1e543fa8b8f089103361638186817f1774046406781220b5a020c057008206940584019803209045e1813880af019c02b405380ce014a020c067008100fe033803e8177019c0d740b980ce276a05bc067163d02ce03383388163019c54e40ad80ce0f4a053c06707a9029603383cc8147019c19b409b80ce029a04bc0671489024e03382888123019c19a408d80ce0232045c001095a1f72040c12106260eca03ecb570c8501762a1805c80930e7c02440798bbe012203ac5db009101ce31d804880e3150c2c1406f8aca0122034c5430811019e4238633106901860318ad480bf1a9c510405d84de102202dc41904f617e202cc30714b9015e1b6836705220cd202ac2f31029014e1b3836d05360cd2028c649093e195a027c32f00f1013632889fe809703bc0bf810a809320944cc4047895628b2022c19500ba140c04d822880830db41b281b5066900c601888f2803b18cc5dd401b87da1cf200ac3d9003a005400d837908a5004e0098166807712cc32b87f9018e1e5422140358a320e04316855d150629b2016c171027500ae323859f0cad00a65e08918804f038406a8780804b129c22e401781ea16b446540138c6e18bc4bd40118002059c00084ad0019003e162813f11d1003631b897a800f00042564003800606fc2988b8b0a55001600d80e68007128c5864001801a000c00084330caa00145f288cb000e0b7c0144007801a005c01388e9063e000c0008005098e261c162897b0cda0d140078b45119616cc33286b70c7626644e98757137e1d1c2d988e9000e0a3c0f5824f02c608d40fb829f14c1001e47488ad14e200440034005801e0034001866d068a1bbc0018001000a003423b805e801f003434c8002800300344b68001001a25b4016899d0172000e001800500560e3400689a30206003c4c38687002e009400988ad059200d44e98759138e25ec4d484570936035c32e81e90b3214fa01ac003005600341898319007607da015c00d132200344d18629002e003c4c38003004e23a4162831f01a6232c621888e805300440fb4027801a2e92012c003001a0014234897a801f000c006800508ee003c1c688cb03ea16c2009c38d0aee2bc2007c00d134626443148005000611dc3228687002e009c465800f11d20c7c00988ad170a223c0c582e5134e0d642cc85690eae10842be828f13ca182c2e4867480270034474831f1196009c00184f50866268c4af893b002e00440fb829f020a24b2008c2f513d608bc155400f801a264446580270006268c3438005002e003c0fb82e1002222b406d81eb0612223c50b863d006a0092008c00d0006001423b8011170a223a008c00d1346009c00188cb0056003c0fb82e10c52001427a84330c8a) (ReplayFast.packedGroup 6 0x1ecc4758095115d00760538007003a18cc256866d01fa009c0f98005104e08040e4857900420d940b6817100ba00b430780a5084a05cc5e787ae803f166400f814700430074256866d014e009c0038827040207242bc83650c2218240b88425017e017200fc5a10b32029c0038633004e19944be401d802a001c05782110c5a148c256800508be03f40538027007a02f4319802d02b2059403e805f04020724010836502fa12a418981ef14ee2512003c007003e00540038a250d461ab40a3801d000e1a0431a88eb005a0014254845f007a02f40ec80ad11c62c4c2c9401d803a2ef200fc6350022234a00ec007003a1a8c34b801f178100760038b47003a029a00fc0011341007601e80dd01a200540028345004e1a6c01680b9003a07cc05581d9003e06ca003c03d002a001401f806103ee057c017803503e60764052800717821a6c35686a3028e2ef405589f103661f9400fc7990c8a007a030c0a700c200fc01381f3177a27c430e4061807e1a0401e801501c203744268861020a21bc5dc87ef13ca01840088bc10d3621c419481f480c3004400e4041802200a201fc01514f600440148207000a117c008803d0d0202f401f84a9003a1794020802d03b22c4c41340418caa18bc0bf403f814e1a8c010403d81aa029a00fc4a90c5a16843478657104e1fd43db8bc8802b00f400a810101ca075400f403d802a1a8c02c8633007a12fc2688bf2807b206400a40318202017a00ac031014a05a40538027002a27ac01f846b0f5d00d60af82aa806300b405340058c5e07340538027069e0ad41558165006a001408c804106ce05e41b681bd016205ec0184035806a029c01381f301ee005401f4005806a029c03081f1004e073415682ab007a12b41088005028e05140104005804e01643338b9b01fe04840024061814e009c0e68035055605940ec8211104e12b4319834f0a4606fc03e82010352033c0fb894510c6018445140358c66035c4a280a7004e0aac0b281d9104e039c05780f3069e18cc108886311460b1c01a41458b4218a434186430a9a209c15585cf03b205143db8bcc8423001c5e082078c6602e44ba41bf81e604640df807c839b001c0e641f5922e209a0e6c0e91781036606c81cc819f033c0e64015802a073204bc097039906a60d481cc836706cc0e6409f813e0732020c0410399035606a81cc803300640e640d381a607320f9c30f0399017e02f81cc836306c40e641eb94d207320f2cb1d039903c607881cc83a71c440e640b7816e07320e4cb37039906fe59f81cc816302c40e641bd943e07320ddca1b039906e612381cc835b090c0e641ab8492073203fc07f0399060614581cc82ef09440e6416f849e07320b6c5ad039905a60f281cc82cb07ac0e64163852207320afc2f50399057625489b70f6a2b245be40ff81b603fa0a8c0c1157d053e592865e828f07244ce413f8dd22b62096c23f0399047612681cc8237046408ac1bb03990216042828080ab0aac0dc8be100aa171412287eb02c5041634b86a310e2000442b41018616073202cc059039903ae2dd81cc81cb28e40e6408f8b6e0732011c18d0e021b2c3d681110292051c27e8503011e008c1f18491037d038e4f289bf09d20cc418b816502be05b206cc29305e20da2065c207104e032a067c31306520d9417881f68197081c416407580ea03d205dc121020203d205cca9b039902b60fa81cc814f18cc2568001121d02960f981cc812b081c3df8ad90959022e05d81cc80af0a140e6402f825a0732016c2ab004f0c040e6401f93d6022c3e4401586020c3c00a80e9003e27ac15581f3014a02b454b8168803f0c041878151179e29bc01340158602126c00a801f015e06ac0168151037a18d4319813f028206bc089811b169a02c41b28827062609a41558a9b055a0fdc0ec81eb03e602f408a839701060ee4128859910c6228c01788eb0196238c46c82e3019d00be0308944805b0c0418780df179e053c15981f3004d007e180830f13d618cc2a282aa802b0c041878b37016e02e41b6805706ce287c13880b1169a05ec0bb801f140227ac0168015020a039c0548643104e12b4201854d05560ab40e981d901d603640c087ca802b27ac18782ad01ca113400a402d81c60252013c0a5015a057200fc301017200b4057830f06da0a2c1b380b102ee0c4c02b8b4d016e2cdc31988df014e04f41108bcf058e007c04a8027023a00ba04ac2b3048e054a00fc09514c6007a053c979169a029c439889111260b1c08ec6830359029e4be80a70d0625fa053cb4d17721fbc4f2816f104d00b6180836706da02c40bd828b00ae02dc50f8179005a054401880a710a500b60588301061e2f3c45e802d048e0aca053c30106ce0db4058817b0516015c05b8a1f02f20c3c018811d0272040c5e788bd005a2fe403f80a6823b0c0402b80b702f2287c1b6828b06ce02c40bd803110de2cdc43588710d062d34427884d035a02bc180836706da02c40bd828b00ae02dc50f8179027a0544018811d10de0b1c475411d8602015c05b8179143e0db41458367016205ec0188313169a126c31582110c960b8c43886830fa21fbc4f288fd104d00c6079811d006202a41da8642842318d431982c711bd083e14f832914c108363288329030e277433d420b895218ac32b419b8662)))) (q (q (ReplayFast.packedGroup 6 0x2fc034810d00c225ea034c02f002e016400d886d002a01b405f800f00260174000802901f2031c422893b042a12cc32a8a1101b2043c045894d01be102c1d380d7003a1bec5c6402f802e016400d8015002612cc322800100522844316802f0d0201ac046402f802e016400d80150026000401481fb142218b40368201005e0434049860d0c221f042a6806f0f6a146429681d902de04b40d68068805f004c0008029040221b406388451276006c10a80590966195400b8a110c5a0364087808b129a037c205838101ae184403c84430e7a1bec038802f0f260624025831313760e742958203089501b600984b30c8a284431681470d0601ae32b897b0fde00ce3df82c100e500560098655000200a400a85688037005c0028174802f07dc02c82e30966006c0098651142218b400280170cbe25ec3f7803300a726fc01c8013019a01ca00bc00500260004014802703ee016432a801b142216642d0859f0b4e15a4048807b11d2005c3a5873f01962e5200bc00500720b8c49d8013000200a4013809111d2014c4bd84b3018e1c34091829f065208040468651041e0b3c11a8127002e064408387a10c1a10ac03985c90419014e14f8013065219444df8747064a2e540ff805280b3004c000802900ab001401389a301b6016405d86668037002c17184b300261944508862d000200a4002803914fe059401381e90302019432f80550fde25344df8747172a083c0fe8235037602cc0b7806b00da006a032c013000200a450885990b4202340324093821a183430885c902d601ba047c18912e2013c025819680cb05940c0802701a6027c1b6405d80260174013800501aa07cc032408d81d20702042c2bb057a0a8c0cd408194fe004c0008029004e06c2005c0050015019e4568b071446017e00482ac80af27941f2808104cd00d658381630162015c07e806700be00d203ec4ab018e001c0f1405f80fe1f7202ac629018e12cc2308381029d00e600682ca805b271c32e89c70f6a18a4068865700560e0c324864b0059008604e808480370fe4041401782ee05bc01c8082801f02fc002801b00aa003c00b401b892a01f405680eb023e125406e8041001e046c046400f804200144d180f9001e02b4089805f003602bc09e862b115a04d447480bf0b32126c24a8497020a03ac0e986450129006e07c810d015a006c2b7860f0126026c0bd80a9022e04c200dc13509361664056813d14fe005402f800503f203e408980210236080409d80e701c2268c32282cb11d207dc06682e30035005e08d801700be02ba00bc08f021e044c2cc849b000a0b2c4c8894d122a0e043dd87950886031c00b411380e604c2087c00517d20b2a06fc005134624ec42282cb115a26444a680d70702018c61840d9800a036202fc16d07ea047c02f409583ee0b8c04a40ad815a04ec02040ad800a09bc06f8055004e075a007c0ad0bf617fc09b8165045a09b409c8005001a04ec00740ad801a04e409b8005001e03e414b8115035e044c307813304d6034a046c0f9000a03ac070808d015a06bc087848b0151039e01e8b0706d9023607380e1011904f62be810d01f2282a007c00f10d904ee0d78114827304dc10a8005039504de0068005059622b416482c7123223a409ac027012104ce2be80f1157a06ea00bc3f5000a041400b4131800a25ea03dc089010e03cc03d40d9927621144c8894d115a0364165412b81ee07aa090c04f0189020e09e8082806b054c01a411982ae00d2088c1550069040e0818034820b04e401a407f80fe00d2080c135006903fe0a6803481fb04c401a40f7826600d2079c66d068501a6336806881df19b420340eb8cfe059a073c33d02cd038619d816681bf17840b340dd8cfa059a028c62b00a10366316820881af18a410240d18c522dda04ec32f0139033e31481de808718b4021404788be011a059c1650165027e04d809e8187001409540bf800a0fa205bc0050461003e00780b6801b001400640b78426246203dc0f900f502ce0138181023902ae0508222812f26743488919004e1954340868f026e025c05b400d8156003448c802703e502b631b81668157300400680d512310036000800d02cd029e0ad8034814b14945be87970f221b3c3d58189036a078201dc18d08be031c01d89cb06fa1bec3d4811107760782051c117027602a204ac65f0ef2061a048c0f90166028c0eb408b800a25342ae8990802b0bbc00a4053859a0b3c11d812700a501f600285e501f2015434e4079800a1844306807100f1018609d81b680bf001407a402181de0082008c01112310176002805580022462029c1930e6500fe3da89b70952057422081dd038500f606f8035800a223a017c0f9035e036200ac0f9002a075a016c2e70ea6063a010c0eb0202199200fc7b5136e28340a88002803b050c0a5813b09150056048814100a5001e21880c30889001601e80a7004e07cc00280dd01a21872002cbbd000a001c1084005814e18cc2568005004e1a14344814703ca25f2003c523095a029c0138007002a001400e8021003e19440fb808b00a9007e01084ad003a051c00f8015000e02bc31680a7004e209c332802d0a32153c0ec81ab0a5a0d9422787b28043001400a801d028e007c057862d014e117c01e80bd0c6a209c01685190a9e07640b2852d038a) (q (ReplayFast.packedGroup 5 0x1914508862d0d0a196c3fd87ef08be1fe43d68081058e038c3fa879105da27944e38001017a0324330800e802f000c3fd87ef001a21b422f80130ff21eb404082c709521a140718a110c5a1fd43c882ed0fee1bb43db89bf108a24ec32a899d0ad2156c0278bd100b62bac05081830109002658381d103e6002200ac00300261a143228a110b4e0e0c1fe400f8e4e1cf416380130006011401080aa800701740578005002600040148055142218b400980010052191400181e9115a072c0c0802700ca03c40b280bd001e05d425981f705c6197c3f787fb0e8e1c4c1078235016605bc03b83f9006e0524041817d0112021c0798362801f000c009800100ce00a2001c00d10da000c1638c44800700340028013000200a400a800f000623a40f48059002a005c0fb893b0026191432a8001005200f45838a110c5a04d44ce8569012e156c32b802d0fea1f643db8018802f000c47481e900b200540fb865500260004014803d160e04d44ce8569012e005c3d987d7003308ac508855b0026173c5e685f304e2085c1b18313027d005e0098001005204d404b899d093607dc01e822b13ca1efc58380131422245c56c831303fa0d8c07d811903720aaa001c013002a00040148003001f00f458380c3002e040c08280f5025602dc159400383ee0a7c02c865500260004014800f01f215a40468681108a24ec4368645142218b400c855b12f6014c37c878d0f661f5c3f78aeb17a2195c2d284a3000610ec21a843d162a06440d387a101da13cc39e873f016a200c094842b0099000e00980010052003c0468a1100b22f442ad865501f215a43168aeb0d020a7c32281c7108a24ec43680150036030421f80028037061404c8125033a1cfc40187648033004c0008029002a019a007c013000200a400a803d160e003c06180170206041407a81ad003204ac0f58035016e03fc08e4017814e044403f80f7020200643ee400f802600040148015007a07dc00d802f017e003c08680a312f5003e0fb801b005e02fc007801700b2004c02e80010052005401e810f003a102c00f402f83ee005c009800100522844100802f021a024c30887c700de1d140c3402f802600040148015007a2c1c1008369002e085415a8059021e007c205860d0c2200bc0388103020a01d2017c05d002600740a5802f02f603ba00fc86d129a018c508838101160854422893b01b20ec425887770ee21b3c00f402f802600040148201029601e408480f28037051c009801700b21a0c594882c802f004c0008029002a00f458388ad03020db200ac005188a001400d8059002e004c0008029002a00bc03680f9001e) (ReplayFast.packedGroup 4 0x1e343cb85a30d9e023a00dca110ab60b1c063800308be004c0ca80190f1a1e5c02786cf1096068a00cca110ab618b452782c7018e000c255845f0012004c0008043000e0094222807d034a06440c9862503fe1d4439981c705d208f401181ce802f284431680030026289c02b878c802b1a24007c031133900360098001005200244d181ed01ca017a004c005008225ec31f800d10da000c0048a1112f6211449d808111d20b1c368894d002e179400d8015001e0b8c00c40159422020400186d1018e00540c6845f0952004c34286450c5a15342a980490076167c052401b9422020400186d1018e005422f84a900261a1431688091002201c36789b7138e1eb40c48a270056058402340198026031c00a800308be020425486850c8a28443168019136e271c506803f00a2001c4978a270056033c0d285290c4a069c39a81ff0dc208f412e812e803328440408003058e1b4400980c7002a063422f868500021cf437d87270f520624025810b0332011c01080ed031610741118c0d0f11005e00180130d0a191432a8569002e082a007c5e5000612a40098645142218b4342865b0ff61fbc22f87f90f5a020416380e30fea1e4417686cf13ca26fc4e3800100322b4442584430c4a0e140cf800f065e066c0ed81828033179400184a90026))) (q (ReplayFast.packedGroup 2 0x268c0fb80170032076c00e81e7000d0076163878d0f2e1b3c09040079422076c0ee82c7018e000c0c684ab08be18b40098007004a111403e81a1034a1af431285cb0e62071c11c838b0189006e508801300661eca00cc01d003630ac00c401d9422156c3168a4f058e031c00184ab08be004c30d81e717d6) (q (ReplayFast.packedGroup 1 0x244d18013000200a400780390012002c47482c7002625ec0038b2900e5001e0018009001600e400684ab031a031c0098a1112f6006c22f88451276) (ReplayFast.packedGroup 0 0x1400880b9000201740574001800a000c0048013000200a44d18015174a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h43 h60 h90 h92 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,(R u37 (R u7 Z1974 7) 37),Z2899⟩,⟨⟨Z293,Z3970,Z293,Z293⟩,(R Z1206 u22 22),Z2266,Z3264⟩,⟨⟨Z553,Z4063,Z553,Z553⟩,(R u90 Z1537 90),Z2460,Z3437⟩,⟨⟨Z761,Z4147,Z761,Z761⟩,Z1726,Z2696,Z3668⟩⟩,⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z991,Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z3990,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1250 57),Z2333,Z3302⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,Z1562,(R u57 Z2506 57),Z3505⟩,⟨⟨Z787,Z4164,Z787,Z787⟩,Z1814,Z2764,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,Z2138,(R u123 Z3084 123)⟩,⟨⟨Z444,(R (R Z4009 u22 22) u43 43),Z444,Z444⟩,(R (R Z1388 u89 89) u92 92),Z2362,Z3324⟩,⟨⟨Z659,Z4102,Z659,Z659⟩,Z1604,(R Z2593 u122 122),Z3577⟩,⟨Z808,Z1870,Z2797,Z3786⟩⟩,⟨⟨⟨Z160,Z3951,Z160,Z160⟩,(R u71 Z1161 71),Z2238,Z3184⟩,⟨⟨(R u90 Z483 90),Z4043,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1504,Z2380,Z3385⟩,⟨⟨(R u7 Z713 7),(R Z4127 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1647,Z2674,Z3619⟩,⟨Z891,(R u37 Z1908 37),Z2841,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,Z938,(R u101 (R u71 Z2000 71) 101),Z2907⟩,⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,Z2271,Z3272⟩,⟨⟨Z568,Z4067,Z568,Z568⟩,(R u90 Z1543 90),Z2477,Z3446⟩,⟨⟨Z769,Z4151,Z769,Z769⟩,Z1735,(R u37 Z2706 37),Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,Z996,Z2059,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z369 71),Z3994,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 Z1331 90),Z2341,Z3306⟩,⟨⟨Z611,(R Z4087 u43 43),Z611,Z611⟩,Z1566,Z2560,Z3510⟩,⟨Z795,Z1831,(R Z2776 u22 22),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3936,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1115,Z2142,(R u57 Z3111 57)⟩,⟨⟨Z455,(R Z4013 u22 22),Z455,Z455⟩,Z1411,Z2368,Z3335⟩,⟨⟨Z678,Z4109,Z678,Z678⟩,Z1608,(R Z2618 u59 59),Z3591⟩,⟨(R u1 Z817 1),(R u37 Z1885 37),Z2806,Z3803⟩⟩,⟨⟨⟨Z181,Z3955,Z181,Z181⟩,(R u71 Z1169 71),Z2251,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z493,(R Z4047 u60 60),Z493,Z493⟩,(R (R Z1522 u22 22) u26 26),Z2392,Z3395⟩,⟨⟨(R u7 Z720 7),Z4135,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1656,Z2681,Z3644⟩,⟨(R u90 Z899 90),(R u37 Z1912 37),Z2865,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,Z2025,Z2911⟩,⟨⟨(R u7 Z338 7),Z3978,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1222,(R u37 Z2291 37),Z3279⟩,⟨⟨Z572,Z4072,Z572,Z572⟩,Z1550,Z2483,Z3456⟩,⟨⟨Z774,(R Z4155 u60 60),Z774,Z774⟩,Z1758,Z2722,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1021 u92 92),(R u57 Z2074 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u1 Z392 1),(R Z4000 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2346,Z3310⟩,⟨⟨Z628,Z4092,Z628,Z628⟩,Z1572,Z2565,Z3521⟩,⟨Z799,Z1844,Z2786,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3941 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1126,Z2161,(R u57 Z3118 57)⟩,⟨⟨(R u90 Z469 90),Z4034,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1471,Z2372,Z3351⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,Z1617,Z2650,Z3602⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),Z2815,Z3823⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,Z1182,Z2256,Z3231⟩,⟨⟨(R Z515 u43 43),Z4052,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1528,Z2433,Z3424⟩,⟨⟨(R u71 Z739 71),Z4139,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2686,Z3653⟩,⟨Z906,(R u101 Z1937 101),Z2880,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3902 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z973,Z2031,(R u57 Z2918 57)⟩,⟨⟨(R u7 Z343 7),Z3985,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1227,(R (R Z2325 u105 105) u125 125),Z3294⟩,⟨⟨(R Z595 u92 92),(R Z4076 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1557,(R u57 Z2490 57),Z3479⟩,⟨⟨Z778,(R Z4159 u60 60),Z778,Z778⟩,Z1765,Z2753,Z3727⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3926,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1044 u5 5) u22 22),Z2126,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u65 Z424 65),(R Z4004 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1364 u59 59),Z2356,Z3318⟩,⟨⟨(R Z647 u69 69),Z4096,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1585,(R (R Z2588 u113 113) u122 122),Z3550⟩,⟨Z804,Z1866,Z2793,Z3780⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,(R u7 Z1135 7),(R Z2218 u105 105),Z3180⟩,⟨⟨(R u90 Z478 90),Z4038,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1497 u125 125),Z2376,Z3373⟩,⟨⟨Z703,Z4122,Z703,Z703⟩,Z1629,Z2659,Z3615⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z2829,Z3827⟩⟩,⟨⟨⟨Z262,Z3964,Z262,Z262⟩,Z1200,Z2261,(R Z3236 u59 59)⟩,⟨⟨Z526,Z4058,Z526,Z526⟩,(R u90 Z1533 90),Z2440,Z3432⟩,⟨⟨(R u71 Z748 71),(R Z4143 u43 43),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2690,Z3661⟩,⟨(R u90 Z910 90),(R u101 Z1941 101),Z2885,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u101 (R u71 Z1988 71) 101),Z2900⟩,⟨⟨(R Z295 u69 69),Z3971,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1209,Z2267,Z3266⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,(R u90 Z1538 90),Z2461,Z3439⟩,⟨⟨Z764,Z4148,Z764,Z764⟩,Z1729,Z2697,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3912,(R u1 Z36 1),(R u1 Z36 1)⟩,Z992,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),(R Z3991 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1251 57),Z2335,Z3303⟩,⟨⟨Z602,Z4083,Z602,Z602⟩,Z1563,Z2541,Z3506⟩,⟨⟨Z788,(R Z4165 u60 60),Z788,Z788⟩,Z1817,Z2765,Z3756⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,Z1058,Z2139,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z447,(R Z4010 u22 22),Z447,Z447⟩,Z1399,Z2365,Z3325⟩,⟨⟨Z670,Z4103,Z670,Z670⟩,Z1605,Z2594,Z3578⟩,⟨Z809,(R u37 Z1874 37),Z2798,Z3787⟩⟩,⟨⟨⟨Z161,(R Z3952 u43 43),Z161,Z161⟩,(R u71 Z1163 71),Z2241,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u90 Z485 90),Z4044,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1510,Z2381,Z3386⟩,⟨⟨(R u7 Z714 7),(R Z4132 u43 43),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1653 u92 92),Z2675,Z3620⟩,⟨(R u90 Z892 90),(R u37 Z1909 37),Z2858,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3895,(R u1 Z16 1),(R u1 Z16 1)⟩,Z940,Z2011,Z2908⟩,⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,Z2273,Z3273⟩,⟨⟨Z569,Z4068,Z569,Z569⟩,(R u90 Z1544 90),Z2479,Z3449⟩,⟨⟨Z770,Z4152,Z770,Z770⟩,Z1749,(R u37 Z2710 37),Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1017 u92 92),Z2060,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z370 71),Z3995,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2342,Z3307⟩,⟨⟨(R Z620 u5 5),(R Z4088 u43 43),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1568,Z2562,Z3512⟩,⟨Z796,Z1836,Z2781,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1117,Z2143,(R u57 Z3112 57)⟩,⟨⟨Z458,(R (R Z4014 u22 22) u60 60),Z458,Z458⟩,Z1447,Z2369,Z3337⟩,⟨⟨Z679,Z4110,Z679,Z679⟩,Z1609,(R Z2620 u59 59),Z3593⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z2808,Z3808⟩⟩,⟨⟨⟨Z183,Z3956,Z183,Z183⟩,(R u71 Z1172 71),Z2252,(R Z3210 u122 122)⟩,⟨⟨Z494,Z4048,Z494,Z494⟩,(R (R Z1525 u22 22) u26 26),(R Z2404 u43 43),Z3397⟩,⟨⟨(R u7 Z723 7),Z4136,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1657 u92 92),Z2683,Z3645⟩,⟨(R u90 Z901 90),(R u101 Z1932 101),Z2866,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z2026,(R u57 Z2915 57)⟩,⟨⟨(R u7 Z339 7),Z3979,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,Z2299,Z3280⟩,⟨⟨Z574,Z4073,Z574,Z574⟩,Z1553,Z2485,Z3458⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,Z1760,(R u101 Z2729 101),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3923 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1022 u92 92),Z2117,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u1 Z398 1),(R Z4001 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2348,Z3313⟩,⟨⟨Z631,Z4093,Z631,Z631⟩,Z1581,Z2566,Z3524⟩,⟨Z800,Z1862,Z2788,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1127,(R (R Z2164 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨Z470,Z4035,Z470,Z470⟩,Z1473,Z2373,Z3353⟩,⟨⟨Z699,(R Z4116 u43 43),Z699,Z699⟩,Z1618,Z2651,Z3604⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),Z2817,Z3824⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,Z1187,Z2257,(R Z3232 u59 59)⟩,⟨⟨(R Z519 u43 43),Z4053,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1530,Z2434,Z3425⟩,⟨⟨(R u71 Z740 71),(R Z4140 u43 43),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2687,Z3654⟩,⟨(R u90 Z907 90),(R u101 Z1938 101),Z2881,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,Z976,Z2033,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z344 7),Z3986,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1228,Z2329,Z3297⟩,⟨⟨(R Z596 u92 92),Z4077,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1558,(R u57 Z2493 57),Z3485⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,(R Z1787 u43 43),Z2754,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1046 u5 5) u22 22),Z2128,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4005 u22 22),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1365 u59 59),Z2358,Z3319⟩,⟨⟨(R Z651 u69 69),(R Z4097 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1588,(R (R Z2589 u113 113) u122 122),Z3572⟩,⟨Z805,Z1867,Z2794,Z3782⟩⟩,⟨⟨⟨Z157,Z3947,Z157,Z157⟩,(R u7 Z1139 7),Z2223,Z3181⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,(R (R Z1498 u89 89) u125 125),Z2377,Z3380⟩,⟨⟨Z704,Z4124,Z704,Z704⟩,Z1630,Z2660,Z3616⟩,⟨Z868,Z1905,Z2833,Z3828⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3966,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1201,Z2262,(R Z3237 u59 59)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1534,Z2442,Z3433⟩,⟨⟨(R u71 Z751 71),(R (R Z4144 u43 43) u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2691,Z3663⟩,⟨Z913,(R u37 (R u7 Z1962 7) 37),Z2886,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,(R u101 (R u71 Z1997 71) 101),Z2903⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3972 u43 43),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,Z2268,Z3267⟩,⟨⟨Z560,Z4065,Z560,Z560⟩,(R u90 Z1539 90),Z2474,Z3443⟩,⟨⟨Z765,Z4149,Z765,Z765⟩,Z1732,Z2700,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,Z994,Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),Z3992,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1253 57),Z2339,Z3304⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,Z1564,Z2553,Z3508⟩,⟨⟨Z790,(R Z4166 u60 60),Z790,Z790⟩,Z1818,Z2767,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1109,Z2140,(R u57 Z3106 57)⟩,⟨⟨Z451,(R Z4011 u22 22),Z451,Z451⟩,Z1400,Z2366,Z3327⟩,⟨⟨Z674,(R Z4106 u43 43),Z674,Z674⟩,Z1606,(R Z2615 u59 59),Z3579⟩,⟨Z810,(R u37 Z1875 37),Z2799,Z3789⟩⟩,⟨⟨⟨Z163,Z3953,Z163,Z163⟩,(R u71 Z1165 71),(R (R Z2244 u43 43) u60 60),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u90 Z486 90),Z4045,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1516,Z2382,Z3388⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1654 u92 92),Z2679,Z3632⟩,⟨(R u90 Z895 90),(R u37 Z1910 37),Z2859,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3896,(R u1 Z17 1),(R u1 Z17 1)⟩,Z943,Z2022,Z2909⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3976,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1220,Z2275,Z3274⟩,⟨⟨Z570,Z4070,Z570,Z570⟩,(R u90 Z1545 90),Z2481,Z3451⟩,⟨⟨Z771,Z4153,Z771,Z771⟩,Z1752,(R u37 Z2712 37),Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1018 u92 92),Z2061,(R u57 Z2954 57)⟩,⟨⟨Z387,(R Z3996 u60 60),Z387,Z387⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2344,Z3308⟩,⟨⟨(R Z621 u5 5),Z4089,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1569,Z2563,Z3515⟩,⟨Z797,Z1842,Z2783,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1123,Z2156,(R u57 Z3116 57)⟩,⟨⟨(R Z461 u26 26),(R Z4015 u22 22),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1469,Z2370,Z3338⟩,⟨⟨Z687,(R Z4111 u60 60),Z687,Z687⟩,Z1611,Z2647,Z3596⟩,⟨(R u1 Z827 1),(R u101 Z1890 101),Z2810,Z3816⟩⟩,⟨⟨⟨Z186,(R Z3957 u60 60),Z186,Z186⟩,(R u71 Z1174 71),Z2253,Z3211⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R (R Z1526 u22 22) u26 26),Z2409,Z3403⟩,⟨⟨Z728,(R Z4137 u60 60),Z728,Z728⟩,(R Z1658 u92 92),Z2684,Z3651⟩,⟨(R u90 Z904 90),(R u101 Z1934 101),Z2869,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z2028,(R u57 Z2916 57)⟩,⟨⟨(R u7 Z340 7),(R Z3980 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,(R u101 Z2304 101),Z3284⟩,⟨⟨Z583,Z4074,Z583,Z583⟩,Z1554,Z2486,Z3467⟩,⟨⟨Z776,Z4157,Z776,Z776⟩,Z1761,(R u101 Z2736 101),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3924 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,Z2118,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z410,(R Z4002 u22 22),Z410,Z410⟩,Z1341,Z2349,Z3314⟩,⟨⟨Z635,Z4094,Z635,Z635⟩,Z1582,Z2567,Z3525⟩,⟨Z801,Z1863,Z2790,Z3776⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z1128,(R (R Z2166 u105 105) u122 122),Z3158⟩,⟨⟨(R u90 Z472 90),Z4036,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1495 u89 89) u125 125),Z2374,Z3359⟩,⟨⟨Z701,(R Z4117 u43 43),Z701,Z701⟩,Z1627,Z2654,Z3613⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),Z2821,Z3825⟩⟩,⟨⟨⟨Z190,(R Z3961 u22 22),Z190,Z190⟩,Z1191,Z2259,(R Z3233 u59 59)⟩,⟨⟨Z520,Z4056,Z520,Z520⟩,(R u90 Z1531 90),Z2435,Z3427⟩,⟨⟨(R u71 Z742 71),(R Z4141 u43 43),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2688,Z3656⟩,⟨(R u90 Z908 90),(R u101 Z1939 101),Z2883,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3908,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,Z2034,(R u57 Z2924 57)⟩,⟨⟨Z360,Z3987,Z360,Z360⟩,Z1232,Z2330,Z3298⟩,⟨⟨(R Z597 u92 92),Z4078,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1559,(R u57 Z2497 57),Z3495⟩,⟨⟨Z782,(R Z4162 u60 60),Z782,Z782⟩,(R Z1791 u43 43),Z2755,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1047 u5 5) u22 22),Z2130,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z440,(R Z4007 u22 22),Z440,Z440⟩,(R Z1366 u59 59),Z2359,Z3321⟩,⟨⟨Z652,(R Z4098 u60 60),Z652,Z652⟩,Z1589,(R (R Z2591 u113 113) u122 122),Z3574⟩,⟨Z806,Z1868,Z2795,Z3783⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,(R u7 Z1145 7),Z2234,Z3182⟩,⟨⟨(R u90 Z480 90),Z4041,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1500,Z2378,Z3382⟩,⟨⟨(R u7 Z707 7),Z4125,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1631,Z2663,Z3617⟩,⟨Z880,(R u37 Z1906 37),Z2836,Z3829⟩⟩,⟨⟨⟨Z287,Z3967,Z287,Z287⟩,Z1202,Z2263,(R u123 Z3255 123)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1535,Z2458,Z3434⟩,⟨⟨Z758,(R Z4145 u43 43),Z758,Z758⟩,Z1712,Z2692,Z3665⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z2888,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,Z926,(R u101 (R u71 Z1999 71) 101),Z2906⟩,⟨⟨(R u71 Z320 71),Z3973,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1212,Z2269,Z3268⟩,⟨⟨Z564,Z4066,Z564,Z564⟩,Z1541,Z2476,Z3445⟩,⟨⟨Z768,(R Z4150 u60 60),Z768,Z768⟩,Z1734,(R u37 Z2703 37),Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,Z2057,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u71 Z368 71),Z3993,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1254 57),Z2340,Z3305⟩,⟨⟨Z609,Z4086,Z609,Z609⟩,Z1565,Z2559,Z3509⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1825,Z2770,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3934 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1114,Z2141,(R u57 Z3110 57)⟩,⟨⟨Z453,(R Z4012 u22 22),Z453,Z453⟩,Z1402,Z2367,Z3328⟩,⟨⟨Z675,Z4108,Z675,Z675⟩,Z1607,(R Z2616 u59 59),Z3589⟩,⟨(R u1 Z814 1),(R u37 Z1876 37),Z2802,Z3792⟩⟩,⟨⟨⟨Z164,Z3954,Z164,Z164⟩,(R u71 Z1167 71),Z2250,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z488,Z4046,Z488,Z488⟩,(R (R Z1521 u22 22) u26 26),Z2385,Z3390⟩,⟨⟨(R u7 Z719 7),Z4134,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1655 u92 92),Z2680,Z3635⟩,⟨Z897,(R u37 Z1911 37),Z2862,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,Z2023,Z2910⟩,⟨⟨(R u7 Z335 7),(R Z3977 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1221,(R u37 Z2278 37),Z3278⟩,⟨⟨Z571,(R Z4071 u43 43),Z571,Z571⟩,Z1546,Z2482,Z3452⟩,⟨⟨Z772,Z4154,Z772,Z772⟩,Z1753,(R u37 Z2716 37),Z3708⟩⟩,⟨⟨⟨Z61,Z3920,Z61,Z61⟩,(R Z1020 u92 92),(R u57 Z2070 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u1 Z389 1),Z3997,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2345,Z3309⟩,⟨⟨(R Z625 u5 5),Z4090,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1571,Z2564,Z3519⟩,⟨Z798,Z1843,Z2784,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1124,Z2158,(R u57 Z3117 57)⟩,⟨⟨Z467,(R Z4016 u22 22),Z467,Z467⟩,Z1470,Z2371,Z3339⟩,⟨⟨Z691,Z4112,Z691,Z691⟩,Z1612,Z2648,Z3599⟩,⟨Z833,(R u101 Z1891 101),Z2811,Z3820⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,(R u71 Z1175 71),Z2254,Z3225⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,(R u90 Z1527 90),Z2415,Z3413⟩,⟨⟨(R u71 Z736 71),Z4138,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1659,Z2685,Z3652⟩,⟨(R u90 Z905 90),(R u101 Z1936 101),Z2875,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3901 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z2030,(R u57 Z2917 57)⟩,⟨⟨(R u7 Z341 7),Z3982,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1226,(R u101 Z2311 101),Z3291⟩,⟨⟨(R Z593 u92 92),Z4075,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1556,Z2487,Z3469⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1763,(R (R Z2748 u113 113) u125 125),Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3925,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1041,Z2124,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u65 Z418 65),(R Z4003 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1363 u59 59),Z2351,Z3315⟩,⟨⟨Z637,Z4095,Z637,Z637⟩,Z1584,Z2580,Z3545⟩,⟨Z803,Z1865,Z2792,Z3778⟩⟩,⟨⟨⟨Z153,Z3945,Z153,Z153⟩,(R u7 Z1132 7),(R (R Z2167 u105 105) u122 122),Z3179⟩,⟨⟨(R u90 Z476 90),Z4037,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R Z1496 u89 89) u125 125),Z2375,Z3372⟩,⟨⟨Z702,Z4118,Z702,Z702⟩,Z1628,Z2657,Z3614⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1901 101),Z2824,Z3826⟩⟩,⟨⟨⟨Z247,Z3963,Z247,Z247⟩,Z1199,Z2260,(R Z3234 u59 59)⟩,⟨⟨Z523,(R Z4057 u43 43),Z523,Z523⟩,(R u90 Z1532 90),Z2437,Z3430⟩,⟨⟨(R u71 Z745 71),(R Z4142 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2689,Z3660⟩,⟨Z909,(R u101 Z1940 101),Z2884,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,Z2051,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),Z3988,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2332,Z3301⟩,⟨⟨(R Z598 u92 92),Z4079,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1560,(R u57 Z2503 57),Z3501⟩,⟨⟨Z785,Z4163,Z785,Z785⟩,Z1799,Z2758,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,Z2135,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z441,(R Z4008 u22 22),Z441,Z441⟩,(R Z1367 u59 59),Z2361,Z3322⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,Z1590,(R (R Z2592 u113 113) u122 122),Z3575⟩,⟨Z807,Z1869,Z2796,Z3784⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,(R u7 Z1148 7),Z2236,Z3183⟩,⟨⟨(R u90 Z482 90),(R Z4042 u43 43),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1503,Z2379,Z3384⟩,⟨⟨(R u7 Z710 7),(R Z4126 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1632,Z2666,Z3618⟩,⟨(R (R Z885 u22 22) u26 26),(R u37 Z1907 37),Z2839,Z3830⟩⟩,⟨⟨⟨Z290,Z3968,Z290,Z290⟩,(R Z1205 u22 22),Z2265,(R Z3261 u125 125)⟩,⟨⟨Z547,(R Z4062 u60 60),Z547,Z547⟩,Z1536,Z2459,Z3436⟩,⟨⟨Z759,(R Z4146 u43 43),Z759,Z759⟩,Z1723,Z2693,Z3666⟩,⟨Z919,(R u37 (R u7 Z1973 7) 37),Z2889,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
